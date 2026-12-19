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
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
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
import Seq.Opaque.C013
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A108012: a(n)= 8*a(n-1) -16*a(n-2) +4*a(n-4).

The programs for A108012, the canonical program `A108012.P425875185975206085` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108012 has offset 0).

The definition of A108012 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*a(n-1)-16*a(n-2)+4*a(n-4)` (program `A108012.P425875185975206085`, by `A108012.P425875185975206085.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108012.P17982956298953205696

`ogf((4x-14x^2-4x^3)/(1-8x+16x^2-4x^4))`
-/

namespace A108012.P17982956298953205696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -14, -4] [1, -8, 16, 0, -4] n

end

end A108012.P17982956298953205696

namespace A108012

/-- `ogf((4x-14x^2-4x^3)/(1-8x+16x^2-4x^4))` -/
def P17982956298953205696.Spec : Prop :=
  ∀ n, P17982956298953205696.a n = A108012 n

/-- Found by the tactic `generating_function`. -/
theorem P17982956298953205696.correct : P17982956298953205696.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108012, Nat.add_sub_cancel, A108012.P17982956298953205696.a, A108012.P425875185975206085.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108012

/-! ## A108012.P425875185975206085

`8*a(n-1)-16*a(n-2)+4*a(n-4)` with `a(0)=0, a(1)=4, a(2)=18, a(3)=76`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108012

/-- `8*a(n-1)-16*a(n-2)+4*a(n-4)` -/
def P425875185975206085.Spec : Prop :=
  ∀ n, P425875185975206085.a n = A108012 n

theorem P425875185975206085.correct : P425875185975206085.Spec := by
  intro n
  simp only [A108012]

end A108012

/-!
# A108013: Primes p such that p + 2 and p*(p + 2) + 2 are primes.

The programs for A108013, there is no canonical definition to state claims against.
-/

/-! ## A108013.P3488329378299490729

`A070155(1+n)-1`
-/

namespace A108013.P3488329378299490729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070155 (1 + n) - 1

end

end A108013.P3488329378299490729

/-! ## A108013.P14126110821767779514

`A129293(2+n)-1`
-/

namespace A108013.P14126110821767779514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129293 (2 + n) - 1

end

end A108013.P14126110821767779514

/-! ## A108013.P17093261914661238647

`floor(sqrt(A051779(1+n)))-1`
-/

namespace A108013.P17093261914661238647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A051779 (1 + n)) - 1

end

end A108013.P17093261914661238647

/-! ## A108013.P4719103609274405547

`∩[A001359(n+1), A051507(n+1)]`
-/

namespace A108013.P4719103609274405547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051507 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P4719103609274405547

/-! ## A108013.P16452035314008552832

`∩[A051507(n+1), A378983(n+1)]`
-/

namespace A108013.P16452035314008552832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051507 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378983 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P16452035314008552832

/-! ## A108013.P2721112865982963922

`∩[A001359(n+1), A157468(n+1)]`
-/

namespace A108013.P2721112865982963922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P2721112865982963922

/-! ## A108013.P11310055744039752412

`∩[A157468(n+1), A378983(n+1)]`
-/

namespace A108013.P11310055744039752412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378983 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P11310055744039752412

/-! ## A108013.P5222662431612861000

`∩[A051507(n+1), A054799(n+1)]`
-/

namespace A108013.P5222662431612861000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051507 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P5222662431612861000

/-! ## A108013.P2350479809865798417

`∩[A051507(n+1), A063700(n+1)]`
-/

namespace A108013.P2350479809865798417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051507 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P2350479809865798417

/-! ## A108013.P5883061029975047254

`∩[A051507(n+1), A124588(n+1)]`
-/

namespace A108013.P5883061029975047254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051507 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P5883061029975047254

/-! ## A108013.P8525552871592130657

`∩[A054799(n+1), A157468(n+1)]`
-/

namespace A108013.P8525552871592130657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P8525552871592130657

/-! ## A108013.P12037694825092540621

`∩[A063700(n+1), A157468(n+1)]`
-/

namespace A108013.P12037694825092540621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063700 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P12037694825092540621

/-! ## A108013.P17181816684639378461

`∩[A051507(n+1), A181747(n+1)]`
-/

namespace A108013.P17181816684639378461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051507 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181747 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P17181816684639378461

/-! ## A108013.P15111088072740020599

`∩[A124588(n+1), A157468(n+1)]`
-/

namespace A108013.P15111088072740020599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P15111088072740020599

/-! ## A108013.P9392429282151058800

`∩[A051507(n+1), A280255(n+1)]`
-/

namespace A108013.P9392429282151058800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051507 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280255 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P9392429282151058800

/-! ## A108013.P6728378247871534234

`∩[A157468(n+1), A181747(n+1)]`
-/

namespace A108013.P6728378247871534234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181747 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P6728378247871534234

/-! ## A108013.P657282866536767897

`∩[A157468(n+1), A238528(n+1)]`
-/

namespace A108013.P657282866536767897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238528 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P657282866536767897

/-! ## A108013.P7847421443175526301

`∩[A157468(n+1), A280255(n+1)]`
-/

namespace A108013.P7847421443175526301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280255 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108013.P7847421443175526301

/-! ## A108013.P17287600337853127970

`∩[A014574(n+1), A067720(n+1)]-1`
-/

namespace A108013.P17287600337853127970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067720 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A108013.P17287600337853127970

/-!
# A108014: Expansion of (x^2-2*x)/(x^4-x^2+2*x-1).

The programs for A108014, the canonical program `A108014.P8563384080155378819` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108014 has offset 0).

The definition of A108014 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2x-x^2)/(1-2x+x^2-x^4))` (program `A108014.P8563384080155378819`, by `A108014.P8563384080155378819.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108014.P8563384080155378819

`ogf((2x-x^2)/(1-2x+x^2-x^4))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108014

/-- `ogf((2x-x^2)/(1-2x+x^2-x^4))` -/
def P8563384080155378819.Spec : Prop :=
  ∀ n, P8563384080155378819.a n = A108014 n

theorem P8563384080155378819.correct : P8563384080155378819.Spec := by
  intro n
  simp only [A108014]

end A108014

/-! ## A108014.P11978945598734303668

`2*a(n-1)-a(n-2)+a(n-4)` with `a(0)=0, a(1)=2, a(2)=3, a(3)=4`
-/

namespace A108014.P11978945598734303668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3, 4] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 4)

end

end A108014.P11978945598734303668

namespace A108014

/-- `2*a(n-1)-a(n-2)+a(n-4)` -/
def P11978945598734303668.Spec : Prop :=
  ∀ n, P11978945598734303668.a n = A108014 n

/-- Found by the tactic `generating_function`. -/
theorem P11978945598734303668.correct : P11978945598734303668.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108014, Nat.add_sub_cancel, A108014.P11978945598734303668.a, A108014.P8563384080155378819.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108014

/-! ## A108014.P8412262820627960381

`1/2*(A000032(n+1)+2*cos((n+4)*π/3))`
-/

namespace A108014.P8412262820627960381
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 2 : ℝ) * ((A000032 (n + 1) : ℝ) + 2 * Real.cos ((n + 4 : ℝ) * Real.pi / 3))

end

end A108014.P8412262820627960381

namespace A108014

/-- `1/2*(A000032(n+1)+2*cos((n+4)*π/3))` -/
def P8412262820627960381.Spec : Prop :=
  ∀ n, P8412262820627960381.a n = (A108014 n : ℝ)

end A108014

/-! ## A108014.P12983642789551873441

`1/2*(A000032(n+1)+A057079(n+5))`
-/

namespace A108014.P12983642789551873441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A000032 (n + 1) + A057079 (n + 5) : ℚ)

end

end A108014.P12983642789551873441

namespace A108014

/-- `1/2*(A000032(n+1)+A057079(n+5))` -/
def P12983642789551873441.Spec : Prop :=
  ∀ n, P12983642789551873441.a n = (A108014 n : ℚ)

end A108014

/-! ## A108014.P6137010002766516435

`a(n-1)+a(n-1)+a(n-4)-a(n-2)` with `a(0)=0, a(1)=2, a(2)=3, a(3)=4`
-/

namespace A108014.P6137010002766516435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3, 4] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 4) - a (n - 2)))

end

end A108014.P6137010002766516435

namespace A108014

/-- `a(n-1)+a(n-1)+a(n-4)-a(n-2)` -/
def P6137010002766516435.Spec : Prop :=
  ∀ n, P6137010002766516435.a n = A108014 n

/-- Found by the tactic `generating_function`. -/
theorem P6137010002766516435.correct : P6137010002766516435.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108014, Nat.add_sub_cancel, A108014.P6137010002766516435.a, A108014.P8563384080155378819.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108014

/-! ## A108014.P3133290490615469389

`a(n-1)-(a(n-2)-a(n-1)-a(n-4))` with `a(0)=0, a(1)=2, a(2)=3, a(3)=4`
-/

namespace A108014.P3133290490615469389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3, 4] fun n a =>
  a (n - 1) - (a (n - 2) - a (n - 1) - a (n - 4))

end

end A108014.P3133290490615469389

namespace A108014

/-- `a(n-1)-(a(n-2)-a(n-1)-a(n-4))` -/
def P3133290490615469389.Spec : Prop :=
  ∀ n, P3133290490615469389.a n = A108014 n

/-- Found by the tactic `generating_function`. -/
theorem P3133290490615469389.correct : P3133290490615469389.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108014, Nat.add_sub_cancel, A108014.P3133290490615469389.a, A108014.P8563384080155378819.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108014

/-! ## A108014.P8539778903210290049

`A000032(n)-a(n-3)` with `a(0)=0, a(1)=2, a(2)=3`
-/

namespace A108014.P8539778903210290049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3] fun n a =>
  A000032 n - a (n - 3)

end

end A108014.P8539778903210290049

namespace A108014

/-- `A000032(n)-a(n-3)` -/
def P8539778903210290049.Spec : Prop :=
  ∀ n, P8539778903210290049.a n = A108014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8539778903210290049.correct : P8539778903210290049.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108014] [A108014.P8539778903210290049.a, A108014.P8563384080155378819.a] [A000032, A000032.P8352177345629330861.a]

end A108014

/-! ## A108014.P6063142129836968392

`A278718(n)+A173714(n)`
-/

namespace A108014.P6063142129836968392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278718 n + A173714 n

end

end A108014.P6063142129836968392

namespace A108014

/-- `A278718(n)+A173714(n)` -/
def P6063142129836968392.Spec : Prop :=
  ∀ n, P6063142129836968392.a n = A108014 n

end A108014

/-! ## A108014.P9784933157492924171

`A366043(n+1)-A117188(n)`
-/

namespace A108014.P9784933157492924171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366043 (n + 1) - A117188 n

end

end A108014.P9784933157492924171

namespace A108014

/-- `A366043(n+1)-A117188(n)` -/
def P9784933157492924171.Spec : Prop :=
  ∀ n, P9784933157492924171.a n = A108014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9784933157492924171.correct : P9784933157492924171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108014] [A108014.P9784933157492924171.a, A108014.P8563384080155378819.a] [A117188, A117188.P8831629070024374832.a, A366043, A366043.P18219701237679968499.a]

end A108014

/-! ## A108014.P853637552834258900

`A226956(n+1)-A010892(n+1)`
-/

namespace A108014.P853637552834258900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226956 (n + 1) - A010892 (n + 1)

end

end A108014.P853637552834258900

namespace A108014

/-- `A226956(n+1)-A010892(n+1)` -/
def P853637552834258900.Spec : Prop :=
  ∀ n, P853637552834258900.a n = A108014 n

/-- Found by the tactic `common_recurrence`. -/
theorem P853637552834258900.correct : P853637552834258900.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108014, Nat.add_sub_cancel, A108014.P853637552834258900.a, A108014.P8563384080155378819.a, A010892, A010892.P4802983290749115514.a, A226956, A226956.P12621786179869718558.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 2, -1] [1, -2, 1, 0, -1] [1] [1, -2, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -1, 1] [1, -1, -1] [1, -2, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A108014

/-! ## A108014.P17705011808926798443

`A226956(n+1)-A128834(n+2)`
-/

namespace A108014.P17705011808926798443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226956 (n + 1) - A128834 (n + 2)

end

end A108014.P17705011808926798443

namespace A108014

/-- `A226956(n+1)-A128834(n+2)` -/
def P17705011808926798443.Spec : Prop :=
  ∀ n, P17705011808926798443.a n = A108014 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17705011808926798443.correct : P17705011808926798443.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108014, Nat.add_sub_cancel, A108014.P17705011808926798443.a, A108014.P8563384080155378819.a, A128834, A128834.P4430347604004376390.a, A226956, A226956.P12621786179869718558.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 2, -1] [1, -2, 1, 0, -1] [1] [1, -2, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1] [1, -1, 1] [1, -1, -1] [1, -2, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A108014

/-! ## A108014.P2659253290160425878

`A000045(n)+A005252(n)-A010892(n+1)`
-/

namespace A108014.P2659253290160425878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A005252 n - A010892 (n + 1))

end

end A108014.P2659253290160425878

namespace A108014

/-- `A000045(n)+A005252(n)-A010892(n+1)` -/
def P2659253290160425878.Spec : Prop :=
  ∀ n, P2659253290160425878.a n = A108014 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2659253290160425878.correct : P2659253290160425878.Spec := by
  sequence_tactic Tactics.window7_closers_references [A108014] [A108014.P2659253290160425878.a, A108014.P8563384080155378819.a] [A000045, A000045.P11838749114346432762.a, A005252, A005252.P10630166699166538222.a, A010892, A010892.P4802983290749115514.a]

end A108014

/-! ## A108014.P12358992068329565496

`A024490(n+2)+A000045(n)-A005252(n+1)`
-/

namespace A108014.P12358992068329565496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024490 (n + 2) + (A000045 n - A005252 (n + 1))

end

end A108014.P12358992068329565496

namespace A108014

/-- `A024490(n+2)+A000045(n)-A005252(n+1)` -/
def P12358992068329565496.Spec : Prop :=
  ∀ n, P12358992068329565496.a n = A108014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12358992068329565496.correct : P12358992068329565496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108014] [A108014.P12358992068329565496.a, A108014.P8563384080155378819.a] [A000045, A000045.P11838749114346432762.a, A005252, A005252.P10630166699166538222.a, A024490, A024490.P8908489262887325625.a]

end A108014

/-! ## A108014.P784799795665013568

`(A297667(n+1)-(n+1))/2`
-/

namespace A108014.P784799795665013568
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A297667 (n + 1) - (n + 1 : ℤ) : ℚ) / 2

end

end A108014.P784799795665013568

namespace A108014

/-- `(A297667(n+1)-(n+1))/2` -/
def P784799795665013568.Spec : Prop :=
  ∀ n, P784799795665013568.a n = (A108014 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P784799795665013568.correct : P784799795665013568.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108014, Nat.add_sub_cancel, A108014.P784799795665013568.a, A108014.P8563384080155378819.a, A297667, A297667.P2889463541075065575.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 2, -1] [1, -2, 1, 0, -1] [1, -4, 6, -4, 0, 2, -1] [1, -6, 15, -20, 13, 2, -11, 8, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 6 = m + 4 by omega, show m + 4 < m + 10 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A108014

/-! ## A108014.P16376089281222522786

`A000204(n+1)-A007039(n+1)/2`
-/

namespace A108014.P16376089281222522786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000204 (n + 1) : ℚ) - (A007039 (n + 1) : ℚ) / 2

end

end A108014.P16376089281222522786

namespace A108014

/-- `A000204(n+1)-A007039(n+1)/2` -/
def P16376089281222522786.Spec : Prop :=
  ∀ n, P16376089281222522786.a n = (A108014 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16376089281222522786.correct : P16376089281222522786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108014] [A108014.P16376089281222522786.a, A108014.P8563384080155378819.a] [A000204, A000204.P16665566879852712575.a, A007039, A007039.P410524086066766333.a]

end A108014

/-! ## A108014.P5460970309405151145

`(A000032(n+1)-A087204(n+1))/2`
-/

namespace A108014.P5460970309405151145
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (n + 1) - A087204 (n + 1) : ℚ) / 2

end

end A108014.P5460970309405151145

namespace A108014

/-- `(A000032(n+1)-A087204(n+1))/2` -/
def P5460970309405151145.Spec : Prop :=
  ∀ n, P5460970309405151145.a n = (A108014 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5460970309405151145.correct : P5460970309405151145.Spec := by
  sequence_tactic Tactics.window7_closers_references [A108014] [A108014.P5460970309405151145.a, A108014.P8563384080155378819.a] [A000032, A000032.P8352177345629330861.a, A087204, A087204.P12496729143361995151.a]

end A108014

/-! ## A108014.P4470353884682246379

`(A000032(n+1)-A100051(n+1))/2`
-/

namespace A108014.P4470353884682246379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (n + 1) - A100051 (n + 1) : ℚ) / 2

end

end A108014.P4470353884682246379

namespace A108014

/-- `(A000032(n+1)-A100051(n+1))/2` -/
def P4470353884682246379.Spec : Prop :=
  ∀ n, P4470353884682246379.a n = (A108014 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4470353884682246379.correct : P4470353884682246379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108014] [A108014.P4470353884682246379.a, A108014.P8563384080155378819.a] [A000032, A000032.P8352177345629330861.a, A100051, A100051.P2524829308642187681.a]

end A108014

/-! ## A108014.P780434136385699163

`A024490(n+3)-(A010892(n+1)+A000045(n+1))`
-/

namespace A108014.P780434136385699163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024490 (n + 3) - (A010892 (n + 1) + A000045 (n + 1))

end

end A108014.P780434136385699163

namespace A108014

/-- `A024490(n+3)-(A010892(n+1)+A000045(n+1))` -/
def P780434136385699163.Spec : Prop :=
  ∀ n, P780434136385699163.a n = A108014 n

end A108014

/-! ## A108014.P7399428960050648486

`Δ[A199935(n+2)]`
-/

namespace A108014.P7399428960050648486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199935 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108014.P7399428960050648486

namespace A108014

/-- `Δ[A199935(n+2)]` -/
def P7399428960050648486.Spec : Prop :=
  ∀ n, P7399428960050648486.a n = A108014 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7399428960050648486.correct : P7399428960050648486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108014, Nat.add_sub_cancel, A108014.P7399428960050648486.f1, A108014.P7399428960050648486.a, A108014.P8563384080155378819.a, A199935, A199935.P9469126348743973828.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 2, -1] [1, -2, 1, 0, -1] [1, -3, 3, -1, -1, 1] [1, -5, 10, -10, 3, 5, -6, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega, show m + 10 - 2 = m + 8 by omega, show m + 11 - 2 = m + 9 by omega, show m + 12 - 2 = m + 10 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A108014

/-!
# A108016: Primes of the form p*(p+2)+6 where p and p+2 are primes.

The programs for A108016, there is no canonical definition to state claims against.
-/

/-! ## A108016.P13632838048934760308

`∩[A056905(n+1), A098061(n+1)]`
-/

namespace A108016.P13632838048934760308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056905 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098061 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108016.P13632838048934760308

/-! ## A108016.P13763717626708436777

`∩[A098061(n+1), A173960(n+1)]`
-/

namespace A108016.P13763717626708436777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098061 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173960 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108016.P13763717626708436777

/-!
# A108018: a(n) = the number of primes representable as the sum of some subset of the set of first n primes.

The programs for A108018, there is no canonical definition to state claims against.
-/

/-! ## A108018.P5219342600515679081

`Δ[eq[2, A256015(n+1)]]`
-/

namespace A108018.P5219342600515679081
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256015 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A108018.P5219342600515679081

/-!
# A108019: a(n) = (8^n - 1)*4/7.

The programs for A108019, the canonical program `A108019.P2847691314268216021` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108019 has offset 0).

The definition of A108019 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(8^n-1)*4/7` (program `A108019.P16749406412506497739`, by `A108019.P16749406412506497739.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108019.P13115378417776182271

`ogf(4x/(1-9x+8x^2))`
-/

namespace A108019.P13115378417776182271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4] [1, -9, 8] n

end

end A108019.P13115378417776182271

namespace A108019

/-- `ogf(4x/(1-9x+8x^2))` -/
def P13115378417776182271.Spec : Prop :=
  ∀ n, P13115378417776182271.a n = A108019 n

/-- Found by the tactic `generating_function`. -/
theorem P13115378417776182271.correct : P13115378417776182271.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108019, Nat.add_sub_cancel, A108019.P13115378417776182271.a, A108019.P2847691314268216021.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108019

/-! ## A108019.P2847691314268216021

`8*a(n-1)+4` with `a(0)=0`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108019

/-- `8*a(n-1)+4` -/
def P2847691314268216021.Spec : Prop :=
  ∀ n, (P2847691314268216021.a n : ℤ) = A108019 n

theorem P2847691314268216021.correct : P2847691314268216021.Spec := by
  intro n
  simp only [A108019]

end A108019

/-! ## A108019.P18025038773847648995

`4*A023001(n)`
-/

namespace A108019.P18025038773847648995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A023001 n

end

end A108019.P18025038773847648995

namespace A108019

/-- `4*A023001(n)` -/
def P18025038773847648995.Spec : Prop :=
  ∀ n, P18025038773847648995.a n = A108019 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18025038773847648995.correct : P18025038773847648995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108019] [A108019.P18025038773847648995.a, A108019.P2847691314268216021.a] [A023001, A023001.P9482498461707251472.a]

end A108019

/-! ## A108019.P13876181962287002903

`2*A125835(n+1)`
-/

namespace A108019.P13876181962287002903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A125835 (n + 1)

end

end A108019.P13876181962287002903

namespace A108019

/-- `2*A125835(n+1)` -/
def P13876181962287002903.Spec : Prop :=
  ∀ n, P13876181962287002903.a n = A108019 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13876181962287002903.correct : P13876181962287002903.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108019] [A108019.P13876181962287002903.a, A108019.P2847691314268216021.a] [A125835, A125835.P13197180327948184207.a]

end A108019

/-! ## A108019.P16749406412506497739

`(8^n-1)*4/7`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A108019.P16749406412506497739
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((8 ^ n : ℤ) - 1) * 4 : ℚ) / 7

end

end A108019.P16749406412506497739

namespace A108019

/-- `(8^n-1)*4/7` -/
def P16749406412506497739.Spec : Prop :=
  ∀ n, P16749406412506497739.a n = (A108019 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16749406412506497739.correct : P16749406412506497739.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A108019, Nat.add_sub_cancel, A108019.P16749406412506497739.a, A108019.P2847691314268216021.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A108019, Nat.add_sub_cancel, A108019.P16749406412506497739.a, A108019.P2847691314268216021.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A108019

/-! ## A108019.P16095545689324837819

`or(4, 8*a(n-1))` with `a(0)=0`
-/

namespace A108019.P16095545689324837819
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lor 4 (8 * a (n - 1))

end

end A108019.P16095545689324837819

namespace A108019

/-- `or(4, 8*a(n-1))` -/
def P16095545689324837819.Spec : Prop :=
  ∀ n, (P16095545689324837819.a n : ℤ) = A108019 n

end A108019

/-! ## A108019.P10641333628506541426

`xor(4, 8*a(n-1))` with `a(0)=0`
-/

namespace A108019.P10641333628506541426
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.xor 4 (8 * a (n - 1))

end

end A108019.P10641333628506541426

namespace A108019

/-- `xor(4, 8*a(n-1))` -/
def P10641333628506541426.Spec : Prop :=
  ∀ n, (P10641333628506541426.a n : ℤ) = A108019 n

end A108019

/-! ## A108019.P8354020977271173507

`∑[8*a(n-1)]` with `a(0)=0, a(1)=4`
-/

namespace A108019.P8354020977271173507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 4] fun n f1 =>
  8 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108019.P8354020977271173507

namespace A108019

/-- `∑[8*a(n-1)]` -/
def P8354020977271173507.Spec : Prop :=
  ∀ n, (P8354020977271173507.a n : ℤ) = A108019 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8354020977271173507.correct : P8354020977271173507.Spec := by
  sequence_tactic Tactics.keepers_merged [A108019] [A108019.P8354020977271173507.f1, A108019.P8354020977271173507.a, A108019.P2847691314268216021.a] []

end A108019

/-! ## A108019.P635906499929708455

`4*(3-2*(1-a(n-1)))` with `a(0)=0`
-/

namespace A108019.P635906499929708455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  4 * (3 - 2 * (1 - a (n - 1)))

end

end A108019.P635906499929708455

namespace A108019

/-- `4*(3-2*(1-a(n-1)))` -/
def P635906499929708455.Spec : Prop :=
  ∀ n, P635906499929708455.a n = A108019 n

/-- Found by the tactic `keepers_merged`. -/
theorem P635906499929708455.correct : P635906499929708455.Spec := by
  sequence_tactic Tactics.keepers_merged [A108019] [A108019.P635906499929708455.a, A108019.P2847691314268216021.a] []

end A108019

/-! ## A108019.P13330067355178386425

`∑[a(n-1)/(1/2)^3]` with `a(0)=0, a(1)=4`
-/

namespace A108019.P13330067355178386425
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 4] fun n f1 =>
  f1 (n - 1) / ((1 : ℚ) / 2) ^ 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108019.P13330067355178386425

namespace A108019

/-- `∑[a(n-1)/(1/2)^3]` -/
def P13330067355178386425.Spec : Prop :=
  ∀ n, P13330067355178386425.a n = (A108019 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13330067355178386425.correct : P13330067355178386425.Spec := by
  sequence_tactic Tactics.offset_window_closers [A108019] [A108019.P13330067355178386425.f1, A108019.P13330067355178386425.a, A108019.P2847691314268216021.a] []

end A108019

/-! ## A108019.P12980898250290222728

`xor(1, ∑[4^n*ceil(2^(n-1))])`
-/

namespace A108019.P12980898250290222728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108019.P12980898250290222728

namespace A108019

/-- `xor(1, ∑[4^n*ceil(2^(n-1))])` -/
def P12980898250290222728.Spec : Prop :=
  ∀ n, P12980898250290222728.a n = A108019 n

end A108019

/-! ## A108019.P11553482453598490436

`lcm(4, a(n-1)+a(n-1)+1)` with `a(0)=0`
-/

namespace A108019.P11553482453598490436
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lcm 4 (a (n - 1) + (a (n - 1) + 1))

end

end A108019.P11553482453598490436

namespace A108019

/-- `lcm(4, a(n-1)+a(n-1)+1)` -/
def P11553482453598490436.Spec : Prop :=
  ∀ n, (P11553482453598490436.a n : ℤ) = A108019 n

end A108019

/-! ## A108019.P16771761599409164747

`and(-2, ∑[4^n*ceil(2^(n-1))])`
-/

namespace A108019.P16771761599409164747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108019.P16771761599409164747

namespace A108019

/-- `and(-2, ∑[4^n*ceil(2^(n-1))])` -/
def P16771761599409164747.Spec : Prop :=
  ∀ n, P16771761599409164747.a n = A108019 n

end A108019

/-! ## A108019.P4588809562466433712

`A046636(n)-1`
-/

namespace A108019.P4588809562466433712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046636 n - 1

end

end A108019.P4588809562466433712

namespace A108019

/-- `A046636(n)-1` -/
def P4588809562466433712.Spec : Prop :=
  ∀ n, P4588809562466433712.a n = A108019 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4588809562466433712.correct : P4588809562466433712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108019] [A108019.P4588809562466433712.a, A108019.P2847691314268216021.a] [A046636, A046636.P15081528695269799440.a]

end A108019

/-! ## A108019.P15280084540289632347

`∑[A092811(n)]-1`
-/

namespace A108019.P15280084540289632347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092811 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A108019.P15280084540289632347

namespace A108019

/-- `∑[A092811(n)]-1` -/
def P15280084540289632347.Spec : Prop :=
  ∀ n, P15280084540289632347.a n = A108019 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15280084540289632347.correct : P15280084540289632347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108019] [A108019.P15280084540289632347.f1, A108019.P15280084540289632347.a, A108019.P2847691314268216021.a] [A092811, A092811.P667196124275537396.a]

end A108019

/-! ## A108019.P15590959040695043812

`∑[A131577(3*n)]`
-/

namespace A108019.P15590959040695043812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108019.P15590959040695043812

namespace A108019

/-- `∑[A131577(3*n)]` -/
def P15590959040695043812.Spec : Prop :=
  ∀ n, P15590959040695043812.a n = A108019 n

end A108019

/-! ## A108019.P18045655247597529386

`A078010(3*n+1)`
-/

namespace A108019.P18045655247597529386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078010 (3 * n + 1)

end

end A108019.P18045655247597529386

namespace A108019

/-- `A078010(3*n+1)` -/
def P18045655247597529386.Spec : Prop :=
  ∀ n, P18045655247597529386.a n = A108019 n

end A108019

/-! ## A108019.P6924047114875466806

`A046630(3*n)-1`
-/

namespace A108019.P6924047114875466806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046630 (3 * n) - 1

end

end A108019.P6924047114875466806

namespace A108019

/-- `A046630(3*n)-1` -/
def P6924047114875466806.Spec : Prop :=
  ∀ n, P6924047114875466806.a n = A108019 n

end A108019

/-! ## A108019.P1899752549892093619

`A077947(3*n)-1`
-/

namespace A108019.P1899752549892093619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077947 (3 * n) - 1

end

end A108019.P1899752549892093619

namespace A108019

/-- `A077947(3*n)-1` -/
def P1899752549892093619.Spec : Prop :=
  ∀ n, P1899752549892093619.a n = A108019 n

end A108019

/-! ## A108019.P11848736908884404149

`A152732(3*n+2)`
-/

namespace A108019.P11848736908884404149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152732 (3 * n + 2)

end

end A108019.P11848736908884404149

namespace A108019

/-- `A152732(3*n+2)` -/
def P11848736908884404149.Spec : Prop :=
  ∀ n, P11848736908884404149.a n = A108019 n

end A108019

/-!
# A108020: a(n) is the number whose binary representation is the concatenation of n strings of the four digits "1100".

The programs for A108020, the canonical program `A108020.P10716569607337704714` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108020 has offset 0).

The definition of A108020 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108020.P1582106115348361506

`ogf(12x/(1-17x+16x^2))`
-/

namespace A108020.P1582106115348361506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 12] [1, -17, 16] n

end

end A108020.P1582106115348361506

namespace A108020

/-- `ogf(12x/(1-17x+16x^2))` -/
def P1582106115348361506.Spec : Prop :=
  ∀ n, P1582106115348361506.a n = A108020 n

/-- Found by the tactic `generating_function`. -/
theorem P1582106115348361506.correct : P1582106115348361506.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108020, Nat.add_sub_cancel, A108020.P1582106115348361506.a, A108020.P10716569607337704714.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A108020

/-! ## A108020.P10716569607337704714

`17*a(n-1)-16*a(n-2)` with `a(0)=0, a(1)=12`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108020

/-- `17*a(n-1)-16*a(n-2)` -/
def P10716569607337704714.Spec : Prop :=
  ∀ n, P10716569607337704714.a n = A108020 n

theorem P10716569607337704714.correct : P10716569607337704714.Spec := by
  intro n
  simp only [A108020]

end A108020

/-! ## A108020.P16748923242948768383

`3*A141032(n)`
-/

namespace A108020.P16748923242948768383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A141032 n

end

end A108020.P16748923242948768383

namespace A108020

/-- `3*A141032(n)` -/
def P16748923242948768383.Spec : Prop :=
  ∀ n, P16748923242948768383.a n = A108020 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16748923242948768383.correct : P16748923242948768383.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108020] [A108020.P16748923242948768383.a, A108020.P10716569607337704714.a] [A141032, A141032.P8794503586977925027.a]

end A108020

/-! ## A108020.P3501708741042199212

`4*A182512(n)`
-/

namespace A108020.P3501708741042199212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A182512 n

end

end A108020.P3501708741042199212

namespace A108020

/-- `4*A182512(n)` -/
def P3501708741042199212.Spec : Prop :=
  ∀ n, P3501708741042199212.a n = A108020 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3501708741042199212.correct : P3501708741042199212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108020] [A108020.P3501708741042199212.a, A108020.P10716569607337704714.a] [A182512, A182512.P8748127546379737448.a]

end A108020

/-! ## A108020.P3907130317702414577

`12*(16^n-1)/15`
-/

namespace A108020.P3907130317702414577
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (12 * ((16 ^ n : ℤ) - 1) : ℚ) / 15

end

end A108020.P3907130317702414577

namespace A108020

/-- `12*(16^n-1)/15` -/
def P3907130317702414577.Spec : Prop :=
  ∀ n, P3907130317702414577.a n = (A108020 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3907130317702414577.correct : P3907130317702414577.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A108020, Nat.add_sub_cancel, A108020.P3907130317702414577.a, A108020.P10716569607337704714.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A108020, Nat.add_sub_cancel, A108020.P3907130317702414577.a, A108020.P10716569607337704714.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A108020

/-! ## A108020.P16657181456717561989

`lcm(4, floor(16^n/5))`
-/

namespace A108020.P16657181456717561989
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 ⌊(16 ^ n : ℚ) / 5⌋

end

end A108020.P16657181456717561989

namespace A108020

/-- `lcm(4, floor(16^n/5))` -/
def P16657181456717561989.Spec : Prop :=
  ∀ n, (P16657181456717561989.a n : ℤ) = A108020 n

end A108020

/-! ## A108020.P12799341180381521940

`record[∑[(-4)^n]-1]`
-/

namespace A108020.P12799341180381521940
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-4) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108020.P12799341180381521940

namespace A108020

/-- `record[∑[(-4)^n]-1]` -/
def P12799341180381521940.Spec : Prop :=
  ∀ n, P12799341180381521940.a n = A108020 n

end A108020

/-! ## A108020.P4148916325928083479

`16*a(n-1)+12` with `a(0)=0`
-/

namespace A108020.P4148916325928083479
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  16 * a (n - 1) + 12

end

end A108020.P4148916325928083479

namespace A108020

/-- `16*a(n-1)+12` -/
def P4148916325928083479.Spec : Prop :=
  ∀ n, (P4148916325928083479.a n : ℤ) = A108020 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4148916325928083479.correct : P4148916325928083479.Spec := by
  sequence_tactic Tactics.keepers_merged [A108020] [A108020.P4148916325928083479.a, A108020.P10716569607337704714.a] []

end A108020

/-! ## A108020.P9285078765861294278

`or(12, 16*a(n-1))` with `a(0)=0`
-/

namespace A108020.P9285078765861294278
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lor 12 (16 * a (n - 1))

end

end A108020.P9285078765861294278

namespace A108020

/-- `or(12, 16*a(n-1))` -/
def P9285078765861294278.Spec : Prop :=
  ∀ n, (P9285078765861294278.a n : ℤ) = A108020 n

end A108020

/-! ## A108020.P11081759288881691060

`∑[16*a(n-1)]` with `a(0)=0, a(1)=12`
-/

namespace A108020.P11081759288881691060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 12] fun n f1 =>
  16 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108020.P11081759288881691060

namespace A108020

/-- `∑[16*a(n-1)]` -/
def P11081759288881691060.Spec : Prop :=
  ∀ n, (P11081759288881691060.a n : ℤ) = A108020 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11081759288881691060.correct : P11081759288881691060.Spec := by
  sequence_tactic Tactics.keepers_merged [A108020] [A108020.P11081759288881691060.f1, A108020.P11081759288881691060.a, A108020.P10716569607337704714.a] []

end A108020

/-!
# A108021: Numbers n whose binary representation is the first Fibonacci(n) binary digits of the pattern 1010101010101010...

The programs for A108021, there is no canonical definition to state claims against.
-/

/-! ## A108021.P13758757500167066930

`floor(2^(A000071(n+1)+2)/3)`
-/

namespace A108021.P13758757500167066930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ (A000071 (n + 1) + 2 : ℤ) / 3⌋

end

end A108021.P13758757500167066930

/-! ## A108021.P15128703200243276412

`floor(2*2^A000045(n+1)/3)`
-/

namespace A108021.P15128703200243276412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * (2 : ℚ) ^ (A000045 (n + 1) : ℤ) / 3⌋

end

end A108021.P15128703200243276412

/-! ## A108021.P11640624939245354649

`floor(4^(A001611(n+1)/2)/3)`
-/

namespace A108021.P11640624939245354649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 : ℝ) ^ ((A001611 (n + 1) : ℚ) / 2 : ℝ) / 3⌋

end

end A108021.P11640624939245354649

/-! ## A108021.P15344944359453336609

`A287744(A001595(n))`
-/

namespace A108021.P15344944359453336609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287744 (A001595 n).toNat

end

end A108021.P15344944359453336609

/-!
# A108031: Inverse Moebius transform of Lucas numbers (A000032).

The programs for A108031, the canonical program `A108031.P8522247744189959368` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108031 has offset 1).

The definition of A108031 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 479 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108031.P8522247744189959368

`∑{d}[1+n, abs(A061084(#))]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108031

/-- `∑{d}[1+n, abs(A061084(#))]` -/
def P8522247744189959368.Spec : Prop :=
  ∀ n, P8522247744189959368.a n = A108031 (n + 1)

theorem P8522247744189959368.correct : P8522247744189959368.Spec := by
  intro n
  simp only [A108031, Nat.add_sub_cancel]

end A108031

/-! ## A108031.P10211153157535201925

`∑{d}[1+n, A329723(#+1)]`
-/

namespace A108031.P10211153157535201925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A329723 (d + 1)

end

end A108031.P10211153157535201925

namespace A108031

/-- `∑{d}[1+n, A329723(#+1)]` -/
def P10211153157535201925.Spec : Prop :=
  ∀ n, P10211153157535201925.a n = A108031 (n + 1)

end A108031

/-! ## A108031.P12302702518786074128

`∑{d}[1+n, A000032(#-1)]`
-/

namespace A108031.P12302702518786074128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000032 (d - 1)

end

end A108031.P12302702518786074128

namespace A108031

/-- `∑{d}[1+n, A000032(#-1)]` -/
def P12302702518786074128.Spec : Prop :=
  ∀ n, P12302702518786074128.a n = A108031 (n + 1)

end A108031

/-! ## A108031.P5297420480463581239

`record[∑{d}[A024000(n), A000032(#-1)]]`
-/

namespace A108031.P5297420480463581239
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, A000032 (d - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108031.P5297420480463581239

namespace A108031

/-- `record[∑{d}[A024000(n), A000032(#-1)]]` -/
def P5297420480463581239.Spec : Prop :=
  ∀ n, P5297420480463581239.a n = A108031 (n + 1)

end A108031

/-! ## A108031.P736090828291505384

`record[∑{d}[A123108(n), A000032(#-1)]]`
-/

namespace A108031.P736090828291505384
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, A000032 (d - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108031.P736090828291505384

namespace A108031

/-- `record[∑{d}[A123108(n), A000032(#-1)]]` -/
def P736090828291505384.Spec : Prop :=
  ∀ n, P736090828291505384.a n = A108031 (n + 1)

end A108031

/-! ## A108031.P4870619853087289046

`A007435(n+1)+A007435(n+1)-A108046(n+1)`
-/

namespace A108031.P4870619853087289046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007435 (n + 1) + (A007435 (n + 1) - A108046 (n + 1))

end

end A108031.P4870619853087289046

namespace A108031

/-- `A007435(n+1)+A007435(n+1)-A108046(n+1)` -/
def P4870619853087289046.Spec : Prop :=
  ∀ n, P4870619853087289046.a n = A108031 (n + 1)

end A108031

/-! ## A108031.P2456434884992322658

`2*A007435(n+1)-A108046(n+1)`
-/

namespace A108031.P2456434884992322658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007435 (n + 1) - A108046 (n + 1)

end

end A108031.P2456434884992322658

namespace A108031

/-- `2*A007435(n+1)-A108046(n+1)` -/
def P2456434884992322658.Spec : Prop :=
  ∀ n, P2456434884992322658.a n = A108031 (n + 1)

end A108031

/-!
# A108032: Triangle T(n,k), 0<=k<=n, read by rows, defined by : T(0,0) = 1, T(n,k) = 0 if n<k or if k<0, T(n,k) = k*T(n-1, k-1) + (2n-2k-1)*T(n-1, k).

The programs for A108032, the canonical program `A108032.P2889567196329678215` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108032 has offset 0).

The definition of A108032 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `col(n)*T(n-1,k-1)+(2*row(n)-2*col(n)-1)*T(n-1,k)` (program `A108032.P2889567196329678215`, by `A108032.P2889567196329678215.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108032.P2889567196329678215

`col(n)*T(n-1,k-1)+(2*row(n)-2*col(n)-1)*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108032

/-- `col(n)*T(n-1,k-1)+(2*row(n)-2*col(n)-1)*T(n-1,k)` -/
def P2889567196329678215.Spec : Prop :=
  ∀ n, P2889567196329678215.a n = A108032 n

theorem P2889567196329678215.correct : P2889567196329678215.Spec := by
  intro n
  simp only [A108032]

end A108032

/-! ## A108032.P14352667528445834330

`A001147(row(n)-col(n))*col(n)!*C(row(n), col(n))`
-/

namespace A108032.P14352667528445834330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001147 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n) * (Nat.factorial (SequenceMachineLib.triCol n) : ℤ) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A108032.P14352667528445834330

namespace A108032

/-- `A001147(row(n)-col(n))*col(n)!*C(row(n), col(n))` -/
def P14352667528445834330.Spec : Prop :=
  ∀ n, P14352667528445834330.a n = A108032 n

end A108032

/-! ## A108032.P10230373760433652678

`col(n)*T(n-1,k-1)+(2*row(n)-(2*col(n)+1))*T(n-1,k)` with `a(0)=1`
-/

namespace A108032.P10230373760433652678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) * SequenceMachineLib.triUpLeft a n + ((2 * SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n + 1 : ℤ)) * SequenceMachineLib.triUp a n

end

end A108032.P10230373760433652678

namespace A108032

/-- `col(n)*T(n-1,k-1)+(2*row(n)-(2*col(n)+1))*T(n-1,k)` -/
def P10230373760433652678.Spec : Prop :=
  ∀ n, P10230373760433652678.a n = A108032 n

/-- Found by the tactic `unfold_ring`. -/
theorem P10230373760433652678.correct : P10230373760433652678.Spec := by
  intro n
  simp only [A108032, Nat.add_sub_cancel, A108032.P10230373760433652678.a, A108032.P2889567196329678215.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A108032

/-! ## A108032.P15488247431013768291

`A368235(n)/A013609(n)`
-/

namespace A108032.P15488247431013768291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A368235 n : ℚ) / (A013609 n : ℚ)

end

end A108032.P15488247431013768291

namespace A108032

/-- `A368235(n)/A013609(n)` -/
def P15488247431013768291.Spec : Prop :=
  ∀ n, P15488247431013768291.a n = (A108032 n : ℚ)

end A108032

/-! ## A108032.P6557906007600230206

`A001147(C(comp[∑[n]]-n, 2)-(n+1))*A008279(n)`
-/

namespace A108032.P6557906007600230206
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001147 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - (n + 1)) * A008279 n

end

end A108032.P6557906007600230206

namespace A108032

/-- `A001147(C(comp[∑[n]]-n, 2)-(n+1))*A008279(n)` -/
def P6557906007600230206.Spec : Prop :=
  ∀ n, P6557906007600230206.a n = A108032 n

end A108032

/-!
# A108033: a(n) = n!*(3*n^2 - 13*n + 14)/6.

The programs for A108033, the canonical program `A108033.P10796284203387221337` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108033 has offset 2).

The definition of A108033 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+2)!*(3*(n+2)²-13*(n+2)+14)/6` (program `A108033.P5139287918288322434`, by `A108033.P5139287918288322434.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108033.P5139287918288322434

`(n+2)!*(3*(n+2)²-13*(n+2)+14)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A108033.P5139287918288322434
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (n + 2) : ℤ) * ((3 * (n + 2) ^ 2 : ℤ) - (13 * (n + 2) : ℤ) + 14) : ℚ) / 6

end

end A108033.P5139287918288322434

namespace A108033

/-- `(n+2)!*(3*(n+2)²-13*(n+2)+14)/6` -/
def P5139287918288322434.Spec : Prop :=
  ∀ n, P5139287918288322434.a n = (A108033 (n + 2) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5139287918288322434.correct : P5139287918288322434.Spec := by
  intro n
  simp only [A108033, Nat.add_sub_cancel, A108033.P5139287918288322434.a, A108033.P10796284203387221337.a, A005990, A005990.P5614405367492200438.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A108033

/-! ## A108033.P16304595881035037373

`C(3*n, 2)/9*(n+2)!`
-/

namespace A108033.P16304595881035037373
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (3 * n) 2 : ℚ) / 9 * (Nat.factorial (n + 2) : ℚ)

end

end A108033.P16304595881035037373

namespace A108033

/-- `C(3*n, 2)/9*(n+2)!` -/
def P16304595881035037373.Spec : Prop :=
  ∀ n, P16304595881035037373.a n = (A108033 (n + 2) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16304595881035037373.correct : P16304595881035037373.Spec := by
  intro n
  simp only [A108033, Nat.add_sub_cancel, A108033.P16304595881035037373.a, A108033.P10796284203387221337.a, A005990, A005990.P5614405367492200438.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A108033

/-! ## A108033.P842561106580290599

`(3*n-1)*n!*∑[∑[n]]`
-/

namespace A108033.P842561106580290599
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * n : ℤ) - 1) * ((Nat.factorial n * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ)

end

end A108033.P842561106580290599

namespace A108033

/-- `(3*n-1)*n!*∑[∑[n]]` -/
def P842561106580290599.Spec : Prop :=
  ∀ n, P842561106580290599.a n = A108033 (n + 2)

end A108033

/-! ## A108033.P1134117860011444090

`n!*∑[(n+1)*A000384(n)]`
-/

namespace A108033.P1134117860011444090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000384 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108033.P1134117860011444090

namespace A108033

/-- `n!*∑[(n+1)*A000384(n)]` -/
def P1134117860011444090.Spec : Prop :=
  ∀ n, P1134117860011444090.a n = A108033 (n + 2)

end A108033

/-! ## A108033.P10796284203387221337

`(n-1+2*n)*A005990(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108033

/-- `(n-1+2*n)*A005990(n+1)` -/
def P10796284203387221337.Spec : Prop :=
  ∀ n, P10796284203387221337.a n = A108033 (n + 2)

theorem P10796284203387221337.correct : P10796284203387221337.Spec := by
  intro n
  simp only [A108033, Nat.add_sub_cancel]

end A108033

/-! ## A108033.P15744070256408030725

`Δ[A056199(n+1)]*A000326(n)`
-/

namespace A108033.P15744070256408030725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056199 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000326 n

end

end A108033.P15744070256408030725

namespace A108033

/-- `Δ[A056199(n+1)]*A000326(n)` -/
def P15744070256408030725.Spec : Prop :=
  ∀ n, P15744070256408030725.a n = A108033 (n + 2)

end A108033

/-! ## A108033.P12270046135784930595

`∏[A134478(A133263(n))]*A000326(n)`
-/

namespace A108033.P12270046135784930595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134478 (A133263 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * A000326 n

end

end A108033.P12270046135784930595

namespace A108033

/-- `∏[A134478(A133263(n))]*A000326(n)` -/
def P12270046135784930595.Spec : Prop :=
  ∀ n, P12270046135784930595.a n = A108033 (n + 2)

end A108033

/-! ## A108033.P9720351501205404464

`A049450(n)*A094587(A167614(n+1))`
-/

namespace A108033.P9720351501205404464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049450 n * A094587 (A167614 (n + 1)).toNat

end

end A108033.P9720351501205404464

namespace A108033

/-- `A049450(n)*A094587(A167614(n+1))` -/
def P9720351501205404464.Spec : Prop :=
  ∀ n, P9720351501205404464.a n = A108033 (n + 2)

end A108033

/-!
# A108034: n!*(9*n^4-78*n^3+235*n^2-438*n+680)/72.

The programs for A108034, the canonical program `A108034.P4888784378222429153` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108034 has offset 4).

The definition of A108034 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108034.P4888784378222429153

`(n+4)!*(9*(n+4)^4-78*(n+4)^3+235*(n+4)²-438*(n+4)+680)/72`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108034

/-- `(n+4)!*(9*(n+4)^4-78*(n+4)^3+235*(n+4)²-438*(n+4)+680)/72` -/
def P4888784378222429153.Spec : Prop :=
  ∀ n, P4888784378222429153.a n = (A108034 (n + 4) : ℚ)

end A108034

/-!
# A108035: Triangle read by rows: n-th row consists of n copies of the n-th nonzero Fibonacci number.

The programs for A108035, the canonical program `A108035.P5732981033383967409` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108035 has offset 1).

The definition of A108035 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108035.P5732981033383967409

`1+∑[T(n-2,k)+T(n-1,k)]` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108035

/-- `1+∑[T(n-2,k)+T(n-1,k)]` -/
def P5732981033383967409.Spec : Prop :=
  ∀ n, (P5732981033383967409.a n : ℤ) = A108035 (n + 1)

theorem P5732981033383967409.correct : P5732981033383967409.Spec := by
  intro n
  simp only [A108035, Nat.add_sub_cancel]

end A108035

/-! ## A108035.P16754134501497689385

`round(ϕ*a(n-1))-T(n-1,k-1)` with `a(0)=1`
-/

namespace A108035.P16754134501497689385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ)) - SequenceMachineLib.triUpLeft a n

end

end A108035.P16754134501497689385

namespace A108035

/-- `round(ϕ*a(n-1))-T(n-1,k-1)` -/
def P16754134501497689385.Spec : Prop :=
  ∀ n, P16754134501497689385.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P16687703781999203239

`round(a(n-(1+col(n)))/(ϕ-1))` with `a(0)=1`
-/

namespace A108035.P16687703781999203239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway ((a (n - (1 + SequenceMachineLib.triCol n)) : ℝ) / (Real.goldenRatio - 1))

end

end A108035.P16687703781999203239

namespace A108035

/-- `round(a(n-(1+col(n)))/(ϕ-1))` -/
def P16687703781999203239.Spec : Prop :=
  ∀ n, P16687703781999203239.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P8820183772317642753

`A000045(2+row(n))`
-/

namespace A108035.P8820183772317642753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 + SequenceMachineLib.triRow n)

end

end A108035.P8820183772317642753

namespace A108035

/-- `A000045(2+row(n))` -/
def P8820183772317642753.Spec : Prop :=
  ∀ n, P8820183772317642753.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P7260436912236498118

`A212804(3+row(n))`
-/

namespace A108035.P7260436912236498118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (3 + SequenceMachineLib.triRow n)

end

end A108035.P7260436912236498118

namespace A108035

/-- `A212804(3+row(n))` -/
def P7260436912236498118.Spec : Prop :=
  ∀ n, P7260436912236498118.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P17206695749628714278

`A324969(3+row(n))`
-/

namespace A108035.P17206695749628714278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 (3 + SequenceMachineLib.triRow n)

end

end A108035.P17206695749628714278

namespace A108035

/-- `A324969(3+row(n))` -/
def P17206695749628714278.Spec : Prop :=
  ∀ n, P17206695749628714278.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P7548519247176211481

`A096748(2*row(n))`
-/

namespace A108035.P7548519247176211481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096748 (2 * SequenceMachineLib.triRow n)

end

end A108035.P7548519247176211481

namespace A108035

/-- `A096748(2*row(n))` -/
def P7548519247176211481.Spec : Prop :=
  ∀ n, P7548519247176211481.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P11014285613403286605

`A035506(n-col(n))`
-/

namespace A108035.P11014285613403286605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035506 (n - SequenceMachineLib.triCol n)

end

end A108035.P11014285613403286605

namespace A108035

/-- `A035506(n-col(n))` -/
def P11014285613403286605.Spec : Prop :=
  ∀ n, P11014285613403286605.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P13237597081889505829

`A094442(n-col(n))`
-/

namespace A108035.P13237597081889505829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094442 (n - SequenceMachineLib.triCol n)

end

end A108035.P13237597081889505829

namespace A108035

/-- `A094442(n-col(n))` -/
def P13237597081889505829.Spec : Prop :=
  ∀ n, P13237597081889505829.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P8532556412618438988

`A122075(n-col(n))`
-/

namespace A108035.P8532556412618438988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122075 (n - SequenceMachineLib.triCol n)

end

end A108035.P8532556412618438988

namespace A108035

/-- `A122075(n-col(n))` -/
def P8532556412618438988.Spec : Prop :=
  ∀ n, P8532556412618438988.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P15224906487401562959

`A154929(n-col(n))`
-/

namespace A108035.P15224906487401562959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154929 (n - SequenceMachineLib.triCol n)

end

end A108035.P15224906487401562959

namespace A108035

/-- `A154929(n-col(n))` -/
def P15224906487401562959.Spec : Prop :=
  ∀ n, P15224906487401562959.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P11749724783217927320

`A053602(2*(row(n)+2))`
-/

namespace A108035.P11749724783217927320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (2 * (SequenceMachineLib.triRow n + 2))

end

end A108035.P11749724783217927320

namespace A108035

/-- `A053602(2*(row(n)+2))` -/
def P11749724783217927320.Spec : Prop :=
  ∀ n, P11749724783217927320.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P11940450068586641689

`A035513(n+1-col(n))`
-/

namespace A108035.P11940450068586641689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035513 (n + 1 - SequenceMachineLib.triCol n)

end

end A108035.P11940450068586641689

namespace A108035

/-- `A035513(n+1-col(n))` -/
def P11940450068586641689.Spec : Prop :=
  ∀ n, P11940450068586641689.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P3647232384915046617

`A127647(n)+a(n-1)` with `a(0)=1`
-/

namespace A108035.P3647232384915046617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A127647 n + a (n - 1)

end

end A108035.P3647232384915046617

namespace A108035

/-- `A127647(n)+a(n-1)` -/
def P3647232384915046617.Spec : Prop :=
  ∀ n, P3647232384915046617.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P2347030725510901932

`A000071(∑[char[∑[n]]]+1)+1`
-/

namespace A108035.P2347030725510901932
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + 1

end

end A108035.P2347030725510901932

namespace A108035

/-- `A000071(∑[char[∑[n]]]+1)+1` -/
def P2347030725510901932.Spec : Prop :=
  ∀ n, P2347030725510901932.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P17585082626637623792

`A001611(∑[char[∑[n]]]+1)-1`
-/

namespace A108035.P17585082626637623792
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - 1

end

end A108035.P17585082626637623792

namespace A108035

/-- `A001611(∑[char[∑[n]]]+1)-1` -/
def P17585082626637623792.Spec : Prop :=
  ∀ n, P17585082626637623792.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P12202467533765716553

`max(A171730(n+1), a(n-1))` with `a(0)=1`
-/

namespace A108035.P12202467533765716553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  max (A171730 (n + 1)) (a (n - 1))

end

end A108035.P12202467533765716553

namespace A108035

/-- `max(A171730(n+1), a(n-1))` -/
def P12202467533765716553.Spec : Prop :=
  ∀ n, P12202467533765716553.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P11333613884502352550

`max(A178534(n+1), a(n-1))` with `a(0)=1`
-/

namespace A108035.P11333613884502352550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  max (A178534 (n + 1)) (a (n - 1))

end

end A108035.P11333613884502352550

namespace A108035

/-- `max(A178534(n+1), a(n-1))` -/
def P11333613884502352550.Spec : Prop :=
  ∀ n, P11333613884502352550.a n = A108035 (n + 1)

end A108035

/-! ## A108035.P2846511062535510826

`max(A386214(n+1), a(n-1))` with `a(0)=1`
-/

namespace A108035.P2846511062535510826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  max (A386214 (n + 1)) (a (n - 1))

end

end A108035.P2846511062535510826

namespace A108035

/-- `max(A386214(n+1), a(n-1))` -/
def P2846511062535510826.Spec : Prop :=
  ∀ n, P2846511062535510826.a n = A108035 (n + 1)

end A108035

/-!
# A108036: Triangle read by rows: the triangle in A108035 surrounded by a border of 0's.

The programs for A108036, the canonical program `A108036.P4284321019539104631` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108036 has offset 0).

The definition of A108036 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108036.P2296774583963516732

`A000045(row(n)%A008288(n))`
-/

namespace A108036.P2296774583963516732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Int.tmod (SequenceMachineLib.triRow n : ℤ) (A008288 n)).toNat

end

end A108036.P2296774583963516732

namespace A108036

/-- `A000045(row(n)%A008288(n))` -/
def P2296774583963516732.Spec : Prop :=
  ∀ n, P2296774583963516732.a n = A108036 n

end A108036

/-! ## A108036.P4284321019539104631

`A108037((n-1)%A007318(n)²)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108036

/-- `A108037((n-1)%A007318(n)²)` -/
def P4284321019539104631.Spec : Prop :=
  ∀ n, P4284321019539104631.a n = A108036 n

theorem P4284321019539104631.correct : P4284321019539104631.Spec := by
  intro n
  simp only [A108036]

end A108036

/-! ## A108036.P12759566256081039087

`A108037((n+1)%A287326(n)²)`
-/

namespace A108036.P12759566256081039087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108037 (Int.tmod (n + 1 : ℤ) (A287326 n ^ 2)).toNat

end

end A108036.P12759566256081039087

namespace A108036

/-- `A108037((n+1)%A287326(n)²)` -/
def P12759566256081039087.Spec : Prop :=
  ∀ n, P12759566256081039087.a n = A108036 n

end A108036

/-! ## A108036.P17581003244686887155

`A000045(A003056(n))%A119726(n+1)`
-/

namespace A108036.P17581003244686887155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 (A003056 n).toNat) (A119726 (n + 1))

end

end A108036.P17581003244686887155

namespace A108036

/-- `A000045(A003056(n))%A119726(n+1)` -/
def P17581003244686887155.Spec : Prop :=
  ∀ n, P17581003244686887155.a n = A108036 n

end A108036

/-! ## A108036.P6072782110350704914

`A108037(n%A056940(n))`
-/

namespace A108036.P6072782110350704914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108037 (Int.tmod (n : ℤ) (A056940 n)).toNat

end

end A108036.P6072782110350704914

namespace A108036

/-- `A108037(n%A056940(n))` -/
def P6072782110350704914.Spec : Prop :=
  ∀ n, P6072782110350704914.a n = A108036 n

end A108036

/-! ## A108036.P4662703901415025385

`A000045(row(n))%A173077(n)`
-/

namespace A108036.P4662703901415025385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 (SequenceMachineLib.triRow n)) (A173077 n)

end

end A108036.P4662703901415025385

namespace A108036

/-- `A000045(row(n))%A173077(n)` -/
def P4662703901415025385.Spec : Prop :=
  ∀ n, P4662703901415025385.a n = A108036 n

end A108036

/-! ## A108036.P3516240163367233578

`A108037(n%A015117(n))`
-/

namespace A108036.P3516240163367233578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108037 (Int.tmod (n : ℤ) (A015117 n)).toNat

end

end A108036.P3516240163367233578

namespace A108036

/-- `A108037(n%A015117(n))` -/
def P3516240163367233578.Spec : Prop :=
  ∀ n, P3516240163367233578.a n = A108036 n

end A108036

/-! ## A108036.P16461684664289211997

`A108037(n)%A015118(n)`
-/

namespace A108036.P16461684664289211997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108037 n) (A015118 n)

end

end A108036.P16461684664289211997

namespace A108036

/-- `A108037(n)%A015118(n)` -/
def P16461684664289211997.Spec : Prop :=
  ∀ n, P16461684664289211997.a n = A108036 n

end A108036

/-! ## A108036.P1237832496489375823

`A108037(n)%A008300(n)`
-/

namespace A108036.P1237832496489375823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108037 n) (A008300 n)

end

end A108036.P1237832496489375823

namespace A108036

/-- `A108037(n)%A008300(n)` -/
def P1237832496489375823.Spec : Prop :=
  ∀ n, P1237832496489375823.a n = A108036 n

end A108036

/-! ## A108036.P1043875180999238770

`A000045(A003056(n))%A008300(n)`
-/

namespace A108036.P1043875180999238770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000045 (A003056 n).toNat) (A008300 n)

end

end A108036.P1043875180999238770

namespace A108036

/-- `A000045(A003056(n))%A008300(n)` -/
def P1043875180999238770.Spec : Prop :=
  ∀ n, P1043875180999238770.a n = A108036 n

end A108036

/-! ## A108036.P17953447745685885538

`A212804(A002024(n+1))%A209330(n)`
-/

namespace A108036.P17953447745685885538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A212804 (A002024 (n + 1)).toNat) (A209330 n)

end

end A108036.P17953447745685885538

namespace A108036

/-- `A212804(A002024(n+1))%A209330(n)` -/
def P17953447745685885538.Spec : Prop :=
  ∀ n, P17953447745685885538.a n = A108036 n

end A108036

/-!
# A108037: Triangle read by rows: n-th row is n-th nonzero Fibonacci number repeated n+1 times.

The programs for A108037, the canonical program `A108037.P18090434977141580703` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108037 has offset 0).

The definition of A108037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108037.P18090434977141580703

`∑[T(n-2,k)+T(n-1,k)]` with `a(0)=0, a(1)=1, a(2)=0, a(3)=0`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108037

/-- `∑[T(n-2,k)+T(n-1,k)]` -/
def P18090434977141580703.Spec : Prop :=
  ∀ n, (P18090434977141580703.a n : ℤ) = A108037 n

theorem P18090434977141580703.correct : P18090434977141580703.Spec := by
  intro n
  simp only [A108037]

end A108037

/-! ## A108037.P3915738419537747136

`T(n-2,k)+a(n+1-row(n))` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A108037.P3915738419537747136
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  SequenceMachineLib.triUp2 a n + a (n + 1 - SequenceMachineLib.triRow n)

end

end A108037.P3915738419537747136

namespace A108037

/-- `T(n-2,k)+a(n+1-row(n))` -/
def P3915738419537747136.Spec : Prop :=
  ∀ n, (P3915738419537747136.a n : ℤ) = A108037 n

end A108037

/-! ## A108037.P3211514340446614386

`A000045(row(n))`
-/

namespace A108037.P3211514340446614386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.triRow n)

end

end A108037.P3211514340446614386

namespace A108037

/-- `A000045(row(n))` -/
def P3211514340446614386.Spec : Prop :=
  ∀ n, P3211514340446614386.a n = A108037 n

end A108037

/-! ## A108037.P2521889888641364545

`A212804(fp[∑[n]])`
-/

namespace A108037.P2521889888641364545
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (SequenceMachineLib.nth (fun j => n < f1 j) 0)

end

end A108037.P2521889888641364545

namespace A108037

/-- `A212804(fp[∑[n]])` -/
def P2521889888641364545.Spec : Prop :=
  ∀ n, P2521889888641364545.a n = A108037 n

end A108037

/-! ## A108037.P17103039801738891959

`abs(A236191(row(n)))`
-/

namespace A108037.P17103039801738891959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A236191 (SequenceMachineLib.triRow n)|

end

end A108037.P17103039801738891959

namespace A108037

/-- `abs(A236191(row(n)))` -/
def P17103039801738891959.Spec : Prop :=
  ∀ n, P17103039801738891959.a n = A108037 n

end A108037

/-! ## A108037.P18352014083108884921

`sqrt(A007598(row(n)))`
-/

namespace A108037.P18352014083108884921
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A007598 (SequenceMachineLib.triRow n) : ℝ)

end

end A108037.P18352014083108884921

namespace A108037

/-- `sqrt(A007598(row(n)))` -/
def P18352014083108884921.Spec : Prop :=
  ∀ n, P18352014083108884921.a n = (A108037 n : ℝ)

end A108037

/-! ## A108037.P14255281587879119875

`col(A382608(row(n)))`
-/

namespace A108037.P14255281587879119875
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A382608 (SequenceMachineLib.triRow n)).toNat

end

end A108037.P14255281587879119875

namespace A108037

/-- `col(A382608(row(n)))` -/
def P14255281587879119875.Spec : Prop :=
  ∀ n, (P14255281587879119875.a n : ℤ) = A108037 n

end A108037

/-! ## A108037.P5478851763242590930

`row(A033192(row(n)))`
-/

namespace A108037.P5478851763242590930
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A033192 (SequenceMachineLib.triRow n)).toNat

end

end A108037.P5478851763242590930

namespace A108037

/-- `row(A033192(row(n)))` -/
def P5478851763242590930.Spec : Prop :=
  ∀ n, (P5478851763242590930.a n : ℤ) = A108037 n

end A108037

/-! ## A108037.P16227229633515957804

`A001611(row(n))-1`
-/

namespace A108037.P16227229633515957804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (SequenceMachineLib.triRow n) - 1

end

end A108037.P16227229633515957804

namespace A108037

/-- `A001611(row(n))-1` -/
def P16227229633515957804.Spec : Prop :=
  ∀ n, P16227229633515957804.a n = A108037 n

end A108037

/-! ## A108037.P2021416158669410431

`A053602(2*row(n))`
-/

namespace A108037.P2021416158669410431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (2 * SequenceMachineLib.triRow n)

end

end A108037.P2021416158669410431

namespace A108037

/-- `A053602(2*row(n))` -/
def P2021416158669410431.Spec : Prop :=
  ∀ n, P2021416158669410431.a n = A108037 n

end A108037

/-! ## A108037.P10600809396155612232

`A108362(xor(1, row(n)))`
-/

namespace A108037.P10600809396155612232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108362 (Nat.xor 1 (SequenceMachineLib.triRow n))

end

end A108037.P10600809396155612232

namespace A108037

/-- `A108362(xor(1, row(n)))` -/
def P10600809396155612232.Spec : Prop :=
  ∀ n, P10600809396155612232.a n = A108037 n

end A108037

/-! ## A108037.P13819933571144793646

`ceil(A062114(row(n))/2)`
-/

namespace A108037.P13819933571144793646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A062114 (SequenceMachineLib.triRow n) : ℚ) / 2⌉

end

end A108037.P13819933571144793646

namespace A108037

/-- `ceil(A062114(row(n))/2)` -/
def P13819933571144793646.Spec : Prop :=
  ∀ n, P13819933571144793646.a n = A108037 n

end A108037

/-! ## A108037.P15721999842343182975

`max(A159864(n), a(n-1))` with `a(0)=0`
-/

namespace A108037.P15721999842343182975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  max (A159864 n) (a (n - 1))

end

end A108037.P15721999842343182975

namespace A108037

/-- `max(A159864(n), a(n-1))` -/
def P15721999842343182975.Spec : Prop :=
  ∀ n, P15721999842343182975.a n = A108037 n

end A108037

/-! ## A108037.P10174455776678410666

`max(A174430(n), a(n-1))` with `a(0)=0`
-/

namespace A108037.P10174455776678410666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  max (A174430 n) (a (n - 1))

end

end A108037.P10174455776678410666

namespace A108037

/-- `max(A174430(n), a(n-1))` -/
def P10174455776678410666.Spec : Prop :=
  ∀ n, P10174455776678410666.a n = A108037 n

end A108037

/-! ## A108037.P4750109862907764483

`A017125(A057944(n))`
-/

namespace A108037.P4750109862907764483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017125 (A057944 n).toNat

end

end A108037.P4750109862907764483

namespace A108037

/-- `A017125(A057944(n))` -/
def P4750109862907764483.Spec : Prop :=
  ∀ n, P4750109862907764483.a n = A108037 n

end A108037

/-! ## A108037.P10614185443164505549

`A129982(A131507(n))`
-/

namespace A108037.P10614185443164505549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129982 (A131507 n).toNat

end

end A108037.P10614185443164505549

namespace A108037

/-- `A129982(A131507(n))` -/
def P10614185443164505549.Spec : Prop :=
  ∀ n, P10614185443164505549.a n = A108037 n

end A108037

/-! ## A108037.P14002586118665335572

`A265753(A005145(n+1))`
-/

namespace A108037.P14002586118665335572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265753 (A005145 (n + 1)).toNat

end

end A108037.P14002586118665335572

namespace A108037

/-- `A265753(A005145(n+1))` -/
def P14002586118665335572.Spec : Prop :=
  ∀ n, P14002586118665335572.a n = A108037 n

end A108037

/-! ## A108037.P15231962337918852969

`A247049(A111652(n+1))`
-/

namespace A108037.P15231962337918852969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247049 (A111652 (n + 1)).toNat

end

end A108037.P15231962337918852969

namespace A108037

/-- `A247049(A111652(n+1))` -/
def P15231962337918852969.Spec : Prop :=
  ∀ n, P15231962337918852969.a n = A108037 n

end A108037

/-! ## A108037.P7124627319110051102

`A050610(n-A002262(n))`
-/

namespace A108037.P7124627319110051102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050610 ((n : ℤ) - A002262 n).toNat

end

end A108037.P7124627319110051102

namespace A108037

/-- `A050610(n-A002262(n))` -/
def P7124627319110051102.Spec : Prop :=
  ∀ n, P7124627319110051102.a n = A108037 n

end A108037

/-!
# A108038: Triangle read by rows: g.f. = (x+y+x*y)/((1-x-x^2)*(1-y-y^2)).

The programs for A108038, the canonical program `A108038.P12143658067925174717` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108038 has offset 0).

The definition of A108038 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108038.P12143658067925174717

`A000045(col(n))*A000045(row(n)-col(n)+2)+A000045(col(n)+1)*A000045(row(n)-col(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108038

/-- `A000045(col(n))*A000045(row(n)-col(n)+2)+A000045(col(n)+1)*A000045(row(n)-col(n))` -/
def P12143658067925174717.Spec : Prop :=
  ∀ n, P12143658067925174717.a n = A108038 n

theorem P12143658067925174717.correct : P12143658067925174717.Spec := by
  intro n
  simp only [A108038]

end A108038

/-! ## A108038.P4361987690758279684

`A098356(n)+A039913(n)`
-/

namespace A108038.P4361987690758279684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098356 n + A039913 n

end

end A108038.P4361987690758279684

namespace A108038

/-- `A098356(n)+A039913(n)` -/
def P4361987690758279684.Spec : Prop :=
  ∀ n, P4361987690758279684.a n = A108038 n

end A108038

/-! ## A108038.P748003239838837553

`A108037(n)+2*A098356(n)`
-/

namespace A108038.P748003239838837553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108037 n + 2 * A098356 n

end

end A108038.P748003239838837553

namespace A108038

/-- `A108037(n)+2*A098356(n)` -/
def P748003239838837553.Spec : Prop :=
  ∀ n, P748003239838837553.a n = A108038 n

end A108038

/-! ## A108038.P10650244826733274622

`2*A039913(n)-A108037(n)`
-/

namespace A108038.P10650244826733274622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A039913 n - A108037 n

end

end A108038.P10650244826733274622

namespace A108038

/-- `2*A039913(n)-A108037(n)` -/
def P10650244826733274622.Spec : Prop :=
  ∀ n, P10650244826733274622.a n = A108038 n

end A108038

/-! ## A108038.P1918973566430791633

`A000045(A003056(n))+2*A098356(n)`
-/

namespace A108038.P1918973566430791633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A003056 n).toNat + 2 * A098356 n

end

end A108038.P1918973566430791633

namespace A108038

/-- `A000045(A003056(n))+2*A098356(n)` -/
def P1918973566430791633.Spec : Prop :=
  ∀ n, P1918973566430791633.a n = A108038 n

end A108038

/-! ## A108038.P11304022442880464303

`2*A039913(n)-A039913(A057944(n))`
-/

namespace A108038.P11304022442880464303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A039913 n - A039913 (A057944 n).toNat

end

end A108038.P11304022442880464303

namespace A108038

/-- `2*A039913(n)-A039913(A057944(n))` -/
def P11304022442880464303.Spec : Prop :=
  ∀ n, P11304022442880464303.a n = A108038 n

end A108038

/-! ## A108038.P16845118864791110808

`A005843(A039913(n))-A039913(A057944(n))`
-/

namespace A108038.P16845118864791110808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A039913 n).toNat - A039913 (A057944 n).toNat

end

end A108038.P16845118864791110808

namespace A108038

/-- `A005843(A039913(n))-A039913(A057944(n))` -/
def P16845118864791110808.Spec : Prop :=
  ∀ n, P16845118864791110808.a n = A108038 n

end A108038

/-! ## A108038.P18420160293009034036

`A106408(n+1)-A058071(n)`
-/

namespace A108038.P18420160293009034036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106408 (n + 1) - A058071 n

end

end A108038.P18420160293009034036

namespace A108038

/-- `A106408(n+1)-A058071(n)` -/
def P18420160293009034036.Spec : Prop :=
  ∀ n, P18420160293009034036.a n = A108038 n

end A108038

/-!
# A108040: Reflection of triangle in A008280 in vertical axis.

The programs for A108040, the canonical program `A108040.P9717987136740058663` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108040 has offset 0).

The definition of A108040 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008280, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A108040.P9717987136740058663

`A008280(C(row(n)+1, 2)+row(n)-col(n))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A108040

/-- `A008280(C(row(n)+1, 2)+row(n)-col(n))` -/
def P9717987136740058663.Spec : Prop :=
  ∀ n, P9717987136740058663.a n = A108040 n

theorem P9717987136740058663.correct : P9717987136740058663.Spec := by
  intro n
  simp only [A108040]

end A108040

/-! ## A108040.P8905302678868812728

`A008280(∑[char[∑[n]]]²-(n+1))`
-/

namespace A108040.P8905302678868812728
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008280 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - (n + 1))

end

end A108040.P8905302678868812728

namespace A108040

/-- `A008280(∑[char[∑[n]]]²-(n+1))` -/
def P8905302678868812728.Spec : Prop :=
  ∀ n, P8905302678868812728.a n = A108040 n

end A108040

/-! ## A108040.P8115151409244734346

`A008281(A056011(1+n)-1)`
-/

namespace A108040.P8115151409244734346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008281 (A056011 (1 + n) - 1).toNat

end

end A108040.P8115151409244734346

namespace A108040

/-- `A008281(A056011(1+n)-1)` -/
def P8115151409244734346.Spec : Prop :=
  ∀ n, P8115151409244734346.a n = A108040 n

end A108040

/-!
# A108042: Leading diagonal of triangle A108041.

The programs for A108042, there is no canonical definition to state claims against.
-/

/-! ## A108042.P5005651139246549530

`A108041(∑[n])`
-/

namespace A108042.P5005651139246549530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108041 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108042.P5005651139246549530

/-! ## A108042.P3325563763175125582

`A235130(A322940(n))`
-/

namespace A108042.P3325563763175125582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235130 (A322940 n).toNat

end

end A108042.P3325563763175125582

/-!
# A108043: Row sums of triangle A108041.

The programs for A108043, there is no canonical definition to state claims against.
-/

/-! ## A108043.P9351939301459608012

`Δ[A108042(n)+∑[A108042(n)]]`
-/

namespace A108043.P9351939301459608012
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108042 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108042 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108043.P9351939301459608012

/-! ## A108043.P12231247110631404397

`A108042(n+1)+Δ[A108042(n)]`
-/

namespace A108043.P12231247110631404397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108042 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108042 (n + 1) + (f1 (n + 1) - f1 n)

end

end A108043.P12231247110631404397

/-!
# A108044: Triangle read by rows: right half of Pascal's triangle (A007318) interspersed with 0's.

The programs for A108044, the canonical program `A108044.P8862669361882078575` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108044 has offset 0).

The definition of A108044 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108044.P14364383539843224285

`(1+a(n-1))*(T(n-1,k-1)+T(n-1,k+1))` with `a(0)=1`
-/

namespace A108044.P14364383539843224285
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (1 + a (n - 1)) * (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpRight a n)

end

end A108044.P14364383539843224285

namespace A108044

/-- `(1+a(n-1))*(T(n-1,k-1)+T(n-1,k+1))` -/
def P14364383539843224285.Spec : Prop :=
  ∀ n, (P14364383539843224285.a n : ℤ) = A108044 n

end A108044

/-! ## A108044.P16927846500057993798

`(T(n-1,k-1)+T(n-1,k+1))*(T(T(n-1,k-1), 2*T(n-1,k-1))+1)` with `a(0)=1`
-/

namespace A108044.P16927846500057993798
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpRight a n) * (SequenceMachineLib.triAt a ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUpLeft a n : ℤ) + 1)

end

end A108044.P16927846500057993798

namespace A108044

/-- `(T(n-1,k-1)+T(n-1,k+1))*(T(T(n-1,k-1), 2*T(n-1,k-1))+1)` -/
def P16927846500057993798.Spec : Prop :=
  ∀ n, (P16927846500057993798.a n : ℤ) = A108044 n

end A108044

/-! ## A108044.P12796500948044706391

`(1+(-1)^(row(n)-col(n)))/2*C(row(n), floor((row(n)-col(n))/2))`
-/

namespace A108044.P12796500948044706391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (-1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)) / 2 * (Nat.choose (SequenceMachineLib.triRow n) ⌊((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℚ) / 2⌋.toNat : ℚ)

end

end A108044.P12796500948044706391

namespace A108044

/-- `(1+(-1)^(row(n)-col(n)))/2*C(row(n), floor((row(n)-col(n))/2))` -/
def P12796500948044706391.Spec : Prop :=
  ∀ n, P12796500948044706391.a n = (A108044 n : ℚ)

end A108044

/-! ## A108044.P7574098386148527545

`abs(A120616(n))`
-/

namespace A108044.P7574098386148527545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A120616 n|

end

end A108044.P7574098386148527545

namespace A108044

/-- `abs(A120616(n))` -/
def P7574098386148527545.Spec : Prop :=
  ∀ n, P7574098386148527545.a n = A108044 n

end A108044

/-! ## A108044.P9355703134735792837

`A109187(n)/A046854(n)`
-/

namespace A108044.P9355703134735792837
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109187 n : ℚ) / (A046854 n : ℚ)

end

end A108044.P9355703134735792837

namespace A108044

/-- `A109187(n)/A046854(n)` -/
def P9355703134735792837.Spec : Prop :=
  ∀ n, P9355703134735792837.a n = (A108044 n : ℚ)

end A108044

/-! ## A108044.P14701602218223355869

`A109187(n)/A134513(n)`
-/

namespace A108044.P14701602218223355869
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109187 n : ℚ) / (A134513 n : ℚ)

end

end A108044.P14701602218223355869

namespace A108044

/-- `A109187(n)/A134513(n)` -/
def P14701602218223355869.Spec : Prop :=
  ∀ n, P14701602218223355869.a n = (A108044 n : ℚ)

end A108044

/-! ## A108044.P549132321982191109

`gcd(A000038(n), A120616(n))`
-/

namespace A108044.P549132321982191109
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A120616 n)

end

end A108044.P549132321982191109

namespace A108044

/-- `gcd(A000038(n), A120616(n))` -/
def P549132321982191109.Spec : Prop :=
  ∀ n, (P549132321982191109.a n : ℤ) = A108044 n

end A108044

/-! ## A108044.P12772680217340304554

`lcm(A020985(n), A120616(n))`
-/

namespace A108044.P12772680217340304554
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A120616 n)

end

end A108044.P12772680217340304554

namespace A108044

/-- `lcm(A020985(n), A120616(n))` -/
def P12772680217340304554.Spec : Prop :=
  ∀ n, (P12772680217340304554.a n : ℤ) = A108044 n

end A108044

/-! ## A108044.P8862669361882078575

`A061554(n)*A128174(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108044

/-- `A061554(n)*A128174(n+1)` -/
def P8862669361882078575.Spec : Prop :=
  ∀ n, P8862669361882078575.a n = A108044 n

theorem P8862669361882078575.correct : P8862669361882078575.Spec := by
  intro n
  simp only [A108044]

end A108044

/-! ## A108044.P1876086428948851699

`A109187(n)/A134505(n+1)`
-/

namespace A108044.P1876086428948851699
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109187 n : ℚ) / (A134505 (n + 1) : ℚ)

end

end A108044.P1876086428948851699

namespace A108044

/-- `A109187(n)/A134505(n+1)` -/
def P1876086428948851699.Spec : Prop :=
  ∀ n, P1876086428948851699.a n = (A108044 n : ℚ)

end A108044

/-! ## A108044.P7557399617557585630

`(A117178(n)+A053121(n))/2`
-/

namespace A108044.P7557399617557585630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A117178 n + A053121 n : ℚ) / 2

end

end A108044.P7557399617557585630

namespace A108044

/-- `(A117178(n)+A053121(n))/2` -/
def P7557399617557585630.Spec : Prop :=
  ∀ n, P7557399617557585630.a n = (A108044 n : ℚ)

end A108044

/-! ## A108044.P14768397093770672378

`A053121(n)/A039598(n)*A111418(n)`
-/

namespace A108044.P14768397093770672378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053121 n : ℚ) / (A039598 n : ℚ) * (A111418 n : ℚ)

end

end A108044.P14768397093770672378

namespace A108044

/-- `A053121(n)/A039598(n)*A111418(n)` -/
def P14768397093770672378.Spec : Prop :=
  ∀ n, P14768397093770672378.a n = (A108044 n : ℚ)

end A108044

/-! ## A108044.P15932357946789623193

`A061554(n)%(A061554(n)+A053121(n))`
-/

namespace A108044.P15932357946789623193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A061554 n) (A061554 n + A053121 n)

end

end A108044.P15932357946789623193

namespace A108044

/-- `A061554(n)%(A061554(n)+A053121(n))` -/
def P15932357946789623193.Spec : Prop :=
  ∀ n, P15932357946789623193.a n = A108044 n

end A108044

/-! ## A108044.P10218687987822002334

`A053121(n)^A053121(n+1)*A061554(n)`
-/

namespace A108044.P10218687987822002334
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053121 n : ℚ) ^ (A053121 (n + 1) : ℤ) * (A061554 n : ℚ)

end

end A108044.P10218687987822002334

namespace A108044

/-- `A053121(n)^A053121(n+1)*A061554(n)` -/
def P10218687987822002334.Spec : Prop :=
  ∀ n, P10218687987822002334.a n = (A108044 n : ℚ)

end A108044

/-! ## A108044.P4957081223731230528

`A128174(n+1)*A249095(A063657(n+1)-1)`
-/

namespace A108044.P4957081223731230528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128174 (n + 1) * A249095 (A063657 (n + 1) - 1).toNat

end

end A108044.P4957081223731230528

namespace A108044

/-- `A128174(n+1)*A249095(A063657(n+1)-1)` -/
def P4957081223731230528.Spec : Prop :=
  ∀ n, P4957081223731230528.a n = A108044 n

end A108044

/-!
# A108045: Triangle read by rows: lower triangular matrix obtained by inverting the lower triangular matrix in A108044.

The programs for A108045, the canonical program `A108045.P2627185786432173892` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108045 has offset 0).

The definition of A108045 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108045.P2627185786432173892

`T(n-1,k-1)-T(n-2,k)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=-2`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108045

/-- `T(n-1,k-1)-T(n-2,k)` -/
def P2627185786432173892.Spec : Prop :=
  ∀ n, P2627185786432173892.a n = A108045 n

theorem P2627185786432173892.correct : P2627185786432173892.Spec := by
  intro n
  simp only [A108045]

end A108045

/-! ## A108045.P18206147790763832184

`A117179(n)+T(n-1,k+1)` with `a(0)=1`
-/

namespace A108045.P18206147790763832184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A117179 n + SequenceMachineLib.triUpRight a n

end

end A108045.P18206147790763832184

namespace A108045

/-- `A117179(n)+T(n-1,k+1)` -/
def P18206147790763832184.Spec : Prop :=
  ∀ n, P18206147790763832184.a n = A108045 n

end A108045

/-! ## A108045.P16968537899506256008

`A127672(abs(1-n)+1)`
-/

namespace A108045.P16968537899506256008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127672 (|1 - (n : ℤ)| + 1).toNat

end

end A108045.P16968537899506256008

namespace A108045

/-- `A127672(abs(1-n)+1)` -/
def P16968537899506256008.Spec : Prop :=
  ∀ n, P16968537899506256008.a n = A108045 n

end A108045

/-! ## A108045.P12076455316260345312

`A127672(n)-C(2, n+2)`
-/

namespace A108045.P12076455316260345312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127672 n - (Nat.choose 2 (n + 2) : ℤ)

end

end A108045.P12076455316260345312

namespace A108045

/-- `A127672(n)-C(2, n+2)` -/
def P12076455316260345312.Spec : Prop :=
  ∀ n, P12076455316260345312.a n = A108045 n

end A108045

/-! ## A108045.P7005181171138599307

`A127672(n)-A000007(n)`
-/

namespace A108045.P7005181171138599307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127672 n - A000007 n

end

end A108045.P7005181171138599307

namespace A108045

/-- `A127672(n)-A000007(n)` -/
def P7005181171138599307.Spec : Prop :=
  ∀ n, P7005181171138599307.a n = A108045 n

end A108045

/-! ## A108045.P13495650889799729810

`A123185(n)*A369736(n)`
-/

namespace A108045.P13495650889799729810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123185 n * A369736 n

end

end A108045.P13495650889799729810

namespace A108045

/-- `A123185(n)*A369736(n)` -/
def P13495650889799729810.Spec : Prop :=
  ∀ n, P13495650889799729810.a n = A108045 n

end A108045

/-! ## A108045.P11653609715060914123

`A127672(n)/A054977(n)`
-/

namespace A108045.P11653609715060914123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127672 n : ℚ) / (A054977 n : ℚ)

end

end A108045.P11653609715060914123

namespace A108045

/-- `A127672(n)/A054977(n)` -/
def P11653609715060914123.Spec : Prop :=
  ∀ n, P11653609715060914123.a n = (A108045 n : ℚ)

end A108045

/-! ## A108045.P8631500066152709156

`A127672(n)/A141044(n)`
-/

namespace A108045.P8631500066152709156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127672 n : ℚ) / (A141044 n : ℚ)

end

end A108045.P8631500066152709156

namespace A108045

/-- `A127672(n)/A141044(n)` -/
def P8631500066152709156.Spec : Prop :=
  ∀ n, P8631500066152709156.a n = (A108045 n : ℚ)

end A108045

/-! ## A108045.P16387065861187270223

`min(A054334(n), A127672(n))`
-/

namespace A108045.P16387065861187270223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A054334 n) (A127672 n)

end

end A108045.P16387065861187270223

namespace A108045

/-- `min(A054334(n), A127672(n))` -/
def P16387065861187270223.Spec : Prop :=
  ∀ n, P16387065861187270223.a n = A108045 n

end A108045

/-! ## A108045.P16992830234500560497

`min(A094527(n), A127672(n))`
-/

namespace A108045.P16992830234500560497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A094527 n) (A127672 n)

end

end A108045.P16992830234500560497

namespace A108045

/-- `min(A094527(n), A127672(n))` -/
def P16992830234500560497.Spec : Prop :=
  ∀ n, P16992830234500560497.a n = A108045 n

end A108045

/-! ## A108045.P16390990368341307580

`min(A108044(n), A127672(n))`
-/

namespace A108045.P16390990368341307580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A108044 n) (A127672 n)

end

end A108045.P16390990368341307580

namespace A108045

/-- `min(A108044(n), A127672(n))` -/
def P16390990368341307580.Spec : Prop :=
  ∀ n, P16390990368341307580.a n = A108045 n

end A108045

/-! ## A108045.P16694476231305439879

`min(A111125(n), A127672(n))`
-/

namespace A108045.P16694476231305439879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A111125 n) (A127672 n)

end

end A108045.P16694476231305439879

namespace A108045

/-- `min(A111125(n), A127672(n))` -/
def P16694476231305439879.Spec : Prop :=
  ∀ n, P16694476231305439879.a n = A108045 n

end A108045

/-! ## A108045.P13869872850670776407

`A127672(n)/(A169585(n)+1)`
-/

namespace A108045.P13869872850670776407
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127672 n : ℚ) / (A169585 n + 1 : ℚ)

end

end A108045.P13869872850670776407

namespace A108045

/-- `A127672(n)/(A169585(n)+1)` -/
def P13869872850670776407.Spec : Prop :=
  ∀ n, P13869872850670776407.a n = (A108045 n : ℚ)

end A108045

/-! ## A108045.P3740137778970473984

`A127672(n)/A287704(n+1)`
-/

namespace A108045.P3740137778970473984
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127672 n : ℚ) / (A287704 (n + 1) : ℚ)

end

end A108045.P3740137778970473984

namespace A108045

/-- `A127672(n)/A287704(n+1)` -/
def P3740137778970473984.Spec : Prop :=
  ∀ n, P3740137778970473984.a n = (A108045 n : ℚ)

end A108045

/-! ## A108045.P17524913442905411320

`A127672(n)-A000038(n)/2`
-/

namespace A108045.P17524913442905411320
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127672 n : ℚ) - (A000038 n : ℚ) / 2

end

end A108045.P17524913442905411320

namespace A108045

/-- `A127672(n)-A000038(n)/2` -/
def P17524913442905411320.Spec : Prop :=
  ∀ n, P17524913442905411320.a n = (A108045 n : ℚ)

end A108045

/-! ## A108045.P4698200323120093065

`A127672(n)-A000010(n+2)%2`
-/

namespace A108045.P4698200323120093065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127672 n - Int.tmod (A000010 (n + 2)) 2

end

end A108045.P4698200323120093065

namespace A108045

/-- `A127672(n)-A000010(n+2)%2` -/
def P4698200323120093065.Spec : Prop :=
  ∀ n, P4698200323120093065.a n = A108045 n

end A108045

/-! ## A108045.P10435918705271801791

`A127672(n)/gcd(2, A000040(n+1))`
-/

namespace A108045.P10435918705271801791
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127672 n : ℚ) / (Int.gcd 2 (A000040 (n + 1)) : ℚ)

end

end A108045.P10435918705271801791

namespace A108045

/-- `A127672(n)/gcd(2, A000040(n+1))` -/
def P10435918705271801791.Spec : Prop :=
  ∀ n, P10435918705271801791.a n = (A108045 n : ℚ)

end A108045

/-! ## A108045.P6895687171609943709

`A127672(n)-and(1, A006093(n+1))`
-/

namespace A108045.P6895687171609943709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127672 n - Int.land 1 (A006093 (n + 1))

end

end A108045.P6895687171609943709

namespace A108045

/-- `A127672(n)-and(1, A006093(n+1))` -/
def P6895687171609943709.Spec : Prop :=
  ∀ n, P6895687171609943709.a n = A108045 n

end A108045

/-! ## A108045.P6469626021215278000

`A127672(n)-A010054(A010054(n)+n)`
-/

namespace A108045.P6469626021215278000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127672 n - A010054 (A010054 n + (n : ℤ)).toNat

end

end A108045.P6469626021215278000

namespace A108045

/-- `A127672(n)-A010054(A010054(n)+n)` -/
def P6469626021215278000.Spec : Prop :=
  ∀ n, P6469626021215278000.a n = A108045 n

end A108045

/-! ## A108045.P5155865299685568818

`A110162(n)+A127672(n)-A127677(n)`
-/

namespace A108045.P5155865299685568818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110162 n + (A127672 n - A127677 n)

end

end A108045.P5155865299685568818

namespace A108045

/-- `A110162(n)+A127672(n)-A127677(n)` -/
def P5155865299685568818.Spec : Prop :=
  ∀ n, P5155865299685568818.a n = A108045 n

end A108045

/-!
# A108046: Inverse Moebius transform of Fibonacci numbers 0, 1, 1, 2, 3, 5, 8, ...

The programs for A108046, the canonical program `A108046.P11021715180848033602` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108046 has offset 1).

The definition of A108046 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108046.P11021715180848033602

`∑{d}[n+1, A000045(#-1)]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108046

/-- `∑{d}[n+1, A000045(#-1)]` -/
def P11021715180848033602.Spec : Prop :=
  ∀ n, P11021715180848033602.a n = A108046 (n + 1)

theorem P11021715180848033602.correct : P11021715180848033602.Spec := by
  intro n
  simp only [A108046, Nat.add_sub_cancel]

end A108046

/-! ## A108046.P9691290465227177251

`∑{d}[1+n, A212804(#)]`
-/

namespace A108046.P9691290465227177251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A212804 d

end

end A108046.P9691290465227177251

namespace A108046

/-- `∑{d}[1+n, A212804(#)]` -/
def P9691290465227177251.Spec : Prop :=
  ∀ n, P9691290465227177251.a n = A108046 (n + 1)

end A108046

/-! ## A108046.P11230682032218413836

`∑{d}[n+1, A113166(#)*A130054((n+1)/#)]`
-/

namespace A108046.P11230682032218413836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A113166 d * A130054 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A108046.P11230682032218413836

namespace A108046

/-- `∑{d}[n+1, A113166(#)*A130054((n+1)/#)]` -/
def P11230682032218413836.Spec : Prop :=
  ∀ n, P11230682032218413836.a n = A108046 (n + 1)

end A108046

/-! ## A108046.P10910297620473088894

`∑{d}[n+1, A000005(#)*A381936((n+1)/#)]`
-/

namespace A108046.P10910297620473088894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 d * A381936 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A108046.P10910297620473088894

namespace A108046

/-- `∑{d}[n+1, A000005(#)*A381936((n+1)/#)]` -/
def P10910297620473088894.Spec : Prop :=
  ∀ n, P10910297620473088894.a n = A108046 (n + 1)

end A108046

/-! ## A108046.P13158947738065939152

`∑{d}[n+1, A179942(#)*A381936((n+1)/#)]`
-/

namespace A108046.P13158947738065939152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A179942 d * A381936 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A108046.P13158947738065939152

namespace A108046

/-- `∑{d}[n+1, A179942(#)*A381936((n+1)/#)]` -/
def P13158947738065939152.Spec : Prop :=
  ∀ n, P13158947738065939152.a n = A108046 (n + 1)

end A108046

/-! ## A108046.P10166225843984032378

`A245282(n+1)-A007435(n+1)`
-/

namespace A108046.P10166225843984032378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245282 (n + 1) - A007435 (n + 1)

end

end A108046.P10166225843984032378

namespace A108046

/-- `A245282(n+1)-A007435(n+1)` -/
def P10166225843984032378.Spec : Prop :=
  ∀ n, P10166225843984032378.a n = A108046 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10166225843984032378.correct : P10166225843984032378.Spec := by
  intro n
  simp only [A108046, Nat.add_sub_cancel, A108046.P10166225843984032378.a, A108046.P11021715180848033602.f1, A108046.P11021715180848033602.a, A000045, A000045.P11838749114346432762.a, A007435, A007435.P9180709624338983869.a, A245282, A245282.P6452615831386113322.f1, A245282.P6452615831386113322.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108046

/-! ## A108046.P8869475462104553061

`A007435(n+1)+A007435(n+1)-A108031(n+1)`
-/

namespace A108046.P8869475462104553061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007435 (n + 1) + (A007435 (n + 1) - A108031 (n + 1))

end

end A108046.P8869475462104553061

namespace A108046

/-- `A007435(n+1)+A007435(n+1)-A108031(n+1)` -/
def P8869475462104553061.Spec : Prop :=
  ∀ n, P8869475462104553061.a n = A108046 (n + 1)

end A108046

/-! ## A108046.P3204648866153548665

`A100107(n+1)-A245282(n+1)`
-/

namespace A108046.P3204648866153548665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100107 (n + 1) - A245282 (n + 1)

end

end A108046.P3204648866153548665

namespace A108046

/-- `A100107(n+1)-A245282(n+1)` -/
def P3204648866153548665.Spec : Prop :=
  ∀ n, P3204648866153548665.a n = A108046 (n + 1)

end A108046

/-! ## A108046.P10369068084486414780

`2*A007435(n+1)-A108031(n+1)`
-/

namespace A108046.P10369068084486414780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007435 (n + 1) - A108031 (n + 1)

end

end A108046.P10369068084486414780

namespace A108046

/-- `2*A007435(n+1)-A108031(n+1)` -/
def P10369068084486414780.Spec : Prop :=
  ∀ n, P10369068084486414780.a n = A108046 (n + 1)

end A108046

/-! ## A108046.P10823464279089080833

`A034729(n+1)-A130711(n+1)`
-/

namespace A108046.P10823464279089080833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034729 (n + 1) - A130711 (n + 1)

end

end A108046.P10823464279089080833

namespace A108046

/-- `A034729(n+1)-A130711(n+1)` -/
def P10823464279089080833.Spec : Prop :=
  ∀ n, P10823464279089080833.a n = A108046 (n + 1)

end A108046

/-!
# A108047: Concatenation of the previous pair of numbers, with the first two terms both 1.

The programs for A108047, the canonical program `A108047.P16253337058790100000` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108047 has offset 1).

The definition of A108047 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108047.P1188458641701392153

`(10^A000045(n+1)-1)/9`
-/

namespace A108047.P1188458641701392153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 : ℚ) ^ (A000045 (n + 1) : ℤ) - 1) / 9

end

end A108047.P1188458641701392153

namespace A108047

/-- `(10^A000045(n+1)-1)/9` -/
def P1188458641701392153.Spec : Prop :=
  ∀ n, P1188458641701392153.a n = (A108047 (n + 1) : ℚ)

end A108047

/-! ## A108047.P16253337058790100000

`A000042(A000045(n+1))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108047

/-- `A000042(A000045(n+1))` -/
def P16253337058790100000.Spec : Prop :=
  ∀ n, P16253337058790100000.a n = A108047 (n + 1)

theorem P16253337058790100000.correct : P16253337058790100000.Spec := by
  intro n
  simp only [A108047, Nat.add_sub_cancel]

end A108047

/-! ## A108047.P377069618191163431

`A131293(1+n)`
-/

namespace A108047.P377069618191163431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131293 (1 + n)

end

end A108047.P377069618191163431

namespace A108047

/-- `A131293(1+n)` -/
def P377069618191163431.Spec : Prop :=
  ∀ n, P377069618191163431.a n = A108047 (n + 1)

end A108047

/-!
# A108049: Integers k such that 10^k + 43 is a prime number.

The programs for A108049, there is no canonical definition to state claims against.
-/

/-! ## A108049.P11488784157923817317

`A028234(∑[∑[A154245(n+1)]])`
-/

namespace A108049.P11488784157923817317
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154245 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A108049.P11488784157923817317

/-!
# A108050: Integers k such that 10^k+21 is prime.

The programs for A108050, there is no canonical definition to state claims against.
-/

/-! ## A108050.P3718931172789134983

`A008837(n+1)-A108730(A094373(2*n))`
-/

namespace A108050.P3718931172789134983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008837 (n + 1) - A108730 (A094373 (2 * n)).toNat

end

end A108050.P3718931172789134983

/-!
# A108051: a(n+1) = 4*(a(n)+a(n-1)) for n>1, a(1)=1, a(2)=6.

The programs for A108051, the canonical program `A108051.P6197140555649183950` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108051 has offset 0).

The definition of A108051 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108051.P6197140555649183950

`ogf((x+2x^2)/(1-4x-4x^2))`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108051

/-- `ogf((x+2x^2)/(1-4x-4x^2))` -/
def P6197140555649183950.Spec : Prop :=
  ∀ n, P6197140555649183950.a n = A108051 n

theorem P6197140555649183950.correct : P6197140555649183950.Spec := by
  intro n
  simp only [A108051]

end A108051

/-! ## A108051.P14203656388108453725

`4*(a(n-1)+a(n-2))` with `a(0)=0, a(1)=1, a(2)=6`
-/

namespace A108051.P14203656388108453725
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 6] fun n a =>
  4 * (a (n - 1) + a (n - 2))

end

end A108051.P14203656388108453725

namespace A108051

/-- `4*(a(n-1)+a(n-2))` -/
def P14203656388108453725.Spec : Prop :=
  ∀ n, (P14203656388108453725.a n : ℤ) = A108051 n

/-- Found by the tactic `generating_function`. -/
theorem P14203656388108453725.correct : P14203656388108453725.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108051, Nat.add_sub_cancel, A108051.P14203656388108453725.a, A108051.P6197140555649183950.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A108051

/-! ## A108051.P13086471762085936001

`floor(2^(n-1)*A001333(n))`
-/

namespace A108051.P13086471762085936001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A001333 n : ℚ)⌋

end

end A108051.P13086471762085936001

namespace A108051

/-- `floor(2^(n-1)*A001333(n))` -/
def P13086471762085936001.Spec : Prop :=
  ∀ n, P13086471762085936001.a n = A108051 n

end A108051

/-! ## A108051.P11601256759139873218

`abs(floor(2^(n-1))*A123335(n))`
-/

namespace A108051.P11601256759139873218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ * A123335 n|

end

end A108051.P11601256759139873218

namespace A108051

/-- `abs(floor(2^(n-1))*A123335(n))` -/
def P11601256759139873218.Spec : Prop :=
  ∀ n, P11601256759139873218.a n = A108051 n

end A108051

/-! ## A108051.P1878750607879181408

`floor(2^(n-1))*Δ[A000129(n)]`
-/

namespace A108051.P1878750607879181408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ * (f1 (n + 1) - f1 n)

end

end A108051.P1878750607879181408

namespace A108051

/-- `floor(2^(n-1))*Δ[A000129(n)]` -/
def P1878750607879181408.Spec : Prop :=
  ∀ n, P1878750607879181408.a n = A108051 n

end A108051

/-! ## A108051.P13747098406484489297

`floor(2^(n-1))*A249576(3*n+1)`
-/

namespace A108051.P13747098406484489297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ * A249576 (3 * n + 1)

end

end A108051.P13747098406484489297

namespace A108051

/-- `floor(2^(n-1))*A249576(3*n+1)` -/
def P13747098406484489297.Spec : Prop :=
  ∀ n, P13747098406484489297.a n = A108051 n

end A108051

/-! ## A108051.P3900393005679494332

`Δ[ceil(2^(n-1))]*A078057((n-1)%(n+1))`
-/

namespace A108051.P3900393005679494332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A078057 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A108051.P3900393005679494332

namespace A108051

/-- `Δ[ceil(2^(n-1))]*A078057((n-1)%(n+1))` -/
def P3900393005679494332.Spec : Prop :=
  ∀ n, P3900393005679494332.a n = A108051 n

end A108051

/-! ## A108051.P7720089942508580207

`A084137(n)-A011782(n)`
-/

namespace A108051.P7720089942508580207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084137 n - A011782 n

end

end A108051.P7720089942508580207

namespace A108051

/-- `A084137(n)-A011782(n)` -/
def P7720089942508580207.Spec : Prop :=
  ∀ n, P7720089942508580207.a n = A108051 n

end A108051

/-! ## A108051.P17549381479661390074

`A001333(n)*A131577(n)`
-/

namespace A108051.P17549381479661390074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n * A131577 n

end

end A108051.P17549381479661390074

namespace A108051

/-- `A001333(n)*A131577(n)` -/
def P17549381479661390074.Spec : Prop :=
  ∀ n, P17549381479661390074.a n = A108051 n

end A108051

/-! ## A108051.P15896499692979075744

`lcm(A123335(n), A131577(n))`
-/

namespace A108051.P15896499692979075744
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A123335 n) (A131577 n)

end

end A108051.P15896499692979075744

namespace A108051

/-- `lcm(A123335(n), A131577(n))` -/
def P15896499692979075744.Spec : Prop :=
  ∀ n, (P15896499692979075744.a n : ℤ) = A108051 n

end A108051

/-! ## A108051.P11764285182270719112

`Δ[A000129(n)]*A131577(n)`
-/

namespace A108051.P11764285182270719112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A131577 n

end

end A108051.P11764285182270719112

namespace A108051

/-- `Δ[A000129(n)]*A131577(n)` -/
def P11764285182270719112.Spec : Prop :=
  ∀ n, P11764285182270719112.a n = A108051 n

end A108051

/-! ## A108051.P12521880236502074740

`A001333(n)*A158780(2*n)`
-/

namespace A108051.P12521880236502074740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n * A158780 (2 * n)

end

end A108051.P12521880236502074740

namespace A108051

/-- `A001333(n)*A158780(2*n)` -/
def P12521880236502074740.Spec : Prop :=
  ∀ n, P12521880236502074740.a n = A108051 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12521880236502074740.correct : P12521880236502074740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108051] [A108051.P12521880236502074740.a, A108051.P6197140555649183950.a] [A001333, A001333.P7655660048620087713.a, A158780, A158780.P14805444417345533651.a]

end A108051

/-! ## A108051.P16280629028453287072

`A002203(n)/2*A131577(n)`
-/

namespace A108051.P16280629028453287072
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002203 n : ℚ) / 2 * (A131577 n : ℚ)

end

end A108051.P16280629028453287072

namespace A108051

/-- `A002203(n)/2*A131577(n)` -/
def P16280629028453287072.Spec : Prop :=
  ∀ n, P16280629028453287072.a n = (A108051 n : ℚ)

end A108051

/-! ## A108051.P1170367643392941744

`(A001333(n)-A000007(n))*A011782(n)`
-/

namespace A108051.P1170367643392941744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001333 n - A000007 n) * A011782 n

end

end A108051.P1170367643392941744

namespace A108051

/-- `(A001333(n)-A000007(n))*A011782(n)` -/
def P1170367643392941744.Spec : Prop :=
  ∀ n, P1170367643392941744.a n = A108051 n

end A108051

/-! ## A108051.P13842299163275793248

`∑[A011782(n)]*A171842(n)-A011782(n)`
-/

namespace A108051.P13842299163275793248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A171842 n - A011782 n

end

end A108051.P13842299163275793248

namespace A108051

/-- `∑[A011782(n)]*A171842(n)-A011782(n)` -/
def P13842299163275793248.Spec : Prop :=
  ∀ n, P13842299163275793248.a n = A108051 n

end A108051

/-! ## A108051.P18287199467761092856

`(A000129(n+1)-A000129(n))*A131577(n)`
-/

namespace A108051.P18287199467761092856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000129 (n + 1) - A000129 n) * A131577 n

end

end A108051.P18287199467761092856

namespace A108051

/-- `(A000129(n+1)-A000129(n))*A131577(n)` -/
def P18287199467761092856.Spec : Prop :=
  ∀ n, P18287199467761092856.a n = A108051 n

end A108051

/-! ## A108051.P17578381832037806898

`∑{#}[n, (-1)^(n-#)*C(n, #)*A001108(#)]`
-/

namespace A108051.P17578381832037806898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A001108 k : ℚ)

end

end A108051.P17578381832037806898

namespace A108051

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A001108(#)]` -/
def P17578381832037806898.Spec : Prop :=
  ∀ n, P17578381832037806898.a n = (A108051 n : ℚ)

end A108051

/-!
# A108053: Maximum number of diagonals of a regular n-gon that meet at a non-center point.

The programs for A108053, there is no canonical definition to state claims against.
-/

/-! ## A108053.P2184688607278775729

`A023568(A082045(n))`
-/

namespace A108053.P2184688607278775729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023568 (A082045 n).toNat

end

end A108053.P2184688607278775729

/-!
# A108056: Numbers of the form (7^i)*(13^j).

The programs for A108056, there is no canonical definition to state claims against.
-/

/-! ## A108056.P594902617041529157

`∩[A074402(n+1), A339112(n+1)]`
-/

namespace A108056.P594902617041529157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108056.P594902617041529157

/-! ## A108056.P5188661586311033898

`∩[A080197(n+1), A339112(n+1)]`
-/

namespace A108056.P5188661586311033898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080197 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108056.P5188661586311033898

/-! ## A108056.P15885992697802666618

`∩[A080681(n+1), A339112(n+1)]`
-/

namespace A108056.P15885992697802666618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080681 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108056.P15885992697802666618

/-! ## A108056.P2854600465683647709

`∩[A080682(n+1), A339112(n+1)]`
-/

namespace A108056.P2854600465683647709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080682 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108056.P2854600465683647709

/-! ## A108056.P17022426165318046164

`∩[A004611(n+1), A080197(n+1)]`
-/

namespace A108056.P17022426165318046164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004611 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080197 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108056.P17022426165318046164

/-!
# A108058: Numbers k such that 179*k + 181 is prime.

The programs for A108058, there is no canonical definition to state claims against.
-/

/-! ## A108058.P3462474347921428436

`eq[1, A323014(A066164(n+3)-n+1)]`
-/

namespace A108058.P3462474347921428436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323014 (A066164 (n + 3) - (n : ℤ) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108058.P3462474347921428436

/-!
# A108060: Numbers k such that 191*k + 193 is prime.

The programs for A108060, there is no canonical definition to state claims against.
-/

/-! ## A108060.P9218787254134146940

`eq[2, A000005(A157956(n+1)+n-A017365(n))]`
-/

namespace A108060.P9218787254134146940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A157956 (n + 1) + (n : ℤ) - A017365 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108060.P9218787254134146940

/-!
# A108062: Numbers k such that 2^(2*k-1) + 2^k + 1 is prime.

The programs for A108062, there is no canonical definition to state claims against.
-/

/-! ## A108062.P3651042267399440990

`A006599(n+1)+1`
-/

namespace A108062.P3651042267399440990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006599 (n + 1) + 1

end

end A108062.P3651042267399440990

/-! ## A108062.P9244313560444618017

`(A007671(n+1)+1)/2`
-/

namespace A108062.P9244313560444618017
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007671 (n + 1) + 1 : ℚ) / 2

end

end A108062.P9244313560444618017

/-! ## A108062.P4597049583290491147

`ceil(A007671(n+1)/2)`
-/

namespace A108062.P4597049583290491147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007671 (n + 1) : ℚ) / 2⌉

end

end A108062.P4597049583290491147

/-! ## A108062.P14369814490593527497

`-xor(A006599(-xor(n, -1)), -1)`
-/

namespace A108062.P14369814490593527497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (A006599 (-Int.xor (n : ℤ) (-1)).toNat) (-1)

end

end A108062.P14369814490593527497

/-!
# A108063: Triangle, read by rows, where T(n,k) = A006498(n+1) - A106408(n,k). A006498 are the central numbers of A106408.

The programs for A108063, the canonical program `A108063.P12610813069636294894` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108063 has offset 1).

The definition of A108063 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108063.P16588098129950752510

`A006498(row(n)+2)-A106408(C(row(n)+1, 2)+col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A108063.P16588098129950752510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006498 (SequenceMachineLib.triRow n + 2) - A106408 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n + 1)

end

end A108063.P16588098129950752510

namespace A108063

/-- `A006498(row(n)+2)-A106408(C(row(n)+1, 2)+col(n)+1)` -/
def P16588098129950752510.Spec : Prop :=
  ∀ n, P16588098129950752510.a n = A108063 (n + 1)

end A108063

/-! ## A108063.P12610813069636294894

`A058071(n)-A006498(A003056(n))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A108063

/-- `A058071(n)-A006498(A003056(n))` -/
def P12610813069636294894.Spec : Prop :=
  ∀ n, P12610813069636294894.a n = A108063 (n + 1)

theorem P12610813069636294894.correct : P12610813069636294894.Spec := by
  intro n
  simp only [A108063, Nat.add_sub_cancel]

end A108063

/-! ## A108063.P1685068719678805510

`A058071(n)-A006498(∑[A073424(n)])`
-/

namespace A108063.P1685068719678805510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073424 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058071 n - A006498 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A108063.P1685068719678805510

namespace A108063

/-- `A058071(n)-A006498(∑[A073424(n)])` -/
def P1685068719678805510.Spec : Prop :=
  ∀ n, P1685068719678805510.a n = A108063 (n + 1)

end A108063

/-! ## A108063.P2809141286655410367

`A058071(n)-A074677(A002024(n+1))`
-/

namespace A108063.P2809141286655410367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058071 n - A074677 (A002024 (n + 1)).toNat

end

end A108063.P2809141286655410367

namespace A108063

/-- `A058071(n)-A074677(A002024(n+1))` -/
def P2809141286655410367.Spec : Prop :=
  ∀ n, P2809141286655410367.a n = A108063 (n + 1)

end A108063

/-! ## A108063.P14730834238853668824

`A058071(n)-A074677(A000194(2*(n+1)))`
-/

namespace A108063.P14730834238853668824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058071 n - A074677 (A000194 (2 * (n + 1))).toNat

end

end A108063.P14730834238853668824

namespace A108063

/-- `A058071(n)-A074677(A000194(2*(n+1)))` -/
def P14730834238853668824.Spec : Prop :=
  ∀ n, P14730834238853668824.a n = A108063 (n + 1)

end A108063

/-! ## A108063.P8871102562426101350

`A006498(comp[∑[n]]-n)-A106408(n+1)`
-/

namespace A108063.P8871102562426101350
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006498 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n - n) - A106408 (n + 1)

end

end A108063.P8871102562426101350

namespace A108063

/-- `A006498(comp[∑[n]]-n)-A106408(n+1)` -/
def P8871102562426101350.Spec : Prop :=
  ∀ n, P8871102562426101350.a n = A108063 (n + 1)

end A108063

/-!
# A108066: Number of distinct ways to dissect a square into n rectangles of equal area.

The programs for A108066, there is no canonical definition to state claims against.
-/

/-! ## A108066.P8244398493156622695

`A065033(A219861(n+1))`
-/

namespace A108066.P8244398493156622695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A219861 (n + 1)).toNat

end

end A108066.P8244398493156622695

/-! ## A108066.P16242385623687893445

`A004526(A219861(n+1)+1)`
-/

namespace A108066.P16242385623687893445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A219861 (n + 1) + 1).toNat

end

end A108066.P16242385623687893445

/-! ## A108066.P642366640108116336

`A123108(A219861(n+1)+1)`
-/

namespace A108066.P642366640108116336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A219861 (n + 1) + 1).toNat

end

end A108066.P642366640108116336

/-! ## A108066.P7624496109368914246

`A008619(A219861(n+1)-1)`
-/

namespace A108066.P7624496109368914246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A219861 (n + 1) - 1).toNat

end

end A108066.P7624496109368914246

/-!
# A108069: Number of ordered pairs (i,j) with i>=1, j>=1 and i!*j! = n.

The programs for A108069, there is no canonical definition to state claims against.
-/

/-! ## A108069.P17153728622673584186

`A276949(∑[n]*A108068(n))`
-/

namespace A108069.P17153728622673584186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276949 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A108068 n).toNat

end

end A108069.P17153728622673584186

/-! ## A108069.P7294959117252970987

`A268238(A108068(n)²*A000217(n))`
-/

namespace A108069.P7294959117252970987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268238 (A108068 n ^ 2 * A000217 n).toNat

end

end A108069.P7294959117252970987

/-! ## A108069.P7672447112671487343

`A130116(A281791(n))`
-/

namespace A108069.P7672447112671487343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130116 (A281791 n).toNat

end

end A108069.P7672447112671487343

/-! ## A108069.P69749778478166644

`A114643(A331200(n+2))`
-/

namespace A108069.P69749778478166644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114643 (A331200 (n + 2)).toNat

end

end A108069.P69749778478166644

/-! ## A108069.P1278028748451540309

`A186034(A272537(n+2))`
-/

namespace A108069.P1278028748451540309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186034 (A272537 (n + 2)).toNat

end

end A108069.P1278028748451540309

/-!
# A108070: Number of fusenes with n hexagons.

The programs for A108070, there is no canonical definition to state claims against.
-/

/-! ## A108070.P16422558110876221501

`A247983(A038147(n+1)+n)`
-/

namespace A108070.P16422558110876221501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247983 (A038147 (n + 1) + (n : ℤ)).toNat

end

end A108070.P16422558110876221501

/-! ## A108070.P12303205121625636720

`A110656(A006139(n)+∑[4*n])`
-/

namespace A108070.P12303205121625636720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A006139 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A108070.P12303205121625636720

/-! ## A108070.P15371141382789788945

`A038145(n+1)+A323930(n+1)%p?[2^n-1]`
-/

namespace A108070.P15371141382789788945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038145 (n + 1) + Int.tmod (A323930 (n + 1)) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A108070.P15371141382789788945

/-!
# A108071: Number of inner dual graphs of planar polyhexes with n hexagons.

The programs for A108071, there is no canonical definition to state claims against.
-/

/-! ## A108071.P2853956206435230628

`A164836(ceil(2^(n-1)))+1`
-/

namespace A108071.P2853956206435230628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164836 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat + 1

end

end A108071.P2853956206435230628

/-! ## A108071.P11093551006284072831

`A356955(A331934(n+2))`
-/

namespace A108071.P11093551006284072831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356955 (A331934 (n + 2)).toNat

end

end A108071.P11093551006284072831

/-! ## A108071.P9160157340585030704

`A172471(∏[∑[A058394(n)]])`
-/

namespace A108071.P9160157340585030704
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058394 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A108071.P9160157340585030704

/-! ## A108071.P17344768376564582631

`A057359(A210517(n+1))+1`
-/

namespace A108071.P17344768376564582631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057359 (A210517 (n + 1)).toNat + 1

end

end A108071.P17344768376564582631

/-!
# A108073: Triangle in A071943 with rows reversed.

The programs for A108073, the canonical program `A108073.P2682468307067198374` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108073 has offset 0).

The definition of A108073 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108073.P2682468307067198374

`A071943(∑[2*n]%comp[∑[n]])`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108073

/-- `A071943(∑[2*n]%comp[∑[n]])` -/
def P2682468307067198374.Spec : Prop :=
  ∀ n, P2682468307067198374.a n = A108073 n

theorem P2682468307067198374.correct : P2682468307067198374.Spec := by
  intro n
  simp only [A108073]

end A108073

/-! ## A108073.P5808355346102202934

`A110029(A155788(n))`
-/

namespace A108073.P5808355346102202934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110029 (A155788 n).toNat

end

end A108073.P5808355346102202934

namespace A108073

/-- `A110029(A155788(n))` -/
def P5808355346102202934.Spec : Prop :=
  ∀ n, P5808355346102202934.a n = A108073 n

end A108073

/-!
# A108074: Triangle in A071944 with rows reversed.

The programs for A108074, the canonical program `A108074.P774827910872453160` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108074 has offset 0).

The definition of A108074 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108074.P774827910872453160

`A071944(∑[2*n]%comp[∑[n]])`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108074

/-- `A071944(∑[2*n]%comp[∑[n]])` -/
def P774827910872453160.Spec : Prop :=
  ∀ n, P774827910872453160.a n = A108074 n

theorem P774827910872453160.correct : P774827910872453160.Spec := by
  intro n
  simp only [A108074]

end A108074

/-! ## A108074.P10597110799038570656

`A113219(A125278(n))`
-/

namespace A108074.P10597110799038570656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113219 (A125278 n).toNat

end

end A108074.P10597110799038570656

namespace A108074

/-- `A113219(A125278(n))` -/
def P10597110799038570656.Spec : Prop :=
  ∀ n, P10597110799038570656.a n = A108074 n

end A108074

/-! ## A108074.P13210399122857453232

`A085516(A171486(n))`
-/

namespace A108074.P13210399122857453232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085516 (A171486 n).toNat

end

end A108074.P13210399122857453232

namespace A108074

/-- `A085516(A171486(n))` -/
def P13210399122857453232.Spec : Prop :=
  ∀ n, P13210399122857453232.a n = A108074 n

end A108074

/-! ## A108074.P13173061629096570166

`A204330(A135080(n))`
-/

namespace A108074.P13173061629096570166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204330 (A135080 n).toNat

end

end A108074.P13173061629096570166

namespace A108074

/-- `A204330(A135080(n))` -/
def P13173061629096570166.Spec : Prop :=
  ∀ n, P13173061629096570166.a n = A108074 n

end A108074

/-!
# A108075: Triangle in A071945 with rows reversed.

The programs for A108075, there is no canonical definition to state claims against.
-/

/-! ## A108075.P16948117973241000347

`A071945(∑[2*n]%comp[∑[n]])`
-/

namespace A108075.P16948117973241000347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071945 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A108075.P16948117973241000347

/-! ## A108075.P7825088950643283084

`A092629(A193824(n))`
-/

namespace A108075.P7825088950643283084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092629 (A193824 n).toNat

end

end A108075.P7825088950643283084

/-! ## A108075.P7115918052934633889

`A379681(A111845(n))`
-/

namespace A108075.P7115918052934633889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379681 (A111845 n).toNat

end

end A108075.P7115918052934633889

/-! ## A108075.P4104583977793720756

`A105356(A185414(n+1))`
-/

namespace A108075.P4104583977793720756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105356 (A185414 (n + 1)).toNat

end

end A108075.P4104583977793720756

/-!
# A108076: Triangle in A071946 with rows reversed.

The programs for A108076, the canonical program `A108076.P16302876531450126638` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108076 has offset 0).

The definition of A108076 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108076.P16302876531450126638

`A071946(C(row(n)+1, 2)+row(n)-col(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108076

/-- `A071946(C(row(n)+1, 2)+row(n)-col(n))` -/
def P16302876531450126638.Spec : Prop :=
  ∀ n, P16302876531450126638.a n = A108076 n

theorem P16302876531450126638.correct : P16302876531450126638.Spec := by
  intro n
  simp only [A108076]

end A108076

/-! ## A108076.P10671714267483842046

`A071946(∑[2*n]%comp[∑[n]])`
-/

namespace A108076.P10671714267483842046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071946 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A108076.P10671714267483842046

namespace A108076

/-- `A071946(∑[2*n]%comp[∑[n]])` -/
def P10671714267483842046.Spec : Prop :=
  ∀ n, P10671714267483842046.a n = A108076 n

end A108076

/-! ## A108076.P3558493814341594577

`A102570(A104557(n))`
-/

namespace A108076.P3558493814341594577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102570 (A104557 n).toNat

end

end A108076.P3558493814341594577

namespace A108076

/-- `A102570(A104557(n))` -/
def P3558493814341594577.Spec : Prop :=
  ∀ n, P3558493814341594577.a n = A108076 n

end A108076

/-! ## A108076.P7206162754292900496

`A346129(A123158(n))`
-/

namespace A108076.P7206162754292900496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346129 (A123158 n).toNat

end

end A108076.P7206162754292900496

namespace A108076

/-- `A346129(A123158(n))` -/
def P7206162754292900496.Spec : Prop :=
  ∀ n, P7206162754292900496.a n = A108076 n

end A108076

/-!
# A108077: Largest prime p such that p-1 divides n.

The programs for A108077, the canonical program `A108077.P8095265619995363254` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108077 has offset 1).

The definition of A108077 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A027760, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A108077.P8095265619995363254

`A006530(A027760(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A108077

/-- `A006530(A027760(n+1))` -/
def P8095265619995363254.Spec : Prop :=
  ∀ n, P8095265619995363254.a n = A108077 (n + 1)

theorem P8095265619995363254.correct : P8095265619995363254.Spec := by
  intro n
  simp only [A108077, Nat.add_sub_cancel]

end A108077

/-! ## A108077.P9708111249472974916

`A166333((n+1)^(n%2))`
-/

namespace A108077.P9708111249472974916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166333 ((n + 1) ^ (n % 2))

end

end A108077.P9708111249472974916

namespace A108077

/-- `A166333((n+1)^(n%2))` -/
def P9708111249472974916.Spec : Prop :=
  ∀ n, P9708111249472974916.a n = A108077 (n + 1)

end A108077

/-! ## A108077.P8551034375577582231

`A007918(A166333(n+1))`
-/

namespace A108077.P8551034375577582231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A166333 (n + 1)).toNat

end

end A108077.P8551034375577582231

namespace A108077

/-- `A007918(A166333(n+1))` -/
def P8551034375577582231.Spec : Prop :=
  ∀ n, P8551034375577582231.a n = A108077 (n + 1)

end A108077

/-! ## A108077.P3431926198879225046

`A151800(A166333(n+1)-1)`
-/

namespace A108077.P3431926198879225046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A166333 (n + 1) - 1).toNat

end

end A108077.P3431926198879225046

namespace A108077

/-- `A151800(A166333(n+1)-1)` -/
def P3431926198879225046.Spec : Prop :=
  ∀ n, P3431926198879225046.a n = A108077 (n + 1)

end A108077

/-! ## A108077.P11436917349048780223

`p?[A166333(n)*A166333(A166333(n))]`
-/

namespace A108077.P11436917349048780223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166333 n * A166333 (A166333 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108077.P11436917349048780223

namespace A108077

/-- `p?[A166333(n)*A166333(A166333(n))]` -/
def P11436917349048780223.Spec : Prop :=
  ∀ n, P11436917349048780223.a n = A108077 (n + 1)

end A108077

/-! ## A108077.P11011304030030143633

`A166333(n+1)+A147612(A166333(A166333(n))²)`
-/

namespace A108077.P11011304030030143633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166333 (n + 1) + A147612 (A166333 (A166333 n).toNat ^ 2).toNat

end

end A108077.P11011304030030143633

namespace A108077

/-- `A166333(n+1)+A147612(A166333(A166333(n))²)` -/
def P11011304030030143633.Spec : Prop :=
  ∀ n, P11011304030030143633.a n = A108077 (n + 1)

end A108077

/-! ## A108077.P11302384522442287727

`A253236(2*A166333(n+1))`
-/

namespace A108077.P11302384522442287727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253236 (2 * A166333 (n + 1)).toNat

end

end A108077.P11302384522442287727

namespace A108077

/-- `A253236(2*A166333(n+1))` -/
def P11302384522442287727.Spec : Prop :=
  ∀ n, P11302384522442287727.a n = A108077 (n + 1)

end A108077

/-! ## A108077.P15718846667085657677

`A037800(2*n+1)+A166333(n+1)-A037800(n)`
-/

namespace A108077.P15718846667085657677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037800 (2 * n + 1) + (A166333 (n + 1) - A037800 n)

end

end A108077.P15718846667085657677

namespace A108077

/-- `A037800(2*n+1)+A166333(n+1)-A037800(n)` -/
def P15718846667085657677.Spec : Prop :=
  ∀ n, P15718846667085657677.a n = A108077 (n + 1)

end A108077

/-! ## A108077.P13314683205251783878

`A166333(n+1)+A165560(A166333(3*n))`
-/

namespace A108077.P13314683205251783878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166333 (n + 1) + A165560 (A166333 (3 * n)).toNat

end

end A108077.P13314683205251783878

namespace A108077

/-- `A166333(n+1)+A165560(A166333(3*n))` -/
def P13314683205251783878.Spec : Prop :=
  ∀ n, P13314683205251783878.a n = A108077 (n + 1)

end A108077

/-! ## A108077.P3082016737886158717

`A166120(n+1)*A166333(n+1)/A356655(n)`
-/

namespace A108077.P3082016737886158717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166120 (n + 1) * A166333 (n + 1) : ℚ) / (A356655 n : ℚ)

end

end A108077.P3082016737886158717

namespace A108077

/-- `A166120(n+1)*A166333(n+1)/A356655(n)` -/
def P3082016737886158717.Spec : Prop :=
  ∀ n, P3082016737886158717.a n = (A108077 (n + 1) : ℚ)

end A108077

/-!
# A108078: Determinant of a Hankel matrix with factorial elements.

The programs for A108078, the canonical program `A108078.P9221918094347988259` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108078 has offset 0).

The definition of A108078 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108078.P9221918094347988259

`A059332(n)*(n+1)!`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108078

/-- `A059332(n)*(n+1)!` -/
def P9221918094347988259.Spec : Prop :=
  ∀ n, P9221918094347988259.a n = A108078 n

theorem P9221918094347988259.correct : P9221918094347988259.Spec := by
  intro n
  simp only [A108078]

end A108078

/-! ## A108078.P17174070897810059885

`(n+1)*∏[n!²]`
-/

namespace A108078.P17174070897810059885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A108078.P17174070897810059885

namespace A108078

/-- `(n+1)*∏[n!²]` -/
def P17174070897810059885.Spec : Prop :=
  ∀ n, (P17174070897810059885.a n : ℤ) = A108078 n

end A108078

/-! ## A108078.P8845228390473954859

`(n+1)*∏[sqrt(n!)]^4`
-/

namespace A108078.P8845228390473954859
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.factorial n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * (∏ j ∈ Finset.range (n + 1), f1 j) ^ 4

end

end A108078.P8845228390473954859

namespace A108078

/-- `(n+1)*∏[sqrt(n!)]^4` -/
def P8845228390473954859.Spec : Prop :=
  ∀ n, P8845228390473954859.a n = (A108078 n : ℝ)

end A108078

/-! ## A108078.P2738700405547549535

`(n+1)*exp(∑[log(n!²)])`
-/

namespace A108078.P2738700405547549535
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (Nat.factorial n ^ 2 : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * Real.exp (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108078.P2738700405547549535

namespace A108078

/-- `(n+1)*exp(∑[log(n!²)])` -/
def P2738700405547549535.Spec : Prop :=
  ∀ n, P2738700405547549535.a n = (A108078 n : ℝ)

end A108078

/-! ## A108078.P6618928649477511842

`∏[(n+1)!*abs(1-n)!]`
-/

namespace A108078.P6618928649477511842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1) * Nat.factorial |1 - (n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A108078.P6618928649477511842

namespace A108078

/-- `∏[(n+1)!*abs(1-n)!]` -/
def P6618928649477511842.Spec : Prop :=
  ∀ n, (P6618928649477511842.a n : ℤ) = A108078 n

end A108078

/-!
# A108079: a(n) = Sum_{i=0..n} C(2n+i,n+i).

The programs for A108079, the canonical program `A108079.P3704575892807214509` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108079 has offset 0).

The definition of A108079 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(2*n+#, n)]` (program `A108079.P3704575892807214509`, by `A108079.P3704575892807214509.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108079.P3704575892807214509

`∑{#}[n, C(2*n+#, n)]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108079

/-- `∑{#}[n, C(2*n+#, n)]` -/
def P3704575892807214509.Spec : Prop :=
  ∀ n, (P3704575892807214509.a n : ℤ) = A108079 n

theorem P3704575892807214509.correct : P3704575892807214509.Spec := by
  intro n
  simp only [A108079]

end A108079

/-! ## A108079.P7549351452521250096

`∑{#}[n, C(2*n+#, n+#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A108079.P7549351452521250096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * n + k) (n + k)

end

end A108079.P7549351452521250096

namespace A108079

/-- `∑{#}[n, C(2*n+#, n+#)]` -/
def P7549351452521250096.Spec : Prop :=
  ∀ n, (P7549351452521250096.a n : ℤ) = A108079 n

end A108079

/-! ## A108079.P2571972727151902477

`A117671(n)-A001791(n)`
-/

namespace A108079.P2571972727151902477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117671 n - A001791 n

end

end A108079.P2571972727151902477

namespace A108079

/-- `A117671(n)-A001791(n)` -/
def P2571972727151902477.Spec : Prop :=
  ∀ n, P2571972727151902477.a n = A108079 n

end A108079

/-! ## A108079.P9829029623520517654

`A099576(2*n)-A001791(n)`
-/

namespace A108079.P9829029623520517654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099576 (2 * n) - A001791 n

end

end A108079.P9829029623520517654

namespace A108079

/-- `A099576(2*n)-A001791(n)` -/
def P9829029623520517654.Spec : Prop :=
  ∀ n, P9829029623520517654.a n = A108079 n

end A108079

/-! ## A108079.P15988840891268352500

`A117671(n)-n*A000108(n)`
-/

namespace A108079.P15988840891268352500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117671 n - (n : ℤ) * A000108 n

end

end A108079.P15988840891268352500

namespace A108079

/-- `A117671(n)-n*A000108(n)` -/
def P15988840891268352500.Spec : Prop :=
  ∀ n, P15988840891268352500.a n = A108079 n

end A108079

/-! ## A108079.P1515902960890990044

`C(3*n+1, n+1)-C(2*n, n+1)`
-/

namespace A108079.P1515902960890990044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (3 * n + 1) (n + 1) : ℤ) - (Nat.choose (2 * n) (n + 1) : ℤ)

end

end A108079.P1515902960890990044

namespace A108079

/-- `C(3*n+1, n+1)-C(2*n, n+1)` -/
def P1515902960890990044.Spec : Prop :=
  ∀ n, P1515902960890990044.a n = A108079 n

end A108079

/-! ## A108079.P132124255955042579

`A046899(A001844(n))-A001791(n)`
-/

namespace A108079.P132124255955042579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046899 (A001844 n).toNat - A001791 n

end

end A108079.P132124255955042579

namespace A108079

/-- `A046899(A001844(n))-A001791(n)` -/
def P132124255955042579.Spec : Prop :=
  ∀ n, P132124255955042579.a n = A108079 n

end A108079

/-! ## A108079.P6266991827865510895

`A085475(A056220(n+1))`
-/

namespace A108079.P6266991827865510895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085475 (A056220 (n + 1)).toNat

end

end A108079.P6266991827865510895

namespace A108079

/-- `A085475(A056220(n+1))` -/
def P6266991827865510895.Spec : Prop :=
  ∀ n, P6266991827865510895.a n = A108079 n

end A108079

/-!
# A108080: a(n) = Sum_{i=0..n} binomial(2*n+i,n-i).

The programs for A108080, the canonical program `A108080.P12415611282408289334` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108080 has offset 0).

The definition of A108080 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(2*n+#, n-#)]` (program `A108080.P12415611282408289334`, by `A108080.P12415611282408289334.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108080.P12415611282408289334

`∑{#}[n, C(2*n+#, n-#)]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108080

/-- `∑{#}[n, C(2*n+#, n-#)]` -/
def P12415611282408289334.Spec : Prop :=
  ∀ n, (P12415611282408289334.a n : ℤ) = A108080 n

theorem P12415611282408289334.correct : P12415611282408289334.Spec := by
  intro n
  simp only [A108080]

end A108080

/-! ## A108080.P17206432539219488920

`A026847(2*n)`
-/

namespace A108080.P17206432539219488920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026847 (2 * n)

end

end A108080.P17206432539219488920

namespace A108080

/-- `A026847(2*n)` -/
def P17206432539219488920.Spec : Prop :=
  ∀ n, P17206432539219488920.a n = A108080 n

end A108080

/-! ## A108080.P4881722485322927603

`A010752(3*n)`
-/

namespace A108080.P4881722485322927603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010752 (3 * n)

end

end A108080.P4881722485322927603

namespace A108080

/-- `A010752(3*n)` -/
def P4881722485322927603.Spec : Prop :=
  ∀ n, P4881722485322927603.a n = A108080 n

end A108080

/-! ## A108080.P2903653301592482270

`∑{#}[n, C(n, #)*A116387(#)]`
-/

namespace A108080.P2903653301592482270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A116387 k

end

end A108080.P2903653301592482270

namespace A108080

/-- `∑{#}[n, C(n, #)*A116387(#)]` -/
def P2903653301592482270.Spec : Prop :=
  ∀ n, P2903653301592482270.a n = A108080 n

end A108080

/-! ## A108080.P6003054440888230054

`A054441(n)+A026726(n)`
-/

namespace A108080.P6003054440888230054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054441 n + A026726 n

end

end A108080.P6003054440888230054

namespace A108080

/-- `A054441(n)+A026726(n)` -/
def P6003054440888230054.Spec : Prop :=
  ∀ n, P6003054440888230054.a n = A108080 n

end A108080

/-! ## A108080.P13413829006600517900

`A390266(n)-A054441(n)`
-/

namespace A108080.P13413829006600517900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390266 n - A054441 n

end

end A108080.P13413829006600517900

namespace A108080

/-- `A390266(n)-A054441(n)` -/
def P13413829006600517900.Spec : Prop :=
  ∀ n, P13413829006600517900.a n = A108080 n

end A108080

/-! ## A108080.P8390521742846474733

`record[A026847(n)^A033999(n)]`
-/

namespace A108080.P8390521742846474733
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026847 n : ℚ) ^ (A033999 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108080.P8390521742846474733

namespace A108080

/-- `record[A026847(n)^A033999(n)]` -/
def P8390521742846474733.Spec : Prop :=
  ∀ n, P8390521742846474733.a n = (A108080 n : ℚ)

end A108080

/-! ## A108080.P6019588501101700512

`A026674(n+1)-A001791(n)`
-/

namespace A108080.P6019588501101700512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026674 (n + 1) - A001791 n

end

end A108080.P6019588501101700512

namespace A108080

/-- `A026674(n+1)-A001791(n)` -/
def P6019588501101700512.Spec : Prop :=
  ∀ n, P6019588501101700512.a n = A108080 n

end A108080

/-! ## A108080.P1216694288336923875

`A165201(n+1)-A001791(n)`
-/

namespace A108080.P1216694288336923875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165201 (n + 1) - A001791 n

end

end A108080.P1216694288336923875

namespace A108080

/-- `A165201(n+1)-A001791(n)` -/
def P1216694288336923875.Spec : Prop :=
  ∀ n, P1216694288336923875.a n = A108080 n

end A108080

/-! ## A108080.P6374282953499573718

`A026676(2*n+1)-A001791(n)`
-/

namespace A108080.P6374282953499573718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026676 (2 * n + 1) - A001791 n

end

end A108080.P6374282953499573718

namespace A108080

/-- `A026676(2*n+1)-A001791(n)` -/
def P6374282953499573718.Spec : Prop :=
  ∀ n, P6374282953499573718.a n = A108080 n

end A108080

/-! ## A108080.P1506267078162022569

`A026674(n+1)-n*A000108(n)`
-/

namespace A108080.P1506267078162022569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026674 (n + 1) - (n : ℤ) * A000108 n

end

end A108080.P1506267078162022569

namespace A108080

/-- `A026674(n+1)-n*A000108(n)` -/
def P1506267078162022569.Spec : Prop :=
  ∀ n, P1506267078162022569.a n = A108080 n

end A108080

/-! ## A108080.P13820916180985608279

`(A026731(2*n)+A026678(2*n))/2`
-/

namespace A108080.P13820916180985608279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026731 (2 * n) + A026678 (2 * n) : ℚ) / 2

end

end A108080.P13820916180985608279

namespace A108080

/-- `(A026731(2*n)+A026678(2*n))/2` -/
def P13820916180985608279.Spec : Prop :=
  ∀ n, P13820916180985608279.a n = (A108080 n : ℚ)

end A108080

/-! ## A108080.P292680468230360646

`(A026743(2*n)+A026731(2*n))/2`
-/

namespace A108080.P292680468230360646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026743 (2 * n) + A026731 (2 * n) : ℚ) / 2

end

end A108080.P292680468230360646

namespace A108080

/-- `(A026743(2*n)+A026731(2*n))/2` -/
def P292680468230360646.Spec : Prop :=
  ∀ n, P292680468230360646.a n = (A108080 n : ℚ)

end A108080

/-! ## A108080.P139621792789653740

`(A026742(2*n+1)+A026733(2*n))/2`
-/

namespace A108080.P139621792789653740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026742 (2 * n + 1) + A026733 (2 * n) : ℚ) / 2

end

end A108080.P139621792789653740

namespace A108080

/-- `(A026742(2*n+1)+A026733(2*n))/2` -/
def P139621792789653740.Spec : Prop :=
  ∀ n, P139621792789653740.a n = (A108080 n : ℚ)

end A108080

/-! ## A108080.P7699662515639086057

`A026732(2*n+1)+A026732(2*n)-A026677(2*n+1)`
-/

namespace A108080.P7699662515639086057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026732 (2 * n + 1) + (A026732 (2 * n) - A026677 (2 * n + 1))

end

end A108080.P7699662515639086057

namespace A108080

/-- `A026732(2*n+1)+A026732(2*n)-A026677(2*n+1)` -/
def P7699662515639086057.Spec : Prop :=
  ∀ n, P7699662515639086057.a n = A108080 n

end A108080

/-! ## A108080.P11039341322683889472

`A026743(2*n+1)+A026732(2*n)-A026732(2*n+1)`
-/

namespace A108080.P11039341322683889472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026743 (2 * n + 1) + (A026732 (2 * n) - A026732 (2 * n + 1))

end

end A108080.P11039341322683889472

namespace A108080

/-- `A026743(2*n+1)+A026732(2*n)-A026732(2*n+1)` -/
def P11039341322683889472.Spec : Prop :=
  ∀ n, P11039341322683889472.a n = A108080 n

end A108080

/-!
# A108081: a(n) = Sum_{i=0..n} binomial(2*n-i, n+i).

The programs for A108081, the canonical program `A108081.P3679127045119666609` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108081 has offset 0).

The definition of A108081 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(2*n-#, n+#)]` (program `A108081.P3679127045119666609`, by `A108081.P3679127045119666609.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108081.P3679127045119666609

`∑{#}[n, C(2*n-#, n+#)]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108081

/-- `∑{#}[n, C(2*n-#, n+#)]` -/
def P3679127045119666609.Spec : Prop :=
  ∀ n, (P3679127045119666609.a n : ℤ) = A108081 n

theorem P3679127045119666609.correct : P3679127045119666609.Spec := by
  intro n
  simp only [A108081]

end A108081

/-! ## A108081.P10192310842843197706

`A010757(3*n)`
-/

namespace A108081.P10192310842843197706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010757 (3 * n)

end

end A108081.P10192310842843197706

namespace A108081

/-- `A010757(3*n)` -/
def P10192310842843197706.Spec : Prop :=
  ∀ n, P10192310842843197706.a n = A108081 n

end A108081

/-! ## A108081.P10512458907243981229

`A257838(n)+A081696(n)`
-/

namespace A108081.P10512458907243981229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257838 n + A081696 n

end

end A108081.P10512458907243981229

namespace A108081

/-- `A257838(n)+A081696(n)` -/
def P10512458907243981229.Spec : Prop :=
  ∀ n, P10512458907243981229.a n = A108081 n

end A108081

/-! ## A108081.P6630090265248375343

`A371870(n)+A176085(n)`
-/

namespace A108081.P6630090265248375343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371870 n + A176085 n

end

end A108081.P6630090265248375343

namespace A108081

/-- `A371870(n)+A176085(n)` -/
def P6630090265248375343.Spec : Prop :=
  ∀ n, P6630090265248375343.a n = A108081 n

end A108081

/-! ## A108081.P10199581490510874834

`A028329(n)-A268407(n)`
-/

namespace A108081.P10199581490510874834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028329 n - A268407 n

end

end A108081.P10199581490510874834

namespace A108081

/-- `A028329(n)-A268407(n)` -/
def P10199581490510874834.Spec : Prop :=
  ∀ n, P10199581490510874834.a n = A108081 n

end A108081

/-! ## A108081.P1249269570781850362

`A277287(n)-A176085(n)`
-/

namespace A108081.P1249269570781850362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277287 n - A176085 n

end

end A108081.P1249269570781850362

namespace A108081

/-- `A277287(n)-A176085(n)` -/
def P1249269570781850362.Spec : Prop :=
  ∀ n, P1249269570781850362.a n = A108081 n

end A108081

/-! ## A108081.P11245459625169713428

`A176085(n+1)-A257838(n)`
-/

namespace A108081.P11245459625169713428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176085 (n + 1) - A257838 n

end

end A108081.P11245459625169713428

namespace A108081

/-- `A176085(n+1)-A257838(n)` -/
def P11245459625169713428.Spec : Prop :=
  ∀ n, P11245459625169713428.a n = A108081 n

end A108081

/-! ## A108081.P10054116864490734997

`2*A000984(n)-A268407(n)`
-/

namespace A108081.P10054116864490734997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000984 n - A268407 n

end

end A108081.P10054116864490734997

namespace A108081

/-- `2*A000984(n)-A268407(n)` -/
def P10054116864490734997.Spec : Prop :=
  ∀ n, P10054116864490734997.a n = A108081 n

end A108081

/-! ## A108081.P7831467908129053517

`A010756(A008486(n))+record[A126869(n)]`
-/

namespace A108081.P7831467908129053517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010756 (A008486 n).toNat + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108081.P7831467908129053517

namespace A108081

/-- `A010756(A008486(n))+record[A126869(n)]` -/
def P7831467908129053517.Spec : Prop :=
  ∀ n, P7831467908129053517.a n = A108081 n

end A108081

/-! ## A108081.P344260604236616114

`A126869(2*n)+A010756(A008486(n))`
-/

namespace A108081.P344260604236616114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 (2 * n) + A010756 (A008486 n).toNat

end

end A108081.P344260604236616114

namespace A108081

/-- `A126869(2*n)+A010756(A008486(n))` -/
def P344260604236616114.Spec : Prop :=
  ∀ n, P344260604236616114.a n = A108081 n

end A108081

/-! ## A108081.P16439004350572547239

`A000984(n)-(A176085(n)-A257838(n))`
-/

namespace A108081.P16439004350572547239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n - (A176085 n - A257838 n)

end

end A108081.P16439004350572547239

namespace A108081

/-- `A000984(n)-(A176085(n)-A257838(n))` -/
def P16439004350572547239.Spec : Prop :=
  ∀ n, P16439004350572547239.a n = A108081 n

end A108081

/-! ## A108081.P231910471409058271

`A109262(n)+Δ[A176085(n)]-A176085(n)`
-/

namespace A108081.P231910471409058271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176085 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109262 n + (f1 (n + 1) - f1 n - A176085 n)

end

end A108081.P231910471409058271

namespace A108081

/-- `A109262(n)+Δ[A176085(n)]-A176085(n)` -/
def P231910471409058271.Spec : Prop :=
  ∀ n, P231910471409058271.a n = A108081 n

end A108081

/-! ## A108081.P12364739596179310731

`A026671(n)+A257838(n)-A014445(n)`
-/

namespace A108081.P12364739596179310731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026671 n + (A257838 n - A014445 n)

end

end A108081.P12364739596179310731

namespace A108081

/-- `A026671(n)+A257838(n)-A014445(n)` -/
def P12364739596179310731.Spec : Prop :=
  ∀ n, P12364739596179310731.a n = A108081 n

end A108081

/-! ## A108081.P8525630226468994990

`A176280(n)+A257838(n)-A001076(n)`
-/

namespace A108081.P8525630226468994990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176280 n + (A257838 n - A001076 n)

end

end A108081.P8525630226468994990

namespace A108081

/-- `A176280(n)+A257838(n)-A001076(n)` -/
def P8525630226468994990.Spec : Prop :=
  ∀ n, P8525630226468994990.a n = A108081 n

end A108081

/-!
# A108082: a(n) = Sum_{i=0..n} binomial(2n+i,2i).

The programs for A108082, the canonical program `A108082.P9629988117145687163` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108082 has offset 0).

The definition of A108082 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108082.P9629988117145687163

`A010759(4*n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108082

/-- `A010759(4*n)` -/
def P9629988117145687163.Spec : Prop :=
  ∀ n, P9629988117145687163.a n = A108082 n

theorem P9629988117145687163.correct : P9629988117145687163.Spec := by
  intro n
  simp only [A108082]

end A108082

/-! ## A108082.P11455561112678597725

`∑{#}[n, C(2*n+#, 2*#)]`
-/

namespace A108082.P11455561112678597725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * n + k) (2 * k)

end

end A108082.P11455561112678597725

namespace A108082

/-- `∑{#}[n, C(2*n+#, 2*#)]` -/
def P11455561112678597725.Spec : Prop :=
  ∀ n, (P11455561112678597725.a n : ℤ) = A108082 n

end A108082

/-! ## A108082.P2590962405017982605

`A027935(A062728(n))`
-/

namespace A108082.P2590962405017982605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027935 (A062728 n).toNat

end

end A108082.P2590962405017982605

namespace A108082

/-- `A027935(A062728(n))` -/
def P2590962405017982605.Spec : Prop :=
  ∀ n, P2590962405017982605.a n = A108082 n

end A108082

/-! ## A108082.P11130874662418719873

`A105809(A062725(n))`
-/

namespace A108082.P11130874662418719873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105809 (A062725 n).toNat

end

end A108082.P11130874662418719873

namespace A108082

/-- `A105809(A062725(n))` -/
def P11130874662418719873.Spec : Prop :=
  ∀ n, P11130874662418719873.a n = A108082 n

end A108082

/-! ## A108082.P7665052778428351499

`A228074(A064225(n))`
-/

namespace A108082.P7665052778428351499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228074 (A064225 n).toNat

end

end A108082.P7665052778428351499

namespace A108082

/-- `A228074(A064225(n))` -/
def P7665052778428351499.Spec : Prop :=
  ∀ n, P7665052778428351499.a n = A108082 n

end A108082

/-!
# A108083: Triangle, read by rows, where T(0,0) = 1, T(n,k) = (-1)^n*(2n+1)*T(n-1,k) - T(n-1,k-1).

The programs for A108083, the canonical program `A108083.P402916931645829095` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108083 has offset 0).

The definition of A108083 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(-1)^row(n)*(2*row(n)+1)*T(n-1,k)-T(n-1,k-1)` (program `A108083.P402916931645829095`, by `A108083.P402916931645829095.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108083.P402916931645829095

`(-1)^row(n)*(2*row(n)+1)*T(n-1,k)-T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108083

/-- `(-1)^row(n)*(2*row(n)+1)*T(n-1,k)-T(n-1,k-1)` -/
def P402916931645829095.Spec : Prop :=
  ∀ n, P402916931645829095.a n = A108083 n

theorem P402916931645829095.correct : P402916931645829095.Spec := by
  intro n
  simp only [A108083]

end A108083

/-!
# A108084: Triangle, read by rows, where T(0,0) = 1, T(n,k) = 2^n*T(n-1,k) + T(n-1,k-1).

The programs for A108084, the canonical program `A108084.P10663486117864416255` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108084 has offset 0).

The definition of A108084 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^row(n)*T(n-1,k)+T(n-1,k-1)` (program `A108084.P10663486117864416255`, by `A108084.P10663486117864416255.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108084.P10663486117864416255

`2^row(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108084

/-- `2^row(n)*T(n-1,k)+T(n-1,k-1)` -/
def P10663486117864416255.Spec : Prop :=
  ∀ n, (P10663486117864416255.a n : ℤ) = A108084 n

theorem P10663486117864416255.correct : P10663486117864416255.Spec := by
  intro n
  simp only [A108084]

end A108084

/-! ## A108084.P9899136137077343846

`2^C(row(n)+1-col(n), 2)*A022166(C(row(n)+1, 2)+col(n))`
-/

namespace A108084.P9899136137077343846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ Nat.choose ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat 2 : ℤ) * A022166 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)

end

end A108084.P9899136137077343846

namespace A108084

/-- `2^C(row(n)+1-col(n), 2)*A022166(C(row(n)+1, 2)+col(n))` -/
def P9899136137077343846.Spec : Prop :=
  ∀ n, P9899136137077343846.a n = A108084 n

end A108084

/-! ## A108084.P238809893475433101

`abs(A108085(n))`
-/

namespace A108084.P238809893475433101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108085 n|

end

end A108084.P238809893475433101

namespace A108084

/-- `abs(A108085(n))` -/
def P238809893475433101.Spec : Prop :=
  ∀ n, P238809893475433101.a n = A108084 n

end A108084

/-! ## A108084.P2271582304958675016

`(T(n-1,k)+T(n-1,k-1))*A130321(n)` with `a(0)=1`
-/

namespace A108084.P2271582304958675016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n) * A130321 n

end

end A108084.P2271582304958675016

namespace A108084

/-- `(T(n-1,k)+T(n-1,k-1))*A130321(n)` -/
def P2271582304958675016.Spec : Prop :=
  ∀ n, P2271582304958675016.a n = A108084 n

end A108084

/-! ## A108084.P2838062430502129273

`A000079(row(n))*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A108084.P2838062430502129273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000079 (SequenceMachineLib.triRow n) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A108084.P2838062430502129273

namespace A108084

/-- `A000079(row(n))*T(n-1,k)+T(n-1,k-1)` -/
def P2838062430502129273.Spec : Prop :=
  ∀ n, P2838062430502129273.a n = A108084 n

end A108084

/-! ## A108084.P16082747132876179140

`(T(n-1,k)+T(n-1,k-1))*sqrt(A262616(n))` with `a(0)=1, a(1)=2`
-/

namespace A108084.P16082747132876179140
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 2] fun n a =>
  (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n) * Real.sqrt (A262616 n : ℝ)

end

end A108084.P16082747132876179140

namespace A108084

/-- `(T(n-1,k)+T(n-1,k-1))*sqrt(A262616(n))` -/
def P16082747132876179140.Spec : Prop :=
  ∀ n, P16082747132876179140.a n = (A108084 n : ℝ)

end A108084

/-! ## A108084.P17262436125948002947

`gcd(A000038(n), A108085(n))`
-/

namespace A108084.P17262436125948002947
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A108085 n)

end

end A108084.P17262436125948002947

namespace A108084

/-- `gcd(A000038(n), A108085(n))` -/
def P17262436125948002947.Spec : Prop :=
  ∀ n, (P17262436125948002947.a n : ℤ) = A108084 n

end A108084

/-! ## A108084.P3917923396284400450

`lcm(A020985(n), A108085(n))`
-/

namespace A108084.P3917923396284400450
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A108085 n)

end

end A108084.P3917923396284400450

namespace A108084

/-- `lcm(A020985(n), A108085(n))` -/
def P3917923396284400450.Spec : Prop :=
  ∀ n, (P3917923396284400450.a n : ℤ) = A108084 n

end A108084

/-! ## A108084.P8998143154129049507

`abs(A130321(n)*A135950(n))`
-/

namespace A108084.P8998143154129049507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130321 n * A135950 n|

end

end A108084.P8998143154129049507

namespace A108084

/-- `abs(A130321(n)*A135950(n))` -/
def P8998143154129049507.Spec : Prop :=
  ∀ n, P8998143154129049507.a n = A108084 n

end A108084

/-! ## A108084.P12611852116423697231

`abs(A130321(n)*A157963(n))`
-/

namespace A108084.P12611852116423697231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130321 n * A157963 n|

end

end A108084.P12611852116423697231

namespace A108084

/-- `abs(A130321(n)*A157963(n))` -/
def P12611852116423697231.Spec : Prop :=
  ∀ n, P12611852116423697231.a n = A108084 n

end A108084

/-! ## A108084.P10629519839912542763

`gcd(A135950(n), A157963(n))*A130321(n)`
-/

namespace A108084.P10629519839912542763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A135950 n) (A157963 n) : ℤ) * A130321 n

end

end A108084.P10629519839912542763

namespace A108084

/-- `gcd(A135950(n), A157963(n))*A130321(n)` -/
def P10629519839912542763.Spec : Prop :=
  ∀ n, P10629519839912542763.a n = A108084 n

end A108084

/-! ## A108084.P3837626051282740051

`sqrt(A157963(n)²*A262616(n))`
-/

namespace A108084.P3837626051282740051
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A157963 n ^ 2 * A262616 n : ℝ)

end

end A108084.P3837626051282740051

namespace A108084

/-- `sqrt(A157963(n)²*A262616(n))` -/
def P3837626051282740051.Spec : Prop :=
  ∀ n, P3837626051282740051.a n = (A108084 n : ℝ)

end A108084

/-! ## A108084.P9025888374425849278

`abs(A157963(n))*A001316(A173787(n))`
-/

namespace A108084.P9025888374425849278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A157963 n| * A001316 (A173787 n).toNat

end

end A108084.P9025888374425849278

namespace A108084

/-- `abs(A157963(n))*A001316(A173787(n))` -/
def P9025888374425849278.Spec : Prop :=
  ∀ n, P9025888374425849278.a n = A108084 n

end A108084

/-!
# A108085: Triangle, read by rows, where T(0,0) = 1, T(n,k) = 2^n*T(n-1,k) - T(n-1,k-1).

The programs for A108085, the canonical program `A108085.P2507995457997016193` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108085 has offset 0).

The definition of A108085 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^row(n)*T(n-1,k)-T(n-1,k-1)` (program `A108085.P2507995457997016193`, by `A108085.P2507995457997016193.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108085.P2507995457997016193

`2^row(n)*T(n-1,k)-T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108085

/-- `2^row(n)*T(n-1,k)-T(n-1,k-1)` -/
def P2507995457997016193.Spec : Prop :=
  ∀ n, P2507995457997016193.a n = A108085 n

theorem P2507995457997016193.correct : P2507995457997016193.Spec := by
  intro n
  simp only [A108085]

end A108085

/-! ## A108085.P7911321420969780541

`(T(n-1,k)-T(n-1,k-1))*A130321(n)` with `a(0)=1, a(1)=2`
-/

namespace A108085.P7911321420969780541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n) * A130321 n

end

end A108085.P7911321420969780541

namespace A108085

/-- `(T(n-1,k)-T(n-1,k-1))*A130321(n)` -/
def P7911321420969780541.Spec : Prop :=
  ∀ n, P7911321420969780541.a n = A108085 n

end A108085

/-! ## A108085.P14630417568497995609

`A130321(n)*A157963(n)`
-/

namespace A108085.P14630417568497995609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 n * A157963 n

end

end A108085.P14630417568497995609

namespace A108085

/-- `A130321(n)*A157963(n)` -/
def P14630417568497995609.Spec : Prop :=
  ∀ n, P14630417568497995609.a n = A108085 n

end A108085

/-! ## A108085.P13815962823668866666

`sqrt(A262616(n))*A157963(n)`
-/

namespace A108085.P13815962823668866666
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A262616 n : ℝ) * (A157963 n : ℝ)

end

end A108085.P13815962823668866666

namespace A108085

/-- `sqrt(A262616(n))*A157963(n)` -/
def P13815962823668866666.Spec : Prop :=
  ∀ n, P13815962823668866666.a n = (A108085 n : ℝ)

end A108085

/-! ## A108085.P10179664951853442057

`A000079(A025581(n))*A157963(n)`
-/

namespace A108085.P10179664951853442057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A025581 n).toNat * A157963 n

end

end A108085.P10179664951853442057

namespace A108085

/-- `A000079(A025581(n))*A157963(n)` -/
def P10179664951853442057.Spec : Prop :=
  ∀ n, P10179664951853442057.a n = A108085 n

end A108085

/-! ## A108085.P5503211169138213314

`A033999(A061885(n))*A108084(n)`
-/

namespace A108085.P5503211169138213314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A061885 n).toNat * A108084 n

end

end A108085.P5503211169138213314

namespace A108085

/-- `A033999(A061885(n))*A108084(n)` -/
def P5503211169138213314.Spec : Prop :=
  ∀ n, P5503211169138213314.a n = A108085 n

end A108085

/-! ## A108085.P184769198859341058

`A001316(A173787(n))*A157963(n)`
-/

namespace A108085.P184769198859341058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A173787 n).toNat * A157963 n

end

end A108085.P184769198859341058

namespace A108085

/-- `A001316(A173787(n))*A157963(n)` -/
def P184769198859341058.Spec : Prop :=
  ∀ n, P184769198859341058.a n = A108085 n

end A108085

/-!
# A108086: Triangle, read by rows, where T(0,0) = 1, T(n,k) = (-1)^(n+k)*T(n-1,k) + T(n-1,k-1); a signed version of Pascal's triangle.

The programs for A108086, the canonical program `A108086.P12891985006379442408` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108086 has offset 0).

The definition of A108086 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(-1)^(row(n)+col(n))*T(n-1,k)+T(n-1,k-1)` (program `A108086.P12891985006379442408`, by `A108086.P12891985006379442408.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108086.P12891985006379442408

`(-1)^(row(n)+col(n))*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108086

/-- `(-1)^(row(n)+col(n))*T(n-1,k)+T(n-1,k-1)` -/
def P12891985006379442408.Spec : Prop :=
  ∀ n, P12891985006379442408.a n = A108086 n

theorem P12891985006379442408.correct : P12891985006379442408.Spec := by
  intro n
  simp only [A108086]

end A108086

/-! ## A108086.P10114353277879013678

`(-1)^(row(n)+1+col(n)+1)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A108086.P10114353277879013678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (-1) ^ (SequenceMachineLib.triRow n + 1 + (SequenceMachineLib.triCol n + 1)) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A108086.P10114353277879013678

namespace A108086

/-- `(-1)^(row(n)+1+col(n)+1)*T(n-1,k)+T(n-1,k-1)` -/
def P10114353277879013678.Spec : Prop :=
  ∀ n, P10114353277879013678.a n = A108086 n

/-- Found by the tactic `unfold_ring`. -/
theorem P10114353277879013678.correct : P10114353277879013678.Spec := by
  intro n
  simp only [A108086, Nat.add_sub_cancel, A108086.P10114353277879013678.a, A108086.P12891985006379442408.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A108086

/-! ## A108086.P10177052179745702965

`(-1)^floor((row(n)-col(n)+1)/2)*A007318(C(row(n)+1, 2)+col(n))`
-/

namespace A108086.P10177052179745702965
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (⌊((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℚ) / 2⌋ : ℤ) * (A007318 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) : ℚ)

end

end A108086.P10177052179745702965

namespace A108086

/-- `(-1)^floor((row(n)-col(n)+1)/2)*A007318(C(row(n)+1, 2)+col(n))` -/
def P10177052179745702965.Spec : Prop :=
  ∀ n, P10177052179745702965.a n = (A108086 n : ℚ)

end A108086

/-! ## A108086.P1626450574883208258

`A097807(n)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A108086.P1626450574883208258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097807 n * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A108086.P1626450574883208258

namespace A108086

/-- `A097807(n)*T(n-1,k)+T(n-1,k-1)` -/
def P1626450574883208258.Spec : Prop :=
  ∀ n, P1626450574883208258.a n = A108086 n

end A108086

/-! ## A108086.P13392091715245900337

`A097807(n)*A117440(n)`
-/

namespace A108086.P13392091715245900337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A117440 n

end

end A108086.P13392091715245900337

namespace A108086

/-- `A097807(n)*A117440(n)` -/
def P13392091715245900337.Spec : Prop :=
  ∀ n, P13392091715245900337.a n = A108086 n

end A108086

/-! ## A108086.P12141036559264490002

`A007318(n)*A087960(A025581(n))`
-/

namespace A108086.P12141036559264490002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A087960 (A025581 n).toNat

end

end A108086.P12141036559264490002

namespace A108086

/-- `A007318(n)*A087960(A025581(n))` -/
def P12141036559264490002.Spec : Prop :=
  ∀ n, P12141036559264490002.a n = A108086 n

end A108086

/-! ## A108086.P6463315538255710407

`A007318(n)*A046980(A099375(n))`
-/

namespace A108086.P6463315538255710407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A046980 (A099375 n).toNat

end

end A108086.P6463315538255710407

namespace A108086

/-- `A007318(n)*A046980(A099375(n))` -/
def P6463315538255710407.Spec : Prop :=
  ∀ n, P6463315538255710407.a n = A108086 n

end A108086

/-! ## A108086.P14188011247634610846

`A057077(A025581(n))*A130595(n)`
-/

namespace A108086.P14188011247634610846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (A025581 n).toNat * A130595 n

end

end A108086.P14188011247634610846

namespace A108086

/-- `A057077(A025581(n))*A130595(n)` -/
def P14188011247634610846.Spec : Prop :=
  ∀ n, P14188011247634610846.a n = A108086 n

end A108086

/-! ## A108086.P8068745868440065399

`A007318(n)*A057077(A004736(n+1))`
-/

namespace A108086.P8068745868440065399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A057077 (A004736 (n + 1)).toNat

end

end A108086.P8068745868440065399

namespace A108086

/-- `A007318(n)*A057077(A004736(n+1))` -/
def P8068745868440065399.Spec : Prop :=
  ∀ n, P8068745868440065399.a n = A108086 n

end A108086

/-! ## A108086.P2384351061011716840

`A007318(n)*A057077(A025581(n)+1)`
-/

namespace A108086.P2384351061011716840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A057077 (A025581 n + 1).toNat

end

end A108086.P2384351061011716840

namespace A108086

/-- `A007318(n)*A057077(A025581(n)+1)` -/
def P2384351061011716840.Spec : Prop :=
  ∀ n, P2384351061011716840.a n = A108086 n

end A108086

/-! ## A108086.P16191609933759311779

`A062157(A004736(n+1))*A117440(n)`
-/

namespace A108086.P16191609933759311779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A004736 (n + 1)).toNat * A117440 n

end

end A108086.P16191609933759311779

namespace A108086

/-- `A062157(A004736(n+1))*A117440(n)` -/
def P16191609933759311779.Spec : Prop :=
  ∀ n, P16191609933759311779.a n = A108086 n

end A108086

/-! ## A108086.P11232234114991726157

`A007318(n)*A257170(A099375(n)+2)`
-/

namespace A108086.P11232234114991726157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A257170 (A099375 n + 2).toNat

end

end A108086.P11232234114991726157

namespace A108086

/-- `A007318(n)*A257170(A099375(n)+2)` -/
def P11232234114991726157.Spec : Prop :=
  ∀ n, P11232234114991726157.a n = A108086 n

end A108086

/-! ## A108086.P4205134497857209555

`A007318(n)*A117440(n)/A130595(n)`
-/

namespace A108086.P4205134497857209555
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 n * A117440 n : ℚ) / (A130595 n : ℚ)

end

end A108086.P4205134497857209555

namespace A108086

/-- `A007318(n)*A117440(n)/A130595(n)` -/
def P4205134497857209555.Spec : Prop :=
  ∀ n, P4205134497857209555.a n = (A108086 n : ℚ)

end A108086

/-! ## A108086.P17436599155692373653

`A057077(A004736(n+1)-1)*A130595(n)`
-/

namespace A108086.P17436599155692373653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (A004736 (n + 1) - 1).toNat * A130595 n

end

end A108086.P17436599155692373653

namespace A108086

/-- `A057077(A004736(n+1)-1)*A130595(n)` -/
def P17436599155692373653.Spec : Prop :=
  ∀ n, P17436599155692373653.a n = A108086 n

end A108086

/-! ## A108086.P5663014172389629182

`ceil(A134059(n)/3)*A057077(A004736(n+1))`
-/

namespace A108086.P5663014172389629182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134059 n : ℚ) / 3⌉ * A057077 (A004736 (n + 1)).toNat

end

end A108086.P5663014172389629182

namespace A108086

/-- `ceil(A134059(n)/3)*A057077(A004736(n+1))` -/
def P5663014172389629182.Spec : Prop :=
  ∀ n, P5663014172389629182.a n = A108086 n

end A108086

/-! ## A108086.P8327161989061454125

`A134059(A028310(n))/3*A057077(A004736(n+1))`
-/

namespace A108086.P8327161989061454125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134059 (A028310 n).toNat : ℚ) / 3 * (A057077 (A004736 (n + 1)).toNat : ℚ)

end

end A108086.P8327161989061454125

namespace A108086

/-- `A134059(A028310(n))/3*A057077(A004736(n+1))` -/
def P8327161989061454125.Spec : Prop :=
  ∀ n, P8327161989061454125.a n = (A108086 n : ℚ)

end A108086

/-! ## A108086.P12688941561585511334

`(A285118(n)+A285116(n))*A057077(A004736(n+1))`
-/

namespace A108086.P12688941561585511334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A285118 n + A285116 n) * A057077 (A004736 (n + 1)).toNat

end

end A108086.P12688941561585511334

namespace A108086

/-- `(A285118(n)+A285116(n))*A057077(A004736(n+1))` -/
def P12688941561585511334.Spec : Prop :=
  ∀ n, P12688941561585511334.a n = A108086 n

end A108086

/-! ## A108086.P8887842536886943947

`(A028276(n)-A028263(n))*A057077(A004736(n+1))`
-/

namespace A108086.P8887842536886943947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A028276 n - A028263 n) * A057077 (A004736 (n + 1)).toNat

end

end A108086.P8887842536886943947

namespace A108086

/-- `(A028276(n)-A028263(n))*A057077(A004736(n+1))` -/
def P8887842536886943947.Spec : Prop :=
  ∀ n, P8887842536886943947.a n = A108086 n

end A108086

/-! ## A108086.P8669798063033698893

`A176348(n)/A176346(n)*A057077(A004736(n+1))`
-/

namespace A108086.P8669798063033698893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176348 n : ℚ) / (A176346 n : ℚ) * (A057077 (A004736 (n + 1)).toNat : ℚ)

end

end A108086.P8669798063033698893

namespace A108086

/-- `A176348(n)/A176346(n)*A057077(A004736(n+1))` -/
def P8669798063033698893.Spec : Prop :=
  ∀ n, P8669798063033698893.a n = (A108086 n : ℚ)

end A108086

/-! ## A108086.P4061721758963928343

`A007318(n)*A033999(A245300(n))`
-/

namespace A108086.P4061721758963928343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A033999 (A245300 n).toNat

end

end A108086.P4061721758963928343

namespace A108086

/-- `A007318(n)*A033999(A245300(n))` -/
def P4061721758963928343.Spec : Prop :=
  ∀ n, P4061721758963928343.a n = A108086 n

end A108086

/-!
# A108087: Array, read by antidiagonals, where A(n,k) = exp(-1)*Sum_{i>=0} (i+k)^n/i!.

The programs for A108087, there is no canonical definition to state claims against.
-/

/-! ## A108087.P8207709795491203287

`A123158(n)-A082503(A143632(n))`
-/

namespace A108087.P8207709795491203287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123158 n - A082503 (A143632 n).toNat

end

end A108087.P8207709795491203287

/-! ## A108087.P1727737553825600583

`A123158(n)-A025469(A007053(n))`
-/

namespace A108087.P1727737553825600583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123158 n - A025469 (A007053 n).toNat

end

end A108087.P1727737553825600583

/-! ## A108087.P278375362992675605

`A123158(n)-A018843(A278818(n))`
-/

namespace A108087.P278375362992675605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123158 n - A018843 (A278818 n).toNat

end

end A108087.P278375362992675605

/-! ## A108087.P9394079559176965887

`A123158(n)-A321379(A131668(n))`
-/

namespace A108087.P9394079559176965887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123158 n - A321379 (A131668 n).toNat

end

end A108087.P9394079559176965887

/-!
# A108090: Numbers of the form (11^i)*(13^j).

The programs for A108090, there is no canonical definition to state claims against.
-/

/-! ## A108090.P11448020710237504308

`record[A324395(16*n)]`
-/

namespace A108090.P11448020710237504308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324395 (16 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108090.P11448020710237504308

/-! ## A108090.P16031936447655058052

`A324395(16*A089633(n))`
-/

namespace A108090.P16031936447655058052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324395 (16 * A089633 n).toNat

end

end A108090.P16031936447655058052

/-! ## A108090.P14003551552807401040

`A045970(A036561(n))^ceil(sin(n)²)`
-/

namespace A108090.P14003551552807401040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045970 (A036561 n).toNat : ℚ) ^ (⌈Real.sin (n : ℝ) ^ 2⌉ : ℤ)

end

end A108090.P14003551552807401040

/-! ## A108090.P5484565010389887749

`gcd(A000038(n), A045970(A036561(n)))`
-/

namespace A108090.P5484565010389887749
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A045970 (A036561 n).toNat)

end

end A108090.P5484565010389887749

/-! ## A108090.P9989508261619411780

`A045970(A036561(n))%A122220(n+1)`
-/

namespace A108090.P9989508261619411780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A045970 (A036561 n).toNat) (A122220 (n + 1))

end

end A108090.P9989508261619411780

/-!
# A108091: Coefficients of series whose 8th power is the theta series of E_8 (see A004009).

The programs for A108091, there is no canonical definition to state claims against.
-/

/-! ## A108091.P10039670308362937036

`A108093(n)+30*A108772(n)`
-/

namespace A108091.P10039670308362937036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108093 n + 30 * A108772 n

end

end A108091.P10039670308362937036

/-!
# A108093: Coefficients of series whose 24th power is the theta series of the Leech lattice (see A008408).

The programs for A108093, there is no canonical definition to state claims against.
-/

/-! ## A108093.P6262007841626063661

`A108091(n)-30*A108772(n)`
-/

namespace A108093.P6262007841626063661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108091 n - 30 * A108772 n

end

end A108093.P6262007841626063661

/-!
# A108098: Numbers m such that there is no k <= 2*m for which m! + k! - 1 is prime.

The programs for A108098, there is no canonical definition to state claims against.
-/

/-! ## A108098.P13412359087070459932

`A002024(A061779(n+1)+∑[A052606(n)])`
-/

namespace A108098.P13412359087070459932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052606 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A061779 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A108098.P13412359087070459932

/-!
# A108099: a(n) = 8*n^2 + 8*n + 4.

The programs for A108099, the canonical program `A108099.P5915517825114269260` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108099 has offset 0).

The definition of A108099 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*n²+8*n+4` (program `A108099.P5915517825114269260`, by `A108099.P5915517825114269260.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108099.P2870501101402048889

`8*n*(n+1)+4`
-/

namespace A108099.P2870501101402048889
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n * (n + 1) + 4

end

end A108099.P2870501101402048889

namespace A108099

/-- `8*n*(n+1)+4` -/
def P2870501101402048889.Spec : Prop :=
  ∀ n, (P2870501101402048889.a n : ℤ) = A108099 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2870501101402048889.correct : P2870501101402048889.Spec := by
  intro n
  simp only [A108099, Nat.add_sub_cancel, A108099.P2870501101402048889.a, A108099.P5915517825114269260.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A108099

/-! ## A108099.P3661150163219720465

`ogf((4+8x+4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A108099.P3661150163219720465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 8, 4] [1, -3, 3, -1] n

end

end A108099.P3661150163219720465

namespace A108099

/-- `ogf((4+8x+4x^2)/(1-3x+3x^2-x^3))` -/
def P3661150163219720465.Spec : Prop :=
  ∀ n, P3661150163219720465.a n = A108099 n

/-- Found by the tactic `generating_function`. -/
theorem P3661150163219720465.correct : P3661150163219720465.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108099, Nat.add_sub_cancel, A108099.P3661150163219720465.a, A108099.P5915517825114269260.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A108099

/-! ## A108099.P5915517825114269260

`8*n²+8*n+4`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108099

/-- `8*n²+8*n+4` -/
def P5915517825114269260.Spec : Prop :=
  ∀ n, (P5915517825114269260.a n : ℤ) = A108099 n

theorem P5915517825114269260.correct : P5915517825114269260.Spec := by
  intro n
  simp only [A108099]

end A108099

/-! ## A108099.P13475171938011081300

`2*A069894(n)`
-/

namespace A108099.P13475171938011081300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A069894 n

end

end A108099.P13475171938011081300

namespace A108099

/-- `2*A069894(n)` -/
def P13475171938011081300.Spec : Prop :=
  ∀ n, P13475171938011081300.a n = A108099 n

/-- Found by the tactic `unfold_references`. -/
theorem P13475171938011081300.correct : P13475171938011081300.Spec := by
  intro n
  simp only [A108099, Nat.add_sub_cancel, A108099.P13475171938011081300.a, A108099.P5915517825114269260.a, A069894, A069894.P6207372148760126868.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108099

/-! ## A108099.P9825923537254038049

`4*A001844(n)`
-/

namespace A108099.P9825923537254038049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A001844 n

end

end A108099.P9825923537254038049

namespace A108099

/-- `4*A001844(n)` -/
def P9825923537254038049.Spec : Prop :=
  ∀ n, P9825923537254038049.a n = A108099 n

/-- Found by the tactic `unfold_references`. -/
theorem P9825923537254038049.correct : P9825923537254038049.Spec := by
  intro n
  simp only [A108099, Nat.add_sub_cancel, A108099.P9825923537254038049.a, A108099.P5915517825114269260.a, A001844, A001844.P5037395199076350534.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108099

/-! ## A108099.P14905048051516979285

`or(4, ∑[16*n])`
-/

namespace A108099.P14905048051516979285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 4 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108099.P14905048051516979285

namespace A108099

/-- `or(4, ∑[16*n])` -/
def P14905048051516979285.Spec : Prop :=
  ∀ n, (P14905048051516979285.a n : ℤ) = A108099 n

end A108099

/-! ## A108099.P5063669998503149569

`xor(4, ∑[16*n])`
-/

namespace A108099.P5063669998503149569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 4 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108099.P5063669998503149569

namespace A108099

/-- `xor(4, ∑[16*n])` -/
def P5063669998503149569.Spec : Prop :=
  ∀ n, (P5063669998503149569.a n : ℤ) = A108099 n

end A108099

/-! ## A108099.P14899097922743246889

`lcm(2, Δ[n²]²)+2`
-/

namespace A108099.P14899097922743246889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2) + 2

end

end A108099.P14899097922743246889

namespace A108099

/-- `lcm(2, Δ[n²]²)+2` -/
def P14899097922743246889.Spec : Prop :=
  ∀ n, (P14899097922743246889.a n : ℤ) = A108099 n

end A108099

/-! ## A108099.P15923020801209313337

`∑[a(n-1)+16]` with `a(0)=4, a(1)=16`
-/

namespace A108099.P15923020801209313337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 16] fun n f1 =>
  f1 (n - 1) + 16

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108099.P15923020801209313337

namespace A108099

/-- `∑[a(n-1)+16]` -/
def P15923020801209313337.Spec : Prop :=
  ∀ n, (P15923020801209313337.a n : ℤ) = A108099 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15923020801209313337.correct : P15923020801209313337.Spec := by
  sequence_tactic Tactics.keepers_merged [A108099] [A108099.P15923020801209313337.f1, A108099.P15923020801209313337.a, A108099.P5915517825114269260.a] []

end A108099

/-! ## A108099.P8707574229464264520

`∑[ogf((4+8x+4x^2)/(1-2x+x^2))]`
-/

namespace A108099.P8707574229464264520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 8, 4] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108099.P8707574229464264520

namespace A108099

/-- `∑[ogf((4+8x+4x^2)/(1-2x+x^2))]` -/
def P8707574229464264520.Spec : Prop :=
  ∀ n, P8707574229464264520.a n = A108099 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8707574229464264520.correct : P8707574229464264520.Spec := by
  sequence_tactic Tactics.keepers_merged [A108099] [A108099.P8707574229464264520.f1, A108099.P8707574229464264520.a, A108099.P5915517825114269260.a] []

end A108099

/-! ## A108099.P3395053309538069717

`or(4, Δ[(2*n)^3])/3`
-/

namespace A108099.P3395053309538069717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 4 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℚ) / 3

end

end A108099.P3395053309538069717

namespace A108099

/-- `or(4, Δ[(2*n)^3])/3` -/
def P3395053309538069717.Spec : Prop :=
  ∀ n, P3395053309538069717.a n = (A108099 n : ℚ)

end A108099

/-! ## A108099.P7679795698346387958

`xor(4, Δ[(2*n)^3])/3`
-/

namespace A108099.P7679795698346387958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.xor 4 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℚ) / 3

end

end A108099.P7679795698346387958

namespace A108099

/-- `xor(4, Δ[(2*n)^3])/3` -/
def P7679795698346387958.Spec : Prop :=
  ∀ n, P7679795698346387958.a n = (A108099 n : ℚ)

end A108099

/-! ## A108099.P2769263546880355613

`4-∑[a(n-1)-16]` with `a(0)=0`
-/

namespace A108099.P2769263546880355613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 16

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108099.P2769263546880355613

namespace A108099

/-- `4-∑[a(n-1)-16]` -/
def P2769263546880355613.Spec : Prop :=
  ∀ n, P2769263546880355613.a n = A108099 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2769263546880355613.correct : P2769263546880355613.Spec := by
  sequence_tactic Tactics.keepers_merged [A108099] [A108099.P2769263546880355613.f1, A108099.P2769263546880355613.a, A108099.P5915517825114269260.a] []

end A108099

/-! ## A108099.P11793004729320277128

`ceil(2/acot(n+1+n)²)`
-/

namespace A108099.P11793004729320277128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n + 1 + n : ℝ) ^ 2⌉

end

end A108099.P11793004729320277128

namespace A108099

/-- `ceil(2/acot(n+1+n)²)` -/
def P11793004729320277128.Spec : Prop :=
  ∀ n, P11793004729320277128.a n = A108099 n

end A108099

/-! ## A108099.P11653061556774896094

`2/sin(acot(n+1+n))²`
-/

namespace A108099.P11653061556774896094
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 / Real.sin (SequenceMachineLib.acot (n + 1 + n : ℝ)) ^ 2

end

end A108099.P11653061556774896094

namespace A108099

/-- `2/sin(acot(n+1+n))²` -/
def P11653061556774896094.Spec : Prop :=
  ∀ n, P11653061556774896094.a n = (A108099 n : ℝ)

end A108099

/-! ## A108099.P11457472257413274474

`a(n-1)+n/(1/4)²` with `a(0)=4`
-/

namespace A108099.P11457472257413274474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4] fun n a =>
  a (n - 1) + (n : ℚ) / ((1 : ℚ) / 4) ^ 2

end

end A108099.P11457472257413274474

namespace A108099

/-- `a(n-1)+n/(1/4)²` -/
def P11457472257413274474.Spec : Prop :=
  ∀ n, P11457472257413274474.a n = (A108099 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11457472257413274474.correct : P11457472257413274474.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A108099, Nat.add_sub_cancel, A108099.P11457472257413274474.a, A108099.P5915517825114269260.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A108099, Nat.add_sub_cancel, A108099.P11457472257413274474.a, A108099.P5915517825114269260.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A108099

/-! ## A108099.P8809064960257580391

`record[4-(2*n-lcm(n-1, 2*n))]`
-/

namespace A108099.P8809064960257580391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ((2 * n : ℤ) - (Int.lcm ((n : ℤ) - 1) (2 * n : ℤ) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108099.P8809064960257580391

namespace A108099

/-- `record[4-(2*n-lcm(n-1, 2*n))]` -/
def P8809064960257580391.Spec : Prop :=
  ∀ n, P8809064960257580391.a n = A108099 n

end A108099

/-! ## A108099.P14626416072181320726

`(2*n)²-Δ[a(n-1)-(2*n)²]` with `a(0)=2`
-/

namespace A108099.P14626416072181320726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) - ((2 * n) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 : ℤ) - (f1 (n + 1) - f1 n)

end

end A108099.P14626416072181320726

namespace A108099

/-- `(2*n)²-Δ[a(n-1)-(2*n)²]` -/
def P14626416072181320726.Spec : Prop :=
  ∀ n, P14626416072181320726.a n = A108099 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14626416072181320726.correct : P14626416072181320726.Spec := by
  sequence_tactic Tactics.keepers_merged [A108099] [A108099.P14626416072181320726.f1, A108099.P14626416072181320726.a, A108099.P5915517825114269260.a] []

end A108099

/-! ## A108099.P11355464146377836885

`Δ[A171272(n)]`
-/

namespace A108099.P11355464146377836885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171272 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108099.P11355464146377836885

namespace A108099

/-- `Δ[A171272(n)]` -/
def P11355464146377836885.Spec : Prop :=
  ∀ n, P11355464146377836885.a n = A108099 n

end A108099

/-! ## A108099.P10170649828753986092

`4*sqrt(A007204(n))`
-/

namespace A108099.P10170649828753986092
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  4 * Real.sqrt (A007204 n : ℝ)

end

end A108099.P10170649828753986092

namespace A108099

/-- `4*sqrt(A007204(n))` -/
def P10170649828753986092.Spec : Prop :=
  ∀ n, P10170649828753986092.a n = (A108099 n : ℝ)

end A108099

