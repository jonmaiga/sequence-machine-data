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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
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
# A155000: a(n) = 8*a(n-1) + 56*a(n-2), n > 2; a(0)=1, a(1)=1, a(2)=15.

The programs for A155000, the canonical program `A155000.P13105485273437060868` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155000 has offset 0).

The definition of A155000 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*a(n-1)+56*a(n-2)` (program `A155000.P13105485273437060868`, by `A155000.P13105485273437060868.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155000.P17930557165584603620

`ogf((1-7x-49x^2)/(1-8x-56x^2))`
-/

namespace A155000.P17930557165584603620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7, -49] [1, -8, -56] n

end

end A155000.P17930557165584603620

namespace A155000

/-- `ogf((1-7x-49x^2)/(1-8x-56x^2))` -/
def P17930557165584603620.Spec : Prop :=
  ∀ n, P17930557165584603620.a n = A155000 n

/-- Found by the tactic `generating_function`. -/
theorem P17930557165584603620.correct : P17930557165584603620.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155000, Nat.add_sub_cancel, A155000.P17930557165584603620.a, A155000.P13105485273437060868.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155000

/-! ## A155000.P13105485273437060868

`8*a(n-1)+56*a(n-2)` with `a(0)=1, a(1)=1, a(2)=15`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155000

/-- `8*a(n-1)+56*a(n-2)` -/
def P13105485273437060868.Spec : Prop :=
  ∀ n, (P13105485273437060868.a n : ℤ) = A155000 n

theorem P13105485273437060868.correct : P13105485273437060868.Spec := by
  intro n
  simp only [A155000]

end A155000

/-! ## A155000.P13084730478822401996

`∑{#}[n, A155112(C(n+1, 2)+#)*7^(n-#)]`
-/

namespace A155000.P13084730478822401996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A155112 (Nat.choose (n + 1) 2 + k) : ℚ) * (7 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A155000.P13084730478822401996

namespace A155000

/-- `∑{#}[n, A155112(C(n+1, 2)+#)*7^(n-#)]` -/
def P13084730478822401996.Spec : Prop :=
  ∀ n, P13084730478822401996.a n = (A155000 n : ℚ)

end A155000

/-!
# A155001: a(n) = 9*a(n-1) + 72*a(n-2), n > 2; a(0)=1, a(1)=1, a(2)=17.

The programs for A155001, the canonical program `A155001.P9575094630512950244` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155001 has offset 0).

The definition of A155001 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*a(n-1)+72*a(n-2)` (program `A155001.P9575094630512950244`, by `A155001.P9575094630512950244.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155001.P9053063280136712017

`ogf((1-8x-64x^2)/(1-9x-72x^2))`
-/

namespace A155001.P9053063280136712017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8, -64] [1, -9, -72] n

end

end A155001.P9053063280136712017

namespace A155001

/-- `ogf((1-8x-64x^2)/(1-9x-72x^2))` -/
def P9053063280136712017.Spec : Prop :=
  ∀ n, P9053063280136712017.a n = A155001 n

/-- Found by the tactic `generating_function`. -/
theorem P9053063280136712017.correct : P9053063280136712017.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155001, Nat.add_sub_cancel, A155001.P9053063280136712017.a, A155001.P9575094630512950244.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155001

/-! ## A155001.P9575094630512950244

`9*a(n-1)+72*a(n-2)` with `a(0)=1, a(1)=1, a(2)=17`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155001

/-- `9*a(n-1)+72*a(n-2)` -/
def P9575094630512950244.Spec : Prop :=
  ∀ n, (P9575094630512950244.a n : ℤ) = A155001 n

theorem P9575094630512950244.correct : P9575094630512950244.Spec := by
  intro n
  simp only [A155001]

end A155001

/-!
# A155002: Triangle read by rows, A104762 * (A000129 * 0^(n-k)).

The programs for A155002, the canonical program `A155002.P17629905241763847314` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155002 has offset 1).

The definition of A155002 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155002.P17629905241763847314

`A000045(row(n)+1-col(n))*A215928(col(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A155002

/-- `A000045(row(n)+1-col(n))*A215928(col(n))` -/
def P17629905241763847314.Spec : Prop :=
  ∀ n, P17629905241763847314.a n = A155002 (n + 1)

theorem P17629905241763847314.correct : P17629905241763847314.Spec := by
  intro n
  simp only [A155002, Nat.add_sub_cancel]

end A155002

/-! ## A155002.P10615494171979805144

`A104762(1+n)*A215928(A002262(n))`
-/

namespace A155002.P10615494171979805144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104762 (1 + n) * A215928 (A002262 n).toNat

end

end A155002.P10615494171979805144

namespace A155002

/-- `A104762(1+n)*A215928(A002262(n))` -/
def P10615494171979805144.Spec : Prop :=
  ∀ n, P10615494171979805144.a n = A155002 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10615494171979805144.correct : P10615494171979805144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155002] [A155002.P10615494171979805144.a, A155002.P17629905241763847314.a] [A000045, A000045.P11838749114346432762.a, A002262, A002262.P17823619022233514403.a, A104762, A104762.P3269042206724362753.a, A215928, A215928.P9292469542158918024.a]

end A155002

/-! ## A155002.P2806228946970511164

`A000045(A004736(n+1))*A215928(A002262(n))`
-/

namespace A155002.P2806228946970511164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A004736 (n + 1)).toNat * A215928 (A002262 n).toNat

end

end A155002.P2806228946970511164

namespace A155002

/-- `A000045(A004736(n+1))*A215928(A002262(n))` -/
def P2806228946970511164.Spec : Prop :=
  ∀ n, P2806228946970511164.a n = A155002 (n + 1)

end A155002

/-! ## A155002.P1646898672246747076

`A000045(A025581(n)+1)*A215928(A002262(n))`
-/

namespace A155002.P1646898672246747076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A025581 n + 1).toNat * A215928 (A002262 n).toNat

end

end A155002.P1646898672246747076

namespace A155002

/-- `A000045(A025581(n)+1)*A215928(A002262(n))` -/
def P1646898672246747076.Spec : Prop :=
  ∀ n, P1646898672246747076.a n = A155002 (n + 1)

end A155002

/-! ## A155002.P3179610827414491994

`A185238(A130321(n))+A143866(n+1)`
-/

namespace A155002.P3179610827414491994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185238 (A130321 n).toNat + A143866 (n + 1)

end

end A155002.P3179610827414491994

namespace A155002

/-- `A185238(A130321(n))+A143866(n+1)` -/
def P3179610827414491994.Spec : Prop :=
  ∀ n, P3179610827414491994.a n = A155002 (n + 1)

end A155002

/-!
# A155005: Smallest number having exactly n divisors that are contained in its decimal representation.

The programs for A155005, there is no canonical definition to state claims against.
-/

/-! ## A155005.P5856569841030907482

`A099763(A236693(n+1))`
-/

namespace A155005.P5856569841030907482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099763 (A236693 (n + 1)).toNat

end

end A155005.P5856569841030907482

/-!
# A155006: Primes p such that (p-2)*(p+2)-+2*p are primes.

The programs for A155006, there is no canonical definition to state claims against.
-/

/-! ## A155006.P10853241277201353179

`∩[A028876(n+1)+1, A154319(n+1)]`
-/

namespace A155006.P10853241277201353179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028876 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155006.P10853241277201353179

/-! ## A155006.P8387324429705813402

`p?[Δ[A352804(n+1)²]]`
-/

namespace A155006.P8387324429705813402
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352804 (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155006.P8387324429705813402

/-! ## A155006.P12332131177039721496

`p?[Δ[A002620(A028876(n+1))]]`
-/

namespace A155006.P12332131177039721496
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (A028876 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155006.P12332131177039721496

/-!
# A155007: Primes p such that (p-3)*(p+3)-+3*p are primes.

The programs for A155007, there is no canonical definition to state claims against.
-/

/-! ## A155007.P14837737651122401446

`p?[lcm(A024936(n), A239414(n+1))]`
-/

namespace A155007.P14837737651122401446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A024936 n) (A239414 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A155007.P14837737651122401446

/-!
# A155008: Primes p such that (p-a)*(p+a)-+a*p are primes,a=4.

The programs for A155008, there is no canonical definition to state claims against.
-/

/-! ## A155008.P9772668733171596677

`A275415(A273131(n+2))`
-/

namespace A155008.P9772668733171596677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275415 (A273131 (n + 2)).toNat

end

end A155008.P9772668733171596677

/-! ## A155008.P5530160656582115335

`record[p?[A213369(A330748(n))]]`
-/

namespace A155008.P5530160656582115335
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213369 (A330748 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155008.P5530160656582115335

/-! ## A155008.P12750395342783206722

`p?[record[A131507(A138464(n+1))]]`
-/

namespace A155008.P12750395342783206722
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131507 (A138464 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155008.P12750395342783206722

/-! ## A155008.P6575383283199125620

`p?[record[A059905(A038562(n+2))]]`
-/

namespace A155008.P6575383283199125620
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059905 (A038562 (n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155008.P6575383283199125620

/-! ## A155008.P3427403740667707694

`A077800(lt[A228571(n), A004018(n)])`
-/

namespace A155008.P3427403740667707694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228571 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077800 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A155008.P3427403740667707694

/-!
# A155009: Primes p such that (p-a)*(p+a)-+a*p are primes,a=5.

The programs for A155009, there is no canonical definition to state claims against.
-/

/-! ## A155009.P5215123528768696440

`A187731(lt[A029744(n+1), A268886(n+3)])`
-/

namespace A155009.P5215123528768696440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029744 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268886 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187731 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A155009.P5215123528768696440

/-! ## A155009.P17273186232863529119

`A000040(lt[A002288(n+1), A138882(3*(n+1))])`
-/

namespace A155009.P17273186232863529119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002288 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138882 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A155009.P17273186232863529119

/-! ## A155009.P1251400757461319414

`p?[A258266(record[A277891(n+1)])]`
-/

namespace A155009.P1251400757461319414
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277891 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258266 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155009.P1251400757461319414

/-! ## A155009.P16140895486238143008

`record[A027748(∑[A335451(2*n+5)+1])]`
-/

namespace A155009.P16140895486238143008
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335451 (2 * n + 5) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027748 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155009.P16140895486238143008

/-!
# A155010: Primes p such that (p-a)*(p+a)-+a*p and (p-b)*(p+b)-+b*p are primes, a=2,b=3.

The programs for A155010, there is no canonical definition to state claims against.
-/

/-! ## A155010.P1586226385122804587

`∩[A155006(n+1), A155007(n+1)]`
-/

namespace A155010.P1586226385122804587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155006 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155007 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155010.P1586226385122804587

/-!
# A155011: Sophie Germain Fibonacci prime numbers.

The programs for A155011, there is no canonical definition to state claims against.
-/

/-! ## A155011.P2164369617467320751

`(A263880(n+1)-1)/2`
-/

namespace A155011.P2164369617467320751
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A263880 (n + 1) - 1 : ℚ) / 2

end

end A155011.P2164369617467320751

/-!
# A155012: Fibonacci prime numbers f, 3*f+2 are also primes.

The programs for A155012, there is no canonical definition to state claims against.
-/

/-! ## A155012.P4771405650374472425

`A005478(A117536(n)+2)`
-/

namespace A155012.P4771405650374472425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005478 (A117536 n + 2).toNat

end

end A155012.P4771405650374472425

/-! ## A155012.P17646856306653977003

`A139095(A262527(n+1)+3)`
-/

namespace A155012.P17646856306653977003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139095 (A262527 (n + 1) + 3).toNat

end

end A155012.P17646856306653977003

/-! ## A155012.P14954957845963066359

`A233515(∑[A109129(n+1)]+2)`
-/

namespace A155012.P14954957845963066359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109129 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233515 (∑ j ∈ Finset.range (n + 1), f1 j + 2).toNat

end

end A155012.P14954957845963066359

/-!
# A155013: Integer part of square root of n^5 = A000584(n).

The programs for A155013, the canonical program `A155013.P13647464448451244234` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155013 has offset 1).

The definition of A155013 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155013.P13647464448451244234

`floor(sqrt((n+1)^5))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155013

/-- `floor(sqrt((n+1)^5))` -/
def P13647464448451244234.Spec : Prop :=
  ∀ n, (P13647464448451244234.a n : ℤ) = A155013 (n + 1)

theorem P13647464448451244234.correct : P13647464448451244234.Spec := by
  intro n
  simp only [A155013, Nat.add_sub_cancel]

end A155013

/-! ## A155013.P12137768847034340400

`record[floor((1-n)²^(5/4))]`
-/

namespace A155013.P12137768847034340400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((1 - (n : ℤ)) ^ 2 : ℝ) ^ ((5 : ℚ) / 4 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155013.P12137768847034340400

namespace A155013

/-- `record[floor((1-n)²^(5/4))]` -/
def P12137768847034340400.Spec : Prop :=
  ∀ n, P12137768847034340400.a n = A155013 (n + 1)

end A155013

/-! ## A155013.P17326662859488694465

`floor(∑[2*n+1]^(5/4))%A016947(n)`
-/

namespace A155013.P17326662859488694465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) ^ ((5 : ℚ) / 4 : ℝ)⌋ (A016947 n)

end

end A155013.P17326662859488694465

namespace A155013

/-- `floor(∑[2*n+1]^(5/4))%A016947(n)` -/
def P17326662859488694465.Spec : Prop :=
  ∀ n, P17326662859488694465.a n = A155013 (n + 1)

end A155013

/-! ## A155013.P4666073942791932194

`floor((n+1)²*sqrt(n+1))%A158316(n+1)`
-/

namespace A155013.P4666073942791932194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊((n + 1) ^ 2 : ℝ) * Real.sqrt (n + 1 : ℝ)⌋ (A158316 (n + 1))

end

end A155013.P4666073942791932194

namespace A155013

/-- `floor((n+1)²*sqrt(n+1))%A158316(n+1)` -/
def P4666073942791932194.Spec : Prop :=
  ∀ n, P4666073942791932194.a n = A155013 (n + 1)

end A155013

/-! ## A155013.P7288417908406105808

`ceil(sqrt((n+1)^5+A002265(2*n)+1))-1`
-/

namespace A155013.P7288417908406105808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (((n + 1) ^ 5 : ℤ) + (A002265 (2 * n) + 1) : ℝ)⌉ - 1

end

end A155013.P7288417908406105808

namespace A155013

/-- `ceil(sqrt((n+1)^5+A002265(2*n)+1))-1` -/
def P7288417908406105808.Spec : Prop :=
  ∀ n, P7288417908406105808.a n = A155013 (n + 1)

end A155013

/-! ## A155013.P17591432924639272848

`A185603((n+1)²)`
-/

namespace A155013.P17591432924639272848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185603 ((n + 1) ^ 2)

end

end A155013.P17591432924639272848

namespace A155013

/-- `A185603((n+1)²)` -/
def P17591432924639272848.Spec : Prop :=
  ∀ n, P17591432924639272848.a n = A155013 (n + 1)

end A155013

/-! ## A155013.P3644688718462241894

`fp[(n+1)^(2/5)-1]`
-/

namespace A155013.P3644688718462241894
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ ((2 : ℚ) / 5 : ℝ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A155013.P3644688718462241894

namespace A155013

/-- `fp[(n+1)^(2/5)-1]` -/
def P3644688718462241894.Spec : Prop :=
  ∀ n, (P3644688718462241894.a n : ℤ) = A155013 (n + 1)

end A155013

/-!
# A155014: a(n) = floor(sqrt(n^7)).

The programs for A155014, the canonical program `A155014.P11135767582627579295` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155014 has offset 0).

The definition of A155014 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(sqrt(n^7))` (program `A155014.P11135767582627579295`, by `A155014.P11135767582627579295.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155014.P11135767582627579295

`floor(sqrt(n^7))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155014

/-- `floor(sqrt(n^7))` -/
def P11135767582627579295.Spec : Prop :=
  ∀ n, (P11135767582627579295.a n : ℤ) = A155014 n

theorem P11135767582627579295.correct : P11135767582627579295.Spec := by
  intro n
  simp only [A155014]

end A155014

/-! ## A155014.P16083762541033390491

`or(floor(n²*sqrt(n)*n), char[1])`
-/

namespace A155014.P16083762541033390491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ⌊(n ^ 2 : ℝ) * Real.sqrt (n : ℝ) * (n : ℝ)⌋ ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A155014.P16083762541033390491

namespace A155014

/-- `or(floor(n²*sqrt(n)*n), char[1])` -/
def P16083762541033390491.Spec : Prop :=
  ∀ n, P16083762541033390491.a n = A155014 n

end A155014

/-! ## A155014.P8594039001959845461

`ceil(sqrt(A258806(n)))-1`
-/

namespace A155014.P8594039001959845461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A258806 n : ℝ)⌉ - 1

end

end A155014.P8594039001959845461

namespace A155014

/-- `ceil(sqrt(A258806(n)))-1` -/
def P8594039001959845461.Spec : Prop :=
  ∀ n, P8594039001959845461.a n = A155014 n

end A155014

/-! ## A155014.P16285728569225699951

`ceil(sqrt(A001015(n)+1))-1`
-/

namespace A155014.P16285728569225699951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A001015 n + 1 : ℝ)⌉ - 1

end

end A155014.P16285728569225699951

namespace A155014

/-- `ceil(sqrt(A001015(n)+1))-1` -/
def P16285728569225699951.Spec : Prop :=
  ∀ n, P16285728569225699951.a n = A155014 n

end A155014

/-! ## A155014.P10589817234650120510

`floor(n^(7/2))%A140147(n+1)`
-/

namespace A155014.P10589817234650120510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊(n : ℝ) ^ ((7 : ℚ) / 2 : ℝ)⌋ (A140147 (n + 1))

end

end A155014.P10589817234650120510

namespace A155014

/-- `floor(n^(7/2))%A140147(n+1)` -/
def P10589817234650120510.Spec : Prop :=
  ∀ n, P10589817234650120510.a n = A155014 n

end A155014

/-! ## A155014.P10881753914709697055

`A255616(A000124(n+6)+6)-A000007(n)`
-/

namespace A155014.P10881753914709697055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255616 (A000124 (n + 6) + 6).toNat - A000007 n

end

end A155014.P10881753914709697055

namespace A155014

/-- `A255616(A000124(n+6)+6)-A000007(n)` -/
def P10881753914709697055.Spec : Prop :=
  ∀ n, P10881753914709697055.a n = A155014 n

end A155014

/-! ## A155014.P6387446445330811856

`A255616(A000096(n+5)+8)%A209447(n)`
-/

namespace A155014.P6387446445330811856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A255616 (A000096 (n + 5) + 8).toNat) (A209447 n)

end

end A155014.P6387446445330811856

namespace A155014

/-- `A255616(A000096(n+5)+8)%A209447(n)` -/
def P6387446445330811856.Spec : Prop :=
  ∀ n, P6387446445330811856.a n = A155014 n

end A155014

/-!
# A155015: Integer part of square root of n^11 = A008455(n).

The programs for A155015, the canonical program `A155015.P8406509982502951084` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155015 has offset 0).

The definition of A155015 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155015.P8406509982502951084

`floor(sqrt(n^11))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155015

/-- `floor(sqrt(n^11))` -/
def P8406509982502951084.Spec : Prop :=
  ∀ n, (P8406509982502951084.a n : ℤ) = A155015 n

theorem P8406509982502951084.correct : P8406509982502951084.Spec := by
  intro n
  simp only [A155015]

end A155015

/-! ## A155015.P13081659429065121993

`lcm((-1)^n, floor(n^(11/2)))`
-/

namespace A155015.P13081659429065121993
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((-1) ^ n) ⌊(n : ℝ) ^ ((11 : ℚ) / 2 : ℝ)⌋

end

end A155015.P13081659429065121993

namespace A155015

/-- `lcm((-1)^n, floor(n^(11/2)))` -/
def P13081659429065121993.Spec : Prop :=
  ∀ n, (P13081659429065121993.a n : ℤ) = A155015 n

end A155015

/-! ## A155015.P2531559643775500481

`floor(n^(11/2))*ceil(abs(sin(n)))`
-/

namespace A155015.P2531559643775500481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) ^ ((11 : ℚ) / 2 : ℝ)⌋ * ⌈|Real.sin (n : ℝ)|⌉

end

end A155015.P2531559643775500481

namespace A155015

/-- `floor(n^(11/2))*ceil(abs(sin(n)))` -/
def P2531559643775500481.Spec : Prop :=
  ∀ n, P2531559643775500481.a n = A155015 n

end A155015

/-! ## A155015.P14000570715271493576

`ceil(sqrt(A008455(n)+1))-1`
-/

namespace A155015.P14000570715271493576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A008455 n + 1 : ℝ)⌉ - 1

end

end A155015.P14000570715271493576

namespace A155015

/-- `ceil(sqrt(A008455(n)+1))-1` -/
def P14000570715271493576.Spec : Prop :=
  ∀ n, P14000570715271493576.a n = A155015 n

end A155015

/-! ## A155015.P9770490049053309990

`floor(n^(11/2))%∑[A351193(2*n+5)]`
-/

namespace A155015.P9770490049053309990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351193 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊(n : ℝ) ^ ((11 : ℚ) / 2 : ℝ)⌋ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A155015.P9770490049053309990

namespace A155015

/-- `floor(n^(11/2))%∑[A351193(2*n+5)]` -/
def P9770490049053309990.Spec : Prop :=
  ∀ n, P9770490049053309990.a n = A155015 n

end A155015

/-!
# A155016: Integer part of square root of A010801.

The programs for A155016, the canonical program `A155016.P3022754138813768289` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155016 has offset 0).

The definition of A155016 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155016.P3022754138813768289

`floor(sqrt(n^13))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155016

/-- `floor(sqrt(n^13))` -/
def P3022754138813768289.Spec : Prop :=
  ∀ n, (P3022754138813768289.a n : ℤ) = A155016 n

theorem P3022754138813768289.correct : P3022754138813768289.Spec := by
  intro n
  simp only [A155016]

end A155016

/-!
# A155017: a(n) = 10*a(n-1) + 90*a(n-2), n>2 ; a(0)=1, a(1)=1, a(2)=19 .

The programs for A155017, the canonical program `A155017.P17840314902327639376` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155017 has offset 0).

The definition of A155017 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*a(n-1)+90*a(n-2)` (program `A155017.P17840314902327639376`, by `A155017.P17840314902327639376.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155017.P1652686703174074217

`ogf((1-9x-81x^2)/(1-10x-90x^2))`
-/

namespace A155017.P1652686703174074217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -9, -81] [1, -10, -90] n

end

end A155017.P1652686703174074217

namespace A155017

/-- `ogf((1-9x-81x^2)/(1-10x-90x^2))` -/
def P1652686703174074217.Spec : Prop :=
  ∀ n, P1652686703174074217.a n = A155017 n

/-- Found by the tactic `generating_function`. -/
theorem P1652686703174074217.correct : P1652686703174074217.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155017, Nat.add_sub_cancel, A155017.P1652686703174074217.a, A155017.P17840314902327639376.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155017

/-! ## A155017.P17840314902327639376

`10*a(n-1)+90*a(n-2)` with `a(0)=1, a(1)=1, a(2)=19`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155017

/-- `10*a(n-1)+90*a(n-2)` -/
def P17840314902327639376.Spec : Prop :=
  ∀ n, (P17840314902327639376.a n : ℤ) = A155017 n

theorem P17840314902327639376.correct : P17840314902327639376.Spec := by
  intro n
  simp only [A155017]

end A155017

/-!
# A155018: Integer part of square root of n^15 = A010803(n).

The programs for A155018, the canonical program `A155018.P2722340609368201903` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155018 has offset 0).

The definition of A155018 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155018.P2722340609368201903

`floor(sqrt(n^15))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155018

/-- `floor(sqrt(n^15))` -/
def P2722340609368201903.Spec : Prop :=
  ∀ n, (P2722340609368201903.a n : ℤ) = A155018 n

theorem P2722340609368201903.correct : P2722340609368201903.Spec := by
  intro n
  simp only [A155018]

end A155018

/-! ## A155018.P7474781318670631755

`A000093(n^5)`
-/

namespace A155018.P7474781318670631755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000093 (n ^ 5)

end

end A155018.P7474781318670631755

namespace A155018

/-- `A000093(n^5)` -/
def P7474781318670631755.Spec : Prop :=
  ∀ n, P7474781318670631755.a n = A155018 n

/-- Found by the tactic `unfold_references`. -/
theorem P7474781318670631755.correct : P7474781318670631755.Spec := by
  intro n
  simp only [A155018, Nat.add_sub_cancel, A155018.P7474781318670631755.a, A155018.P2722340609368201903.a, A000093, A000093.P17445405278724815419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155018

/-! ## A155018.P5977459587989906855

`sqrt(A065733(n^5))`
-/

namespace A155018.P5977459587989906855
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A065733 (n ^ 5) : ℝ)

end

end A155018.P5977459587989906855

namespace A155018

/-- `sqrt(A065733(n^5))` -/
def P5977459587989906855.Spec : Prop :=
  ∀ n, P5977459587989906855.a n = (A155018 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5977459587989906855.correct : P5977459587989906855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155018] [A155018.P5977459587989906855.a, A155018.P2722340609368201903.a] [A065733, A065733.P3623888993656221851.a, A000093, A000093.P17445405278724815419.a]

end A155018

/-!
# A155019: Integer part of square root of n^17 = A010805(n).

The programs for A155019, the canonical program `A155019.P17191869478507097838` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155019 has offset 0).

The definition of A155019 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155019.P17191869478507097838

`floor(sqrt(n^17))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155019

/-- `floor(sqrt(n^17))` -/
def P17191869478507097838.Spec : Prop :=
  ∀ n, (P17191869478507097838.a n : ℤ) = A155019 n

theorem P17191869478507097838.correct : P17191869478507097838.Spec := by
  intro n
  simp only [A155019]

end A155019

/-! ## A155019.P913013395377007678

`ceil(sqrt(∏{p}[n, #]+n^17))-1`
-/

namespace A155019.P913013395377007678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((∏ p ∈ Nat.primeFactors (f1 n), p + n ^ 17 : ℕ) : ℝ)⌉ - 1

end

end A155019.P913013395377007678

namespace A155019

/-- `ceil(sqrt(∏{p}[n, #]+n^17))-1` -/
def P913013395377007678.Spec : Prop :=
  ∀ n, P913013395377007678.a n = A155019 n

end A155019

/-! ## A155019.P16093349130816084796

`ceil(sqrt(A054519(n)+n^17))-1`
-/

namespace A155019.P16093349130816084796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A054519 n + (n ^ 17 : ℤ) : ℝ)⌉ - 1

end

end A155019.P16093349130816084796

namespace A155019

/-- `ceil(sqrt(A054519(n)+n^17))-1` -/
def P16093349130816084796.Spec : Prop :=
  ∀ n, P16093349130816084796.a n = A155019 n

end A155019

/-! ## A155019.P15888237054834299713

`ceil(sqrt(A261913(n)+n^17))-1`
-/

namespace A155019.P15888237054834299713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A261913 n + (n ^ 17 : ℤ) : ℝ)⌉ - 1

end

end A155019.P15888237054834299713

namespace A155019

/-- `ceil(sqrt(A261913(n)+n^17))-1` -/
def P15888237054834299713.Spec : Prop :=
  ∀ n, P15888237054834299713.a n = A155019 n

end A155019

/-! ## A155019.P10139851434501173023

`ceil(sqrt(A072799(n+1)+n^17))-1`
-/

namespace A155019.P10139851434501173023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A072799 (n + 1) + (n ^ 17 : ℤ) : ℝ)⌉ - 1

end

end A155019.P10139851434501173023

namespace A155019

/-- `ceil(sqrt(A072799(n+1)+n^17))-1` -/
def P10139851434501173023.Spec : Prop :=
  ∀ n, P10139851434501173023.a n = A155019 n

end A155019

/-!
# A155020: a(n) = 2*a(n-1) + 2*a(n-2) for n > 2, a(0)=1, a(1)=1, a(2)=3.

The programs for A155020, the canonical program `A155020.P8513865519749884637` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155020 has offset 0).

The definition of A155020 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+2*a(n-2)` (program `A155020.P8513865519749884637`, by `A155020.P8513865519749884637.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155020.P12866370411168969327

`ogf((1-x-x^2)/(1-2x-2x^2))`
-/

namespace A155020.P12866370411168969327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -2, -2] n

end

end A155020.P12866370411168969327

namespace A155020

/-- `ogf((1-x-x^2)/(1-2x-2x^2))` -/
def P12866370411168969327.Spec : Prop :=
  ∀ n, P12866370411168969327.a n = A155020 n

/-- Found by the tactic `generating_function`. -/
theorem P12866370411168969327.correct : P12866370411168969327.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155020, Nat.add_sub_cancel, A155020.P12866370411168969327.a, A155020.P8513865519749884637.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155020

/-! ## A155020.P8513865519749884637

`2*a(n-1)+2*a(n-2)` with `a(0)=1, a(1)=1, a(2)=3`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155020

/-- `2*a(n-1)+2*a(n-2)` -/
def P8513865519749884637.Spec : Prop :=
  ∀ n, (P8513865519749884637.a n : ℤ) = A155020 n

theorem P8513865519749884637.correct : P8513865519749884637.Spec := by
  intro n
  simp only [A155020]

end A155020

/-! ## A155020.P17016358382038890456

`round((sqrt(3)+1)*a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A155020.P17016358382038890456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.roundAway ((Real.sqrt (3 : ℝ) + 1) * (a (n - 1) : ℝ))

end

end A155020.P17016358382038890456

namespace A155020

/-- `round((sqrt(3)+1)*a(n-1))` -/
def P17016358382038890456.Spec : Prop :=
  ∀ n, P17016358382038890456.a n = A155020 n

end A155020

/-! ## A155020.P4256572574748136689

`2*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A155020.P4256572574748136689
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  2 * (a (n - 1) + a (n - 2))

end

end A155020.P4256572574748136689

namespace A155020

/-- `2*(a(n-1)+a(n-2))` -/
def P4256572574748136689.Spec : Prop :=
  ∀ n, (P4256572574748136689.a n : ℤ) = A155020 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4256572574748136689.correct : P4256572574748136689.Spec := by
  intro n
  simp only [A155020, Nat.add_sub_cancel, A155020.P4256572574748136689.a, A155020.P8513865519749884637.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A155020

/-! ## A155020.P10466170164960692726

`2*(a(n-1)-floor(-a(n-2)))` with `a(0)=1, a(1)=1, a(2)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A155020.P10466170164960692726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A155020.P10466170164960692726

namespace A155020

/-- `2*(a(n-1)-floor(-a(n-2)))` -/
def P10466170164960692726.Spec : Prop :=
  ∀ n, P10466170164960692726.a n = A155020 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10466170164960692726.correct : P10466170164960692726.Spec := by
  sequence_tactic Tactics.keepers_merged [A155020] [A155020.P10466170164960692726.a, A155020.P8513865519749884637.a] []

end A155020

/-! ## A155020.P13416148034756974799

`2*(a(n-1)-ceil(-a(n-2)))` with `a(0)=1, a(1)=1, a(2)=3`

`ceil` is left out, it is the identity on integers.
-/

namespace A155020.P13416148034756974799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A155020.P13416148034756974799

namespace A155020

/-- `2*(a(n-1)-ceil(-a(n-2)))` -/
def P13416148034756974799.Spec : Prop :=
  ∀ n, P13416148034756974799.a n = A155020 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13416148034756974799.correct : P13416148034756974799.Spec := by
  sequence_tactic Tactics.keepers_merged [A155020] [A155020.P13416148034756974799.a, A155020.P8513865519749884637.a] []

end A155020

/-! ## A155020.P6037562166841641616

`2*(a(n-1)-round(-a(n-2)))` with `a(0)=1, a(1)=1, a(2)=3`

`round` is left out, it is the identity on integers.
-/

namespace A155020.P6037562166841641616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A155020.P6037562166841641616

namespace A155020

/-- `2*(a(n-1)-round(-a(n-2)))` -/
def P6037562166841641616.Spec : Prop :=
  ∀ n, P6037562166841641616.a n = A155020 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6037562166841641616.correct : P6037562166841641616.Spec := by
  sequence_tactic Tactics.keepers_merged [A155020] [A155020.P6037562166841641616.a, A155020.P8513865519749884637.a] []

end A155020

/-! ## A155020.P11513141826447085841

`2-2*(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A155020.P11513141826447085841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  2 - 2 * (1 - a (n - 1) - a (n - 2))

end

end A155020.P11513141826447085841

namespace A155020

/-- `2-2*(1-a(n-1)-a(n-2))` -/
def P11513141826447085841.Spec : Prop :=
  ∀ n, P11513141826447085841.a n = A155020 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11513141826447085841.correct : P11513141826447085841.Spec := by
  sequence_tactic Tactics.keepers_merged [A155020] [A155020.P11513141826447085841.a, A155020.P8513865519749884637.a] []

end A155020

/-! ## A155020.P243913859726592036

`a(n-1)+a(n-2)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A155020.P243913859726592036
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  a (n - 1) + (a (n - 2) + (a (n - 1) + a (n - 2)))

end

end A155020.P243913859726592036

namespace A155020

/-- `a(n-1)+a(n-2)+a(n-1)+a(n-2)` -/
def P243913859726592036.Spec : Prop :=
  ∀ n, (P243913859726592036.a n : ℤ) = A155020 n

/-- Found by the tactic `unfold_ring`. -/
theorem P243913859726592036.correct : P243913859726592036.Spec := by
  intro n
  simp only [A155020, Nat.add_sub_cancel, A155020.P243913859726592036.a, A155020.P8513865519749884637.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A155020

/-! ## A155020.P17584651231381741568

`A028859((n-1)%(n+1))`
-/

namespace A155020.P17584651231381741568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028859 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A155020.P17584651231381741568

namespace A155020

/-- `A028859((n-1)%(n+1))` -/
def P17584651231381741568.Spec : Prop :=
  ∀ n, P17584651231381741568.a n = A155020 n

end A155020

/-! ## A155020.P15463304454038744610

`A052945(n-1)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A155020.P15463304454038744610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A052945 (n - 1) + a (n - 1)

end

end A155020.P15463304454038744610

namespace A155020

/-- `A052945(n-1)+a(n-1)` -/
def P15463304454038744610.Spec : Prop :=
  ∀ n, P15463304454038744610.a n = A155020 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15463304454038744610.correct : P15463304454038744610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155020] [A155020.P15463304454038744610.a, A155020.P8513865519749884637.a] [A052945, A052945.P3457878619843099141.a]

end A155020

/-! ## A155020.P18227497660569939064

`A038508(n)-A131577(n)`
-/

namespace A155020.P18227497660569939064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038508 n - A131577 n

end

end A155020.P18227497660569939064

namespace A155020

/-- `A038508(n)-A131577(n)` -/
def P18227497660569939064.Spec : Prop :=
  ∀ n, P18227497660569939064.a n = A155020 n

end A155020

/-! ## A155020.P2660473207441103458

`A002605(abs(1-n))+A002605(n)`
-/

namespace A155020.P2660473207441103458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 |1 - (n : ℤ)|.toNat + A002605 n

end

end A155020.P2660473207441103458

namespace A155020

/-- `A002605(abs(1-n))+A002605(n)` -/
def P2660473207441103458.Spec : Prop :=
  ∀ n, P2660473207441103458.a n = A155020 n

end A155020

/-! ## A155020.P4575575311270647066

`Δ[floor(a(n-1)*(1+sqrt(3)))]` with `a(0)=0, a(1)=1`
-/

namespace A155020.P4575575311270647066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  ⌊(f1 (n - 1) : ℝ) * (1 + Real.sqrt (3 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155020.P4575575311270647066

namespace A155020

/-- `Δ[floor(a(n-1)*(1+sqrt(3)))]` -/
def P4575575311270647066.Spec : Prop :=
  ∀ n, P4575575311270647066.a n = A155020 n

end A155020

/-! ## A155020.P656810185388780293

`ceil(∑[A026150(n)/2])`
-/

namespace A155020.P656810185388780293
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026150 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A155020.P656810185388780293

namespace A155020

/-- `ceil(∑[A026150(n)/2])` -/
def P656810185388780293.Spec : Prop :=
  ∀ n, P656810185388780293.a n = A155020 n

end A155020

/-! ## A155020.P12977416369925118809

`ceil(A002605(n+1)/2)`
-/

namespace A155020.P12977416369925118809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A002605 (n + 1) : ℚ) / 2⌉

end

end A155020.P12977416369925118809

namespace A155020

/-- `ceil(A002605(n+1)/2)` -/
def P12977416369925118809.Spec : Prop :=
  ∀ n, P12977416369925118809.a n = A155020 n

end A155020

/-! ## A155020.P7764734922686880803

`ceil((A005665(n)+1)/2)`
-/

namespace A155020.P7764734922686880803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A005665 n + 1 : ℚ) / 2⌉

end

end A155020.P7764734922686880803

namespace A155020

/-- `ceil((A005665(n)+1)/2)` -/
def P7764734922686880803.Spec : Prop :=
  ∀ n, P7764734922686880803.a n = A155020 n

end A155020

/-! ## A155020.P9600171610072510352

`A052945(n)-A002605(n)`
-/

namespace A155020.P9600171610072510352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052945 n - A002605 n

end

end A155020.P9600171610072510352

namespace A155020

/-- `A052945(n)-A002605(n)` -/
def P9600171610072510352.Spec : Prop :=
  ∀ n, P9600171610072510352.a n = A155020 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9600171610072510352.correct : P9600171610072510352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155020] [A155020.P9600171610072510352.a, A155020.P8513865519749884637.a] [A002605, A002605.P4908228614026404610.a, A052945, A052945.P3457878619843099141.a]

end A155020

/-! ## A155020.P14351941299954024536

`A121907(n)/A122553(n)`
-/

namespace A155020.P14351941299954024536
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A121907 n : ℚ) / (A122553 n : ℚ)

end

end A155020.P14351941299954024536

namespace A155020

/-- `A121907(n)/A122553(n)` -/
def P14351941299954024536.Spec : Prop :=
  ∀ n, P14351941299954024536.a n = (A155020 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14351941299954024536.correct : P14351941299954024536.Spec := by
  sequence_tactic Tactics.window7_closers_references [A155020] [A155020.P14351941299954024536.a, A155020.P8513865519749884637.a] [A121907, A121907.P6444750775491400594.a, A122553, A122553.P3927573479016407879.a]

end A155020

/-! ## A155020.P9191646063569299789

`A052945(n)+A005665(n)-A005666(n)`
-/

namespace A155020.P9191646063569299789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052945 n + A005665 n - A005666 n

end

end A155020.P9191646063569299789

namespace A155020

/-- `A052945(n)+A005665(n)-A005666(n)` -/
def P9191646063569299789.Spec : Prop :=
  ∀ n, P9191646063569299789.a n = A155020 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9191646063569299789.correct : P9191646063569299789.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155020] [A155020.P9191646063569299789.a, A155020.P8513865519749884637.a] [A005665, A005665.P9211530614761677807.a, A005666, A005666.P9289590962323084017.a, A052945, A052945.P3457878619843099141.a]

end A155020

/-!
# A155024: Primes with distinct nonprime digits.

The programs for A155024, there is no canonical definition to state claims against.
-/

/-! ## A155024.P3006420325946197641

`∩[A029743(n+1), A034844(n+1)]`
-/

namespace A155024.P3006420325946197641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029743 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034844 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155024.P3006420325946197641

/-! ## A155024.P16106699450931326408

`∩[A029743(n+1), A084984(n+1)]`
-/

namespace A155024.P16106699450931326408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029743 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084984 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155024.P16106699450931326408

/-! ## A155024.P5749965648130648411

`∩[A029740(n+1), A034844(n+1)]`
-/

namespace A155024.P5749965648130648411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029740 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034844 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155024.P5749965648130648411

/-! ## A155024.P6656167443057333271

`record[A137564(A034844(n+2))]`
-/

namespace A155024.P6656167443057333271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 (A034844 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155024.P6656167443057333271

/-! ## A155024.P13197591358127263440

`filter[A034844(n+1), A178788(#)]`
-/

namespace A155024.P13197591358127263440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034844 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178788 (f1 j).toNat = 1) n)

end

end A155024.P13197591358127263440

/-!
# A155025: Primes p=A000040(n) with nonprime index n such that the concatenation n//p is a composite number.

The programs for A155025, there is no canonical definition to state claims against.
-/

/-! ## A155025.P9357129980124591138

`A000040(A154967(1+n))`
-/

namespace A155025.P9357129980124591138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A154967 (1 + n)).toNat

end

end A155025.P9357129980124591138

/-! ## A155025.P12473097405912998554

`A006093(A154967(n+1))+1`
-/

namespace A155025.P12473097405912998554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A154967 (n + 1)).toNat + 1

end

end A155025.P12473097405912998554

/-! ## A155025.P4721091930257168524

`A008578(A154967(1+n)+1)`
-/

namespace A155025.P4721091930257168524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A154967 (1 + n) + 1).toNat

end

end A155025.P4721091930257168524

/-! ## A155025.P13620444335777777571

`A073846(2*A154967(n+1))`
-/

namespace A155025.P13620444335777777571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * A154967 (n + 1)).toNat

end

end A155025.P13620444335777777571

/-! ## A155025.P6042004705230774003

`A236676(A154967(n+1))`
-/

namespace A155025.P6042004705230774003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236676 (A154967 (n + 1)).toNat

end

end A155025.P6042004705230774003

/-!
# A155026: Primes with odd smallest digit.

The programs for A155026, there is no canonical definition to state claims against.
-/

/-! ## A155026.P12019344038536454588

`∪[A106101(n+1), A155034(n+1)]`
-/

namespace A155026.P12019344038536454588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106101 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A155026.P12019344038536454588

/-! ## A155026.P2606887403673719726

`p?[n*A004186(n)%2]`
-/

namespace A155026.P2606887403673719726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.tmod (A004186 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155026.P2606887403673719726

/-! ## A155026.P11749187480129255879

`p?[n*A054054(n)%2]`
-/

namespace A155026.P11749187480129255879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.tmod (A054054 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155026.P11749187480129255879

/-! ## A155026.P4806589200733425279

`p?[n*A244112(n)%2]`
-/

namespace A155026.P4806589200733425279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.tmod (A244112 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155026.P4806589200733425279

/-! ## A155026.P7872234221457899113

`p?[n^(val(A348783(n), 5)%2)]`
-/

namespace A155026.P7872234221457899113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (SequenceMachineLib.valuation (A348783 n).toNat 5 % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A155026.P7872234221457899113

/-! ## A155026.P14169295326106763831

`p?[n*A000035(A004186(n))]`
-/

namespace A155026.P14169295326106763831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000035 (A004186 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155026.P14169295326106763831

/-! ## A155026.P15390597303228975468

`p?[n*A000035(A227362(n))]`
-/

namespace A155026.P15390597303228975468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000035 (A227362 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155026.P15390597303228975468

/-! ## A155026.P17122712866683176535

`p?[n+1-A019427(A004186(n)+1)]`
-/

namespace A155026.P17122712866683176535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A019427 (A004186 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155026.P17122712866683176535

/-! ## A155026.P1164814947992598927

`p?[(n+1)*A001511(A004186(n+1))]`
-/

namespace A155026.P1164814947992598927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A001511 (A004186 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155026.P1164814947992598927

/-!
# A155027: A154579(n+2)+A154579(n).

The programs for A155027, there is no canonical definition to state claims against.
-/

/-! ## A155027.P17277712428874424356

`A154579(n+3)+A154579(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A155027.P17277712428874424356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154579 (n + 3) + A154579 (n + 1)

end

end A155027.P17277712428874424356

/-!
# A155028: Primes p such that p^3 + 2*p^2 + p + 1 is also prime.

The programs for A155028, there is no canonical definition to state claims against.
-/

/-! ## A155028.P2862789100603766430

`p?[A154686(n+1)]`
-/

namespace A155028.P2862789100603766430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155028.P2862789100603766430

/-! ## A155028.P12908902310618172386

`p?[A111501(n+1)-1]`
-/

namespace A155028.P12908902310618172386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111501 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155028.P12908902310618172386

/-! ## A155028.P930279685946927177

`p?[floor(root(A162292(n+1), 3))]`
-/

namespace A155028.P930279685946927177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A162292 (n + 1) : ℝ) ^ (1 / (3 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155028.P930279685946927177

/-! ## A155028.P12439194944985777667

`record[A006530(A154686(n+2))]`
-/

namespace A155028.P12439194944985777667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A154686 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155028.P12439194944985777667

/-! ## A155028.P17219260618030697637

`record[A020639(A154686(n+3))]`
-/

namespace A155028.P17219260618030697637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A154686 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155028.P17219260618030697637

/-! ## A155028.P10122891790526870587

`filter[A154686(n+1), A010051(#)]`
-/

namespace A155028.P10122891790526870587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A155028.P10122891790526870587

/-! ## A155028.P7645053022247637739

`record[A020639(A111501(n+2)-1)]`
-/

namespace A155028.P7645053022247637739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A111501 (n + 2) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155028.P7645053022247637739

/-! ## A155028.P17144462525681727382

`∩[A000040(n+1), A154686(n+1)]`
-/

namespace A155028.P17144462525681727382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P17144462525681727382

/-! ## A155028.P58260842951482099

`∩[A040159(n+1), A154686(n+1)]`
-/

namespace A155028.P58260842951482099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040159 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P58260842951482099

/-! ## A155028.P785343328180492490

`∩[A040161(n+1), A154686(n+1)]`
-/

namespace A155028.P785343328180492490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040161 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P785343328180492490

/-! ## A155028.P891840584120333341

`∩[A040165(n+1), A154686(n+1)]`
-/

namespace A155028.P891840584120333341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040165 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P891840584120333341

/-! ## A155028.P10473663074233507599

`∩[A040169(n+1), A154686(n+1)]`
-/

namespace A155028.P10473663074233507599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040169 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P10473663074233507599

/-! ## A155028.P5431843743102216672

`∩[A040171(n+1), A154686(n+1)]`
-/

namespace A155028.P5431843743102216672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040171 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P5431843743102216672

/-! ## A155028.P10524774703963372836

`∩[A040177(n+1), A154686(n+1)]`
-/

namespace A155028.P10524774703963372836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040177 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P10524774703963372836

/-! ## A155028.P10236851075685090050

`∩[A040179(n+1), A154686(n+1)]`
-/

namespace A155028.P10236851075685090050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P10236851075685090050

/-! ## A155028.P2957395553791093077

`∩[A040184(n+1), A154686(n+1)]`
-/

namespace A155028.P2957395553791093077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040184 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P2957395553791093077

/-! ## A155028.P769683638436888862

`∩[A040970(n+1), A154686(n+1)]`
-/

namespace A155028.P769683638436888862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040970 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P769683638436888862

/-! ## A155028.P6400598565846081131

`∩[A040972(n+1), A154686(n+1)]`
-/

namespace A155028.P6400598565846081131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P6400598565846081131

/-! ## A155028.P2653418722209305833

`∩[A040974(n+1), A154686(n+1)]`
-/

namespace A155028.P2653418722209305833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P2653418722209305833

/-! ## A155028.P7754610191819589153

`∩[A040978(n+1), A154686(n+1)]`
-/

namespace A155028.P7754610191819589153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040978 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154686 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155028.P7754610191819589153

/-!
# A155029: Complement to A051731 with the identity matrix A023531 included.

The programs for A155029, the canonical program `A155029.P2756683645473427934` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155029 has offset 1).

The definition of A155029 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 465 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155029.P9687880306223283160

`abs(A155031(1+n))`
-/

namespace A155029.P9687880306223283160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155031 (1 + n)|

end

end A155029.P9687880306223283160

namespace A155029

/-- `abs(A155031(1+n))` -/
def P9687880306223283160.Spec : Prop :=
  ∀ n, P9687880306223283160.a n = A155029 (n + 1)

end A155029

/-! ## A155029.P3427217321623595472

`A155031(n+1)²`
-/

namespace A155029.P3427217321623595472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155031 (n + 1) ^ 2

end

end A155029.P3427217321623595472

namespace A155029

/-- `A155031(n+1)²` -/
def P3427217321623595472.Spec : Prop :=
  ∀ n, P3427217321623595472.a n = A155029 (n + 1)

end A155029

/-! ## A155029.P2756683645473427934

`2-A114002(n)!`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A155029

/-- `2-A114002(n)!` -/
def P2756683645473427934.Spec : Prop :=
  ∀ n, P2756683645473427934.a n = A155029 (n + 1)

theorem P2756683645473427934.correct : P2756683645473427934.Spec := by
  intro n
  simp only [A155029, Nat.add_sub_cancel]

end A155029

/-! ## A155029.P11349608098813962226

`char[lt[A127168(n), 2]]`
-/

namespace A155029.P11349608098813962226
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127168 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A155029.P11349608098813962226

namespace A155029

/-- `char[lt[A127168(n), 2]]` -/
def P11349608098813962226.Spec : Prop :=
  ∀ n, (P11349608098813962226.a n : ℤ) = A155029 (n + 1)

end A155029

/-! ## A155029.P6363616831371128231

`1-A175992(1+n)`
-/

namespace A155029.P6363616831371128231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A175992 (1 + n)

end

end A155029.P6363616831371128231

namespace A155029

/-- `1-A175992(1+n)` -/
def P6363616831371128231.Spec : Prop :=
  ∀ n, P6363616831371128231.a n = A155029 (n + 1)

end A155029

/-! ## A155029.P8994362827688607521

`xor(1, A175992(n+1))`
-/

namespace A155029.P8994362827688607521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A175992 (n + 1))

end

end A155029.P8994362827688607521

namespace A155029

/-- `xor(1, A175992(n+1))` -/
def P8994362827688607521.Spec : Prop :=
  ∀ n, P8994362827688607521.a n = A155029 (n + 1)

end A155029

/-! ## A155029.P9032600996317249395

`C(2, A167990(n+1)²)`
-/

namespace A155029.P9032600996317249395
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A167990 (n + 1) ^ 2).toNat

end

end A155029.P9032600996317249395

namespace A155029

/-- `C(2, A167990(n+1)²)` -/
def P9032600996317249395.Spec : Prop :=
  ∀ n, (P9032600996317249395.a n : ℤ) = A155029 (n + 1)

end A155029

/-! ## A155029.P16813530349582511059

`A126988(n+1)!%2`
-/

namespace A155029.P16813530349582511059
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A126988 (n + 1)).toNat % 2

end

end A155029.P16813530349582511059

namespace A155029

/-- `A126988(n+1)!%2` -/
def P16813530349582511059.Spec : Prop :=
  ∀ n, (P16813530349582511059.a n : ℤ) = A155029 (n + 1)

end A155029

/-! ## A155029.P3633424879288371596

`and(1, A127170(n+1)!)`
-/

namespace A155029.P3633424879288371596
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (Nat.factorial (A127170 (n + 1)).toNat)

end

end A155029.P3633424879288371596

namespace A155029

/-- `and(1, A127170(n+1)!)` -/
def P3633424879288371596.Spec : Prop :=
  ∀ n, (P3633424879288371596.a n : ℤ) = A155029 (n + 1)

end A155029

/-! ## A155029.P1552187431461321682

`char[n-A127093(n+1)]`
-/

namespace A155029.P1552187431461321682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A127093 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A155029.P1552187431461321682

namespace A155029

/-- `char[n-A127093(n+1)]` -/
def P1552187431461321682.Spec : Prop :=
  ∀ n, (P1552187431461321682.a n : ℤ) = A155029 (n + 1)

end A155029

/-! ## A155029.P13698990250582040001

`char[n-A129234(n+1)]`
-/

namespace A155029.P13698990250582040001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A129234 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A155029.P13698990250582040001

namespace A155029

/-- `char[n-A129234(n+1)]` -/
def P13698990250582040001.Spec : Prop :=
  ∀ n, (P13698990250582040001.a n : ℤ) = A155029 (n + 1)

end A155029

/-! ## A155029.P18292997366973278705

`char[n-A176891(n+1)]`
-/

namespace A155029.P18292997366973278705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A176891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A155029.P18292997366973278705

namespace A155029

/-- `char[n-A176891(n+1)]` -/
def P18292997366973278705.Spec : Prop :=
  ∀ n, (P18292997366973278705.a n : ℤ) = A155029 (n + 1)

end A155029

/-! ## A155029.P5968537195685392958

`char[n-A176079(n+2)]`
-/

namespace A155029.P5968537195685392958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A176079 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A155029.P5968537195685392958

namespace A155029

/-- `char[n-A176079(n+2)]` -/
def P5968537195685392958.Spec : Prop :=
  ∀ n, (P5968537195685392958.a n : ℤ) = A155029 (n + 1)

end A155029

/-! ## A155029.P3370462321931441724

`C(2, 2*A129559(n+1))`
-/

namespace A155029.P3370462321931441724
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (2 * A129559 (n + 1)).toNat

end

end A155029.P3370462321931441724

namespace A155029

/-- `C(2, 2*A129559(n+1))` -/
def P3370462321931441724.Spec : Prop :=
  ∀ n, (P3370462321931441724.a n : ℤ) = A155029 (n + 1)

end A155029

/-! ## A155029.P12193531220481667323

`(1-A176890(n+1))^n`
-/

namespace A155029.P12193531220481667323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A176890 (n + 1)) ^ n

end

end A155029.P12193531220481667323

namespace A155029

/-- `(1-A176890(n+1))^n` -/
def P12193531220481667323.Spec : Prop :=
  ∀ n, P12193531220481667323.a n = A155029 (n + 1)

end A155029

/-! ## A155029.P5283804480792362290

`1-floor(atan(A141680(n+1)))`
-/

namespace A155029.P5283804480792362290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ⌊Real.arctan (A141680 (n + 1) : ℝ)⌋

end

end A155029.P5283804480792362290

namespace A155029

/-- `1-floor(atan(A141680(n+1)))` -/
def P5283804480792362290.Spec : Prop :=
  ∀ n, P5283804480792362290.a n = A155029 (n + 1)

end A155029

/-! ## A155029.P3107347360109314267

`ceil(acot(Δ[A127057(n+1)]+1))`
-/

namespace A155029.P3107347360109314267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127057 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (f1 (n + 1) - f1 n + 1 : ℝ)⌉

end

end A155029.P3107347360109314267

namespace A155029

/-- `ceil(acot(Δ[A127057(n+1)]+1))` -/
def P3107347360109314267.Spec : Prop :=
  ∀ n, P3107347360109314267.a n = A155029 (n + 1)

end A155029

/-! ## A155029.P17705080327528795769

`A004530(A127168(n))`
-/

namespace A155029.P17705080327528795769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004530 (A127168 n).toNat

end

end A155029.P17705080327528795769

namespace A155029

/-- `A004530(A127168(n))` -/
def P17705080327528795769.Spec : Prop :=
  ∀ n, P17705080327528795769.a n = A155029 (n + 1)

end A155029

/-! ## A155029.P16899039267130884229

`A036987(A129559(n+1))`
-/

namespace A155029.P16899039267130884229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A129559 (n + 1)).toNat

end

end A155029.P16899039267130884229

namespace A155029

/-- `A036987(A129559(n+1))` -/
def P16899039267130884229.Spec : Prop :=
  ∀ n, P16899039267130884229.a n = A155029 (n + 1)

end A155029

/-! ## A155029.P9730827308367944082

`A143197(A286249(n+1))`
-/

namespace A155029.P9730827308367944082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143197 (A286249 (n + 1)).toNat

end

end A155029.P9730827308367944082

namespace A155029

/-- `A143197(A286249(n+1))` -/
def P9730827308367944082.Spec : Prop :=
  ∀ n, P9730827308367944082.a n = A155029 (n + 1)

end A155029

/-!
# A155030: Primes p=A000040(n) with prime index n such that the concatenation n//p is a composite number.

The programs for A155030, there is no canonical definition to state claims against.
-/

/-! ## A155030.P10192916765310346106

`A000040(A154966(n+1))`
-/

namespace A155030.P10192916765310346106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A154966 (n + 1)).toNat

end

end A155030.P10192916765310346106

/-! ## A155030.P11633825635629548410

`A008578(A154966(n+1)+1)`
-/

namespace A155030.P11633825635629548410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A154966 (n + 1) + 1).toNat

end

end A155030.P11633825635629548410

/-! ## A155030.P10708613222151740796

`A046022(A154966(n+1)+2)`
-/

namespace A155030.P10708613222151740796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (A154966 (n + 1) + 2).toNat

end

end A155030.P10708613222151740796

/-! ## A155030.P16393653837291239057

`A073846(2*A154966(n+1))`
-/

namespace A155030.P16393653837291239057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * A154966 (n + 1)).toNat

end

end A155030.P16393653837291239057

/-! ## A155030.P3535804809920850807

`∩[A216775(n+1), A368101(n+1)]`
-/

namespace A155030.P3535804809920850807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216775 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368101 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155030.P3535804809920850807

/-!
# A155031: Triangle T(n, k) = 0 if n==0 (mod k) otherwise -1 with T(n, n) = 1 and T(n, 0) = 0, read by rows.

The programs for A155031, the canonical program `A155031.P15784283501605603899` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155031 has offset 1).

The definition of A155031 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A154990, A155029, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A155031.P15784283501605603899

`A154990(C(row(n)+1, 2)+col(n)+1)*A155029(C(row(n)+1, 2)+col(n)+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A155031

/-- `A154990(C(row(n)+1, 2)+col(n)+1)*A155029(C(row(n)+1, 2)+col(n)+1)` -/
def P15784283501605603899.Spec : Prop :=
  ∀ n, P15784283501605603899.a n = A155031 (n + 1)

theorem P15784283501605603899.correct : P15784283501605603899.Spec := by
  intro n
  simp only [A155031, Nat.add_sub_cancel]

end A155031

/-! ## A155031.P5295119167090569223

`floor(acot(A114002(n)-1))`
-/

namespace A155031.P5295119167090569223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A114002 n - 1 : ℝ)⌋

end

end A155031.P5295119167090569223

namespace A155031

/-- `floor(acot(A114002(n)-1))` -/
def P5295119167090569223.Spec : Prop :=
  ∀ n, P5295119167090569223.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P13252365828079629493

`floor(acot(A127168(n)-1))`
-/

namespace A155031.P13252365828079629493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A127168 n - 1 : ℝ)⌋

end

end A155031.P13252365828079629493

namespace A155031

/-- `floor(acot(A127168(n)-1))` -/
def P13252365828079629493.Spec : Prop :=
  ∀ n, P13252365828079629493.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P7076932589544185922

`floor(acot(A126988(n+1)-1))`
-/

namespace A155031.P7076932589544185922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A126988 (n + 1) - 1 : ℝ)⌋

end

end A155031.P7076932589544185922

namespace A155031

/-- `floor(acot(A126988(n+1)-1))` -/
def P7076932589544185922.Spec : Prop :=
  ∀ n, P7076932589544185922.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P16670872978359310353

`A051731(n+1)-(1-Δ[row(n)])`
-/

namespace A155031.P16670872978359310353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) - (1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))

end

end A155031.P16670872978359310353

namespace A155031

/-- `A051731(n+1)-(1-Δ[row(n)])` -/
def P16670872978359310353.Spec : Prop :=
  ∀ n, P16670872978359310353.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P15683992014674606775

`floor(1/(2*A127170(1+n)-1))`
-/

namespace A155031.P15683992014674606775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (2 * A127170 (1 + n) - 1 : ℚ)⌋

end

end A155031.P15683992014674606775

namespace A155031

/-- `floor(1/(2*A127170(1+n)-1))` -/
def P15683992014674606775.Spec : Prop :=
  ∀ n, P15683992014674606775.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P137735386744360381

`round(1/(2*A127170(n+1)-1))`
-/

namespace A155031.P137735386744360381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (2 * A127170 (n + 1) - 1 : ℚ))

end

end A155031.P137735386744360381

namespace A155031

/-- `round(1/(2*A127170(n+1)-1))` -/
def P137735386744360381.Spec : Prop :=
  ∀ n, P137735386744360381.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P2515126788940315301

`A051731(n+1)-A023532(n)`
-/

namespace A155031.P2515126788940315301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) - A023532 n

end

end A155031.P2515126788940315301

namespace A155031

/-- `A051731(n+1)-A023532(n)` -/
def P2515126788940315301.Spec : Prop :=
  ∀ n, P2515126788940315301.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P17817635720882455542

`A294619(2*A126988(n+1))-1`
-/

namespace A155031.P17817635720882455542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294619 (2 * A126988 (n + 1)).toNat - 1

end

end A155031.P17817635720882455542

namespace A155031

/-- `A294619(2*A126988(n+1))-1` -/
def P17817635720882455542.Spec : Prop :=
  ∀ n, P17817635720882455542.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P4000812249296450307

`Δ[A003056(n)]-A000007(A126988(n+1))`
-/

namespace A155031.P4000812249296450307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000007 (A126988 (n + 1)).toNat

end

end A155031.P4000812249296450307

namespace A155031

/-- `Δ[A003056(n)]-A000007(A126988(n+1))` -/
def P4000812249296450307.Spec : Prop :=
  ∀ n, P4000812249296450307.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P15271666566073975401

`A000007(A049828(n+1))+A023531(n)-1`
-/

namespace A155031.P15271666566073975401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A049828 (n + 1)).toNat + (A023531 n - 1)

end

end A155031.P15271666566073975401

namespace A155031

/-- `A000007(A049828(n+1))+A023531(n)-1` -/
def P15271666566073975401.Spec : Prop :=
  ∀ n, P15271666566073975401.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P17959263022447289594

`A051731(n+1)-A191907(n+1)/A177121(n+1)`
-/

namespace A155031.P17959263022447289594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051731 (n + 1) : ℚ) - (A191907 (n + 1) : ℚ) / (A177121 (n + 1) : ℚ)

end

end A155031.P17959263022447289594

namespace A155031

/-- `A051731(n+1)-A191907(n+1)/A177121(n+1)` -/
def P17959263022447289594.Spec : Prop :=
  ∀ n, P17959263022447289594.a n = (A155031 (n + 1) : ℚ)

end A155031

/-! ## A155031.P2347707069553210368

`Δ[A002024(n+1)]+A051731(n+1)-1`
-/

namespace A155031.P2347707069553210368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (A051731 (n + 1) - 1)

end

end A155031.P2347707069553210368

namespace A155031

/-- `Δ[A002024(n+1)]+A051731(n+1)-1` -/
def P2347707069553210368.Spec : Prop :=
  ∀ n, P2347707069553210368.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P1857382819889403441

`Δ[A014132(n+1)]+A051731(n+1)-2`
-/

namespace A155031.P1857382819889403441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014132 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (A051731 (n + 1) - 2)

end

end A155031.P1857382819889403441

namespace A155031

/-- `Δ[A014132(n+1)]+A051731(n+1)-2` -/
def P1857382819889403441.Spec : Prop :=
  ∀ n, P1857382819889403441.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P9401015854237875957

`A126965(A126988(n+1))%3`
-/

namespace A155031.P9401015854237875957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A126965 (A126988 (n + 1)).toNat) 3

end

end A155031.P9401015854237875957

namespace A155031

/-- `A126965(A126988(n+1))%3` -/
def P9401015854237875957.Spec : Prop :=
  ∀ n, P9401015854237875957.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P18021158397097340585

`A154990(n+1)*A155029(n+1)`
-/

namespace A155031.P18021158397097340585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154990 (n + 1) * A155029 (n + 1)

end

end A155031.P18021158397097340585

namespace A155031

/-- `A154990(n+1)*A155029(n+1)` -/
def P18021158397097340585.Spec : Prop :=
  ∀ n, P18021158397097340585.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P9377874268607093020

`2*A023531(n)-A155029(n+1)`
-/

namespace A155031.P9377874268607093020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023531 n - A155029 (n + 1)

end

end A155031.P9377874268607093020

namespace A155031

/-- `2*A023531(n)-A155029(n+1)` -/
def P9377874268607093020.Spec : Prop :=
  ∀ n, P9377874268607093020.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P10917363228542494522

`A073423(n+1)+A073423(n+1)-A155029(n+1)`
-/

namespace A155031.P10917363228542494522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073423 (n + 1) + A073423 (n + 1) - A155029 (n + 1)

end

end A155031.P10917363228542494522

namespace A155031

/-- `A073423(n+1)+A073423(n+1)-A155029(n+1)` -/
def P10917363228542494522.Spec : Prop :=
  ∀ n, P10917363228542494522.a n = A155031 (n + 1)

end A155031

/-! ## A155031.P16797933169403923139

`A192174(A181117(n+1))`
-/

namespace A155031.P16797933169403923139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192174 (A181117 (n + 1)).toNat

end

end A155031.P16797933169403923139

namespace A155031

/-- `A192174(A181117(n+1))` -/
def P16797933169403923139.Spec : Prop :=
  ∀ n, P16797933169403923139.a n = A155031 (n + 1)

end A155031

/-!
# A155032: Primes p such that both pi(p) and the concatenation of pi(p) and p are prime, where pi is the prime counting function.

The programs for A155032, there is no canonical definition to state claims against.
-/

/-! ## A155032.P1965546053301060968

`A120426(A154963(n+1))`
-/

namespace A155032.P1965546053301060968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120426 (A154963 (n + 1)).toNat

end

end A155032.P1965546053301060968

/-! ## A155032.P8896796986186905452

`A000040(A154963(1+n))`
-/

namespace A155032.P8896796986186905452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A154963 (1 + n)).toNat

end

end A155032.P8896796986186905452

/-! ## A155032.P14423265336580595204

`A008578(A154963(1+n)+1)`
-/

namespace A155032.P14423265336580595204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A154963 (1 + n) + 1).toNat

end

end A155032.P14423265336580595204

/-! ## A155032.P4244952154462077639

`A182986(A154963(n+1)+1)`
-/

namespace A155032.P4244952154462077639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A154963 (n + 1) + 1).toNat

end

end A155032.P4244952154462077639

/-! ## A155032.P7185915664506276502

`A065091(A154963(n+1)-1)`
-/

namespace A155032.P7185915664506276502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A154963 (n + 1) - 1).toNat

end

end A155032.P7185915664506276502

/-! ## A155032.P14270193613027473145

`∑{d}[A154963(n+1), A006093(#)]`
-/

namespace A155032.P14270193613027473145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154963 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A006093 d

end

end A155032.P14270193613027473145

/-! ## A155032.P11822086869731331346

`∩[A006450(n+1), A166283(n+1)]`
-/

namespace A155032.P11822086869731331346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166283 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155032.P11822086869731331346

/-! ## A155032.P1223742077385312081

`∩[A048989(n+1), A166283(n+1)]`
-/

namespace A155032.P1223742077385312081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166283 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155032.P1223742077385312081

/-! ## A155032.P11726565602583211810

`∩[A076610(n+1), A166283(n+1)]`
-/

namespace A155032.P11726565602583211810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166283 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155032.P11726565602583211810

/-! ## A155032.P2617901271266755504

`∩[A166283(n+1), A175247(n+1)]`
-/

namespace A155032.P2617901271266755504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166283 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175247 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155032.P2617901271266755504

/-!
# A155033: Matrix inverse of A155031.

The programs for A155033, there is no canonical definition to state claims against.
-/

/-! ## A155033.P12558032063468385487

`abs(A152568(n))-A155039(n+1)`
-/

namespace A155033.P12558032063468385487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A152568 n| - A155039 (n + 1)

end

end A155033.P12558032063468385487

/-! ## A155033.P8605941494491146294

`Δ[A089633(n)]-A155039(n+1)`
-/

namespace A155033.P8605941494491146294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089633 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A155039 (n + 1)

end

end A155033.P8605941494491146294

/-! ## A155033.P8101914563111382007

`A155038(n+1)-A155039(n+1)`
-/

namespace A155033.P8101914563111382007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155038 (n + 1) - A155039 (n + 1)

end

end A155033.P8101914563111382007

/-! ## A155033.P9196756440676019650

`sqrt(abs(A152571(n)))-A155039(n+1)`
-/

namespace A155033.P9196756440676019650
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (|A152571 n| : ℝ) - (A155039 (n + 1) : ℝ)

end

end A155033.P9196756440676019650

/-! ## A155033.P13629478963177157108

`ceil(A130321(n)/2)-A155039(n+1)`
-/

namespace A155033.P13629478963177157108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A130321 n : ℚ) / 2⌉ - A155039 (n + 1)

end

end A155033.P13629478963177157108

/-! ## A155033.P1925403567444473788

`ceil(A130330(n)/4)-A155039(n+1)`
-/

namespace A155033.P1925403567444473788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A130330 n : ℚ) / 4⌉ - A155039 (n + 1)

end

end A155033.P1925403567444473788

/-! ## A155033.P15356286699447085598

`ceil(2^(A025581(n)-1))-A155039(n+1)`
-/

namespace A155033.P15356286699447085598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ (A025581 n - 1 : ℤ)⌉ - A155039 (n + 1)

end

end A155033.P15356286699447085598

/-! ## A155033.P5510208117475183948

`A011782(A025581(n))-A155039(n+1)`
-/

namespace A155033.P5510208117475183948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A025581 n).toNat - A155039 (n + 1)

end

end A155033.P5510208117475183948

/-! ## A155033.P9378630063106765440

`A155038(n+1)+A154990(n+1)*A155039(n+1)`
-/

namespace A155033.P9378630063106765440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155038 (n + 1) + A154990 (n + 1) * A155039 (n + 1)

end

end A155033.P9378630063106765440

/-! ## A155033.P11223509040998244127

`A057728(n+2)-A155039(n+1)`
-/

namespace A155033.P11223509040998244127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057728 (n + 2) - A155039 (n + 1)

end

end A155033.P11223509040998244127

/-! ## A155033.P1522930730372163368

`A057728(n+2)+A154990(n+1)*A155039(n+1)`
-/

namespace A155033.P1522930730372163368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057728 (n + 2) + A154990 (n + 1) * A155039 (n + 1)

end

end A155033.P1522930730372163368

/-! ## A155033.P8398159923819167228

`A000010(A130321(n))-A155039(n+1)`
-/

namespace A155033.P8398159923819167228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A130321 n).toNat - A155039 (n + 1)

end

end A155033.P8398159923819167228

/-!
# A155034: Primes with smallest digit odd and prime (i.e., 3, 5 or 7).

The programs for A155034, there is no canonical definition to state claims against.
-/

/-! ## A155034.P13437701080213399369

`∩[A038603(n+1), A155026(n+1)]`
-/

namespace A155034.P13437701080213399369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038603 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155026 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155034.P13437701080213399369

/-! ## A155034.P17450965424796194347

`∩[A106115(n+1), A155026(n+1)]`
-/

namespace A155034.P17450965424796194347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106115 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155026 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155034.P17450965424796194347

/-! ## A155034.P5650443317654515276

`∩[A106116(n+1), A155026(n+1)]`
-/

namespace A155034.P5650443317654515276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155026 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155034.P5650443317654515276

/-! ## A155034.P2409420948911662157

`∩[A132080(n+1), A155026(n+1)]`
-/

namespace A155034.P2409420948911662157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132080 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155026 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155034.P2409420948911662157

/-! ## A155034.P15503165221739610178

`∩[A155026(n+1), A307636(n+1)]`
-/

namespace A155034.P15503165221739610178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155026 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307636 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155034.P15503165221739610178

/-! ## A155034.P10897714201759837323

`∩[A155026(n+1), A386328(n+1)]`
-/

namespace A155034.P10897714201759837323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155026 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155034.P10897714201759837323

/-! ## A155034.P8958955651960652409

`∩[A155026(n+1), A383749(n+1)]`
-/

namespace A155034.P8958955651960652409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155026 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383749 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155034.P8958955651960652409

/-! ## A155034.P16663225423705754739

`∩[A037351(n+1), A155026(n+1)]`
-/

namespace A155034.P16663225423705754739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037351 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155026 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155034.P16663225423705754739

/-! ## A155034.P10769176386611924670

`∩[A037344(n+1), A155026(n+1)]`
-/

namespace A155034.P10769176386611924670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155026 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155034.P10769176386611924670

/-! ## A155034.P12544887237938627006

`∩[A155026(n+1), A387032(n+1)]`
-/

namespace A155034.P12544887237938627006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155026 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387032 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155034.P12544887237938627006

/-! ## A155034.P8193889428734771916

`∩[A039112(n+1), A155026(n+1)]`
-/

namespace A155034.P8193889428734771916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039112 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155026 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155034.P8193889428734771916

/-! ## A155034.P13517811584361081326

`∩[A052383(n+1), A155026(n+1)]`
-/

namespace A155034.P13517811584361081326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155026 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155034.P13517811584361081326

/-!
# A155036: Primes p = prime(c) with index c a composite such that the concatenation c//p is a prime.

The programs for A155036, there is no canonical definition to state claims against.
-/

/-! ## A155036.P16166404349586100262

`A000040(A154965(1+n))`
-/

namespace A155036.P16166404349586100262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A154965 (1 + n)).toNat

end

end A155036.P16166404349586100262

/-! ## A155036.P571045815635760908

`A008578(A154965(1+n)+1)`
-/

namespace A155036.P571045815635760908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A154965 (1 + n) + 1).toNat

end

end A155036.P571045815635760908

/-! ## A155036.P13542887814781363878

`A175787(A154965(n+1)+1)`
-/

namespace A155036.P13542887814781363878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (A154965 (n + 1) + 1).toNat

end

end A155036.P13542887814781363878

/-! ## A155036.P13768217827785753236

`A182986(A154965(1+n)+1)`
-/

namespace A155036.P13768217827785753236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A154965 (1 + n) + 1).toNat

end

end A155036.P13768217827785753236

/-! ## A155036.P10713426088134571267

`A045344(A154965(n+1)-1)`
-/

namespace A155036.P10713426088134571267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A154965 (n + 1) - 1).toNat

end

end A155036.P10713426088134571267

/-! ## A155036.P6148065368272862317

`A065091(A154965(n+1)-1)`
-/

namespace A155036.P6148065368272862317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A154965 (n + 1) - 1).toNat

end

end A155036.P6148065368272862317

/-! ## A155036.P4153325053998917817

`A073846(2*A154965(n+1))`
-/

namespace A155036.P4153325053998917817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * A154965 (n + 1)).toNat

end

end A155036.P4153325053998917817

/-! ## A155036.P6574072906351571379

`∑{d}[A154965(n+1), A007444(#)]`
-/

namespace A155036.P6574072906351571379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154965 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007444 d

end

end A155036.P6574072906351571379

/-! ## A155036.P3094060545127224471

`∩[A007821(n+1), A166283(n+1)]`
-/

namespace A155036.P3094060545127224471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007821 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166283 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155036.P3094060545127224471

/-! ## A155036.P13987108532069730570

`∩[A088982(n+1), A166283(n+1)]`
-/

namespace A155036.P13987108532069730570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088982 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166283 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155036.P13987108532069730570

/-!
# A155037: Numbers n such that n^3+2*n^2+1 is prime.

The programs for A155037, there is no canonical definition to state claims against.
-/

/-! ## A155037.P6481202133740584536

`eq[1, ∑{e}[(n+2)*n²+1, #]]`
-/

namespace A155037.P6481202133740584536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * n ^ 2 + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155037.P6481202133740584536

/-! ## A155037.P14012749914939557592

`floor(p?[(n+2)*n²+1]^(1/3))`
-/

namespace A155037.P14012749914939557592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * n ^ 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)⌋

end

end A155037.P14012749914939557592

/-! ## A155037.P646785188546558287

`eq[2, ∏{e}[n²*(n+2)+1, #+1]]`
-/

namespace A155037.P646785188546558287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (n + 2) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155037.P646785188546558287

/-! ## A155037.P10721418325029509165

`∑[A000005(A032020(3*n)+A014664(n+2))]`
-/

namespace A155037.P10721418325029509165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A032020 (3 * n) + A014664 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155037.P10721418325029509165

/-! ## A155037.P13594480744121144981

`eq[1, A001222(1+(n+2)*n²)]`
-/

namespace A155037.P13594480744121144981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (1 + (n + 2) * n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A155037.P13594480744121144981

/-!
# A155038: Triangle read by rows: T(n,k) is the number of compositions of n with first part k.

The programs for A155038, the canonical program `A155038.P5602771744121250448` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155038 has offset 1).

The definition of A155038 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155038.P5602771744121250448

`A011782(row(n)-col(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A155038

/-- `A011782(row(n)-col(n))` -/
def P5602771744121250448.Spec : Prop :=
  ∀ n, P5602771744121250448.a n = A155038 (n + 1)

theorem P5602771744121250448.correct : P5602771744121250448.Spec := by
  intro n
  simp only [A155038, Nat.add_sub_cancel]

end A155038

/-! ## A155038.P6514655610843990342

`gcd(2*T(n-1,k), T(n-1,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A155038.P6514655610843990342
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.gcd (2 * SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpLeft a n)

end

end A155038.P6514655610843990342

namespace A155038

/-- `gcd(2*T(n-1,k), T(n-1,k-1))` -/
def P6514655610843990342.Spec : Prop :=
  ∀ n, (P6514655610843990342.a n : ℤ) = A155038 (n + 1)

end A155038

/-! ## A155038.P7369700222886985385

`Δ[T(n-1,k-1)+2^row(n)]` with `a(0)=1`
-/

namespace A155038.P7369700222886985385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n + 2 ^ SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A155038.P7369700222886985385

namespace A155038

/-- `Δ[T(n-1,k-1)+2^row(n)]` -/
def P7369700222886985385.Spec : Prop :=
  ∀ n, P7369700222886985385.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P12392063183166439444

`2*T(n-1,k)-Δ[T(n-1,k-1)²]` with `a(0)=1`
-/

namespace A155038.P12392063183166439444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUp a n - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A155038.P12392063183166439444

namespace A155038

/-- `2*T(n-1,k)-Δ[T(n-1,k-1)²]` -/
def P12392063183166439444.Spec : Prop :=
  ∀ n, P12392063183166439444.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P13322412601488152671

`2*T(n-1,k)-Δ[floor(T(n-1,k-1))]` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A155038.P13322412601488152671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUp a n - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A155038.P13322412601488152671

namespace A155038

/-- `2*T(n-1,k)-Δ[floor(T(n-1,k-1))]` -/
def P13322412601488152671.Spec : Prop :=
  ∀ n, P13322412601488152671.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P8073673416626354515

`abs(T(n-1,k)-T(n-1,k-1))+T(n-1,k)` with `a(0)=1, a(1)=1`
-/

namespace A155038.P8073673416626354515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  |SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n| + SequenceMachineLib.triUp a n

end

end A155038.P8073673416626354515

namespace A155038

/-- `abs(T(n-1,k)-T(n-1,k-1))+T(n-1,k)` -/
def P8073673416626354515.Spec : Prop :=
  ∀ n, P8073673416626354515.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P5949464138482078915

`abs(Δ[or(2*T(n-1,k), T(n-1,k-1))])` with `a(0)=1, a(1)=0`
-/

namespace A155038.P5949464138482078915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  Nat.lor (2 * SequenceMachineLib.triUp f1 n) (SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ)|

end

end A155038.P5949464138482078915

namespace A155038

/-- `abs(Δ[or(2*T(n-1,k), T(n-1,k-1))])` -/
def P5949464138482078915.Spec : Prop :=
  ∀ n, P5949464138482078915.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P4822577798651168499

`2*T(n-1,k)-Δ[T(n-1,k-1)^n]` with `a(0)=1`
-/

namespace A155038.P4822577798651168499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n ^ n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUp a n - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A155038.P4822577798651168499

namespace A155038

/-- `2*T(n-1,k)-Δ[T(n-1,k-1)^n]` -/
def P4822577798651168499.Spec : Prop :=
  ∀ n, P4822577798651168499.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P11516272666358651230

`2^(fp[fp[col(n)]]-col(n))`
-/

namespace A155038.P11516272666358651230
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)

end

end A155038.P11516272666358651230

namespace A155038

/-- `2^(fp[fp[col(n)]]-col(n))` -/
def P11516272666358651230.Spec : Prop :=
  ∀ n, P11516272666358651230.a n = (A155038 (n + 1) : ℚ)

end A155038

/-! ## A155038.P638339729329721101

`T(n-1,k-1)+2*(T(n-1,k)-T(n-2,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A155038.P638339729329721101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n + 2 * (SequenceMachineLib.triUp a n - SequenceMachineLib.triUp2Left a n)

end

end A155038.P638339729329721101

namespace A155038

/-- `T(n-1,k-1)+2*(T(n-1,k)-T(n-2,k-1))` -/
def P638339729329721101.Spec : Prop :=
  ∀ n, P638339729329721101.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P2868036387841992614

`T(n-1,k-1)-2*(T(n-2,k-1)-T(n-1,k))` with `a(0)=1, a(1)=1`
-/

namespace A155038.P2868036387841992614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n - 2 * (SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triUp a n)

end

end A155038.P2868036387841992614

namespace A155038

/-- `T(n-1,k-1)-2*(T(n-2,k-1)-T(n-1,k))` -/
def P2868036387841992614.Spec : Prop :=
  ∀ n, P2868036387841992614.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P313082130734193586

`Δ[or(1+a(n-1), T(n-1,k-1))]` with `a(0)=0`
-/

namespace A155038.P313082130734193586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.lor (1 + f1 (n - 1)) (SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A155038.P313082130734193586

namespace A155038

/-- `Δ[or(1+a(n-1), T(n-1,k-1))]` -/
def P313082130734193586.Spec : Prop :=
  ∀ n, P313082130734193586.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P13656203959808030846

`ceil(2^(row(n)-col(n)-1))`
-/

namespace A155038.P13656203959808030846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) - 1 : ℤ)⌉

end

end A155038.P13656203959808030846

namespace A155038

/-- `ceil(2^(row(n)-col(n)-1))` -/
def P13656203959808030846.Spec : Prop :=
  ∀ n, P13656203959808030846.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P5309764522931392030

`round(2^(row(n)-col(n))/2)`
-/

namespace A155038.P5309764522931392030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) / 2)

end

end A155038.P5309764522931392030

namespace A155038

/-- `round(2^(row(n)-col(n))/2)` -/
def P5309764522931392030.Spec : Prop :=
  ∀ n, P5309764522931392030.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P13350303509150353033

`2^(row(n+1)-col(n))/2`
-/

namespace A155038.P13350303509150353033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.triRow (n + 1) : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) / 2

end

end A155038.P13350303509150353033

namespace A155038

/-- `2^(row(n+1)-col(n))/2` -/
def P13350303509150353033.Spec : Prop :=
  ∀ n, P13350303509150353033.a n = (A155038 (n + 1) : ℚ)

end A155038

/-! ## A155038.P2253323832706095255

`max(1, 2^(row(n)-col(n)-1))`
-/

namespace A155038.P2253323832706095255
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  max (1 : ℚ) ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) - 1 : ℤ))

end

end A155038.P2253323832706095255

namespace A155038

/-- `max(1, 2^(row(n)-col(n)-1))` -/
def P2253323832706095255.Spec : Prop :=
  ∀ n, P2253323832706095255.a n = (A155038 (n + 1) : ℚ)

end A155038

/-! ## A155038.P3115894141094884334

`T(n-1,k-1)*T(n-1,k-1)+(2-T(n,k-1))*T(n-1,k)` with `a(0)=1, a(1)=1`
-/

namespace A155038.P3115894141094884334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n * SequenceMachineLib.triUpLeft a n + (2 - SequenceMachineLib.triLeft a n) * SequenceMachineLib.triUp a n

end

end A155038.P3115894141094884334

namespace A155038

/-- `T(n-1,k-1)*T(n-1,k-1)+(2-T(n,k-1))*T(n-1,k)` -/
def P3115894141094884334.Spec : Prop :=
  ∀ n, P3115894141094884334.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P12537615916742547206

`T(n-1,k-1)*T(n-1,k-1)-(T(n,k-1)-2)*T(n-1,k)` with `a(0)=1, a(1)=1`
-/

namespace A155038.P12537615916742547206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triLeft a n - 2) * SequenceMachineLib.triUp a n

end

end A155038.P12537615916742547206

namespace A155038

/-- `T(n-1,k-1)*T(n-1,k-1)-(T(n,k-1)-2)*T(n-1,k)` -/
def P12537615916742547206.Spec : Prop :=
  ∀ n, P12537615916742547206.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P6195126420990026814

`T(n-1,k-1)+(1-T(n-1,k-1))*(2*T(n-1,k)-T(n-1,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A155038.P6195126420990026814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (1 - SequenceMachineLib.triUpLeft a n) * (2 * SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A155038.P6195126420990026814

namespace A155038

/-- `T(n-1,k-1)+(1-T(n-1,k-1))*(2*T(n-1,k)-T(n-1,k-1))` -/
def P6195126420990026814.Spec : Prop :=
  ∀ n, P6195126420990026814.a n = A155038 (n + 1)

end A155038

/-! ## A155038.P16163817574602424734

`T(n-1,k-1)-(1-T(n-1,k-1))*(T(n-1,k-1)-2*T(n-1,k))` with `a(0)=1, a(1)=1`
-/

namespace A155038.P16163817574602424734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (1 - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triUpLeft a n - 2 * SequenceMachineLib.triUp a n)

end

end A155038.P16163817574602424734

namespace A155038

/-- `T(n-1,k-1)-(1-T(n-1,k-1))*(T(n-1,k-1)-2*T(n-1,k))` -/
def P16163817574602424734.Spec : Prop :=
  ∀ n, P16163817574602424734.a n = A155038 (n + 1)

end A155038

/-!
# A155039: A155038-A155033.

The programs for A155039, there is no canonical definition to state claims against.
-/

/-! ## A155039.P15138811648290424923

`abs(A155033(1+n)+A152568(n))`
-/

namespace A155039.P15138811648290424923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155033 (1 + n) + A152568 n|

end

end A155039.P15138811648290424923

/-! ## A155039.P16757860955701453517

`Δ[A089633(n)]-A155033(n+1)`
-/

namespace A155039.P16757860955701453517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089633 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A155033 (n + 1)

end

end A155039.P16757860955701453517

/-! ## A155039.P5407988089060772066

`A155038(1+n)-A155033(n+1)`
-/

namespace A155039.P5407988089060772066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155038 (1 + n) - A155033 (n + 1)

end

end A155039.P5407988089060772066

/-! ## A155039.P14104818539124868727

`sqrt(abs(A152571(n)))-A155033(n+1)`
-/

namespace A155039.P14104818539124868727
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (|A152571 n| : ℝ) - (A155033 (n + 1) : ℝ)

end

end A155039.P14104818539124868727

/-! ## A155039.P7908072657538159406

`ceil(A130321(n)/2)-A155033(n+1)`
-/

namespace A155039.P7908072657538159406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A130321 n : ℚ) / 2⌉ - A155033 (n + 1)

end

end A155039.P7908072657538159406

/-! ## A155039.P15371302365864515187

`ceil(A130330(n)/4)-A155033(n+1)`
-/

namespace A155039.P15371302365864515187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A130330 n : ℚ) / 4⌉ - A155033 (n + 1)

end

end A155039.P15371302365864515187

/-! ## A155039.P8588618328095006038

`ceil(2^(A025581(n)-1))-A155033(n+1)`
-/

namespace A155039.P8588618328095006038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ (A025581 n - 1 : ℤ)⌉ - A155033 (n + 1)

end

end A155039.P8588618328095006038

/-! ## A155039.P12146063892971723277

`A011782(A025581(n))-A155033(n+1)`
-/

namespace A155039.P12146063892971723277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A025581 n).toNat - A155033 (n + 1)

end

end A155039.P12146063892971723277

/-! ## A155039.P9508277032332631912

`A057728(n+2)-A155033(n+1)`
-/

namespace A155039.P9508277032332631912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057728 (n + 2) - A155033 (n + 1)

end

end A155039.P9508277032332631912

/-! ## A155039.P10158559815611467240

`A000010(A130321(n))-A155033(n+1)`
-/

namespace A155039.P10158559815611467240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A130321 n).toNat - A155033 (n + 1)

end

end A155039.P10158559815611467240

/-!
# A155040: A symmetric (1,-1)-triangle.

The programs for A155040, there is no canonical definition to state claims against.
-/

/-! ## A155040.P5426986442915298550

`or(1, -T(n-2,k-1))` with `a(0)=1`
-/

namespace A155040.P5426986442915298550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 1 (-SequenceMachineLib.triUp2Left a n)

end

end A155040.P5426986442915298550

/-! ## A155040.P12190555739767612736

`Δ[-T(n-1,k)]²-T(n-2,k-1)` with `a(0)=1`
-/

namespace A155040.P12190555739767612736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  -SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (n + 1) - f1 n) ^ 2 - SequenceMachineLib.triUp2Left a n

end

end A155040.P12190555739767612736

/-! ## A155040.P1116898834821377278

`(-1)^col(T(n-2,k-1)+1)` with `a(0)=1`
-/

namespace A155040.P1116898834821377278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (-1) ^ SequenceMachineLib.triCol (SequenceMachineLib.triUp2Left a n + 1).toNat

end

end A155040.P1116898834821377278

/-! ## A155040.P11029866345731289271

`(1-2*T(n-2,k-1))%2` with `a(0)=1`
-/

namespace A155040.P11029866345731289271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (1 - 2 * SequenceMachineLib.triUp2Left a n) 2

end

end A155040.P11029866345731289271

/-! ## A155040.P9038180916365467894

`1-and(2, 1+T(n-2,k-1))` with `a(0)=1`
-/

namespace A155040.P9038180916365467894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - Int.land 2 (1 + SequenceMachineLib.triUp2Left a n)

end

end A155040.P9038180916365467894

/-! ## A155040.P4356618325502467200

`1-(1+T(n-2,k-1))*T(n-2,k-1)` with `a(0)=1`
-/

namespace A155040.P4356618325502467200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (1 + SequenceMachineLib.triUp2Left a n) * SequenceMachineLib.triUp2Left a n

end

end A155040.P4356618325502467200

/-! ## A155040.P177810273504960138

`(1-T(n-2,k-1))%2-T(n-2,k-1)` with `a(0)=1`
-/

namespace A155040.P177810273504960138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (1 - SequenceMachineLib.triUp2Left a n) 2 - SequenceMachineLib.triUp2Left a n

end

end A155040.P177810273504960138

/-! ## A155040.P16510691575513852353

`gcd(2, T(n-2,k-1))-(1+T(n-2,k-1))` with `a(0)=1`
-/

namespace A155040.P16510691575513852353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.gcd 2 (SequenceMachineLib.triUp2Left a n) : ℤ) - (1 + SequenceMachineLib.triUp2Left a n)

end

end A155040.P16510691575513852353

/-! ## A155040.P16726013347693804537

`val(2-T(n-2,k-1), 2)-T(n-2,k-1)` with `a(0)=1`
-/

namespace A155040.P16726013347693804537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.valuation (2 - SequenceMachineLib.triUp2Left a n).toNat 2 : ℤ) - SequenceMachineLib.triUp2Left a n

end

end A155040.P16726013347693804537

/-! ## A155040.P1414226303659482834

`1-(2-(T(n-2,k-1)-1)*T(n-2,k-1))*T(n-2,k-1)` with `a(0)=1`
-/

namespace A155040.P1414226303659482834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (2 - (SequenceMachineLib.triUp2Left a n - 1) * SequenceMachineLib.triUp2Left a n) * SequenceMachineLib.triUp2Left a n

end

end A155040.P1414226303659482834

/-!
# A155041: Diagonal sums of symmetric (1,-1)-triangle A155040.

The programs for A155041, the canonical program `A155041.P1702300603587038001` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155041 has offset 0).

The definition of A155041 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155041.P1702300603587038001

`ogf((1+x+x^2)/(1-x^2+x^3-x^5))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155041

/-- `ogf((1+x+x^2)/(1-x^2+x^3-x^5))` -/
def P1702300603587038001.Spec : Prop :=
  ∀ n, P1702300603587038001.a n = A155041 n

theorem P1702300603587038001.correct : P1702300603587038001.Spec := by
  intro n
  simp only [A155041]

end A155041

/-! ## A155041.P15545819844138895087

`gcd(2, n)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A155041.P15545819844138895087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  (Nat.gcd 2 n : ℤ) - a (n - 3)

end

end A155041.P15545819844138895087

namespace A155041

/-- `gcd(2, n)-a(n-3)` -/
def P15545819844138895087.Spec : Prop :=
  ∀ n, P15545819844138895087.a n = A155041 n

end A155041

/-! ## A155041.P7911010959999141763

`∑[xor(1, -a(n-3))]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A155041.P7911010959999141763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  Int.xor 1 (-f1 (n - 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155041.P7911010959999141763

namespace A155041

/-- `∑[xor(1, -a(n-3))]` -/
def P7911010959999141763.Spec : Prop :=
  ∀ n, P7911010959999141763.a n = A155041 n

end A155041

/-! ## A155041.P14864229958183513838

`∑[ogf((1+x+x^2)/(1+x+x^3+x^4))]`
-/

namespace A155041.P14864229958183513838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1] [1, 1, 0, 1, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155041.P14864229958183513838

namespace A155041

/-- `∑[ogf((1+x+x^2)/(1+x+x^3+x^4))]` -/
def P14864229958183513838.Spec : Prop :=
  ∀ n, P14864229958183513838.a n = A155041 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14864229958183513838.correct : P14864229958183513838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155041, Nat.add_sub_cancel, A155041.P14864229958183513838.f1, A155041.P14864229958183513838.a, A155041.P1702300603587038001.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 1] [1, 0, -1, 1, 0, -1] [1] [1, 0, -1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 1] [1, 1, 0, 1, 1] [1] [1, 1, 0, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A155041

/-! ## A155041.P14447418181299781959

`∑[(-1)^n*∑[(-1)^(n%3)]]`
-/

namespace A155041.P14447418181299781959
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n % 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155041.P14447418181299781959

namespace A155041

/-- `∑[(-1)^n*∑[(-1)^(n%3)]]` -/
def P14447418181299781959.Spec : Prop :=
  ∀ n, P14447418181299781959.a n = A155041 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14447418181299781959.correct : P14447418181299781959.Spec := by
  sequence_tactic Tactics.keepers_merged [A155041] [A155041.P14447418181299781959.f2, A155041.P14447418181299781959.f1, A155041.P14447418181299781959.a, A155041.P1702300603587038001.a] []

end A155041

/-! ## A155041.P1077315447409563653

`∑[(-1)^n-a(n-3)]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A155041.P1077315447409563653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  (-1) ^ n - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155041.P1077315447409563653

namespace A155041

/-- `∑[(-1)^n-a(n-3)]` -/
def P1077315447409563653.Spec : Prop :=
  ∀ n, P1077315447409563653.a n = A155041 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1077315447409563653.correct : P1077315447409563653.Spec := by
  sequence_tactic Tactics.keepers_merged [A155041] [A155041.P1077315447409563653.f1, A155041.P1077315447409563653.a, A155041.P1702300603587038001.a] []

end A155041

/-! ## A155041.P5281777069279610427

`2-(a(n-3)+and(1, n))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A155041.P5281777069279610427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  2 - (a (n - 3) + (Nat.land 1 n : ℤ))

end

end A155041.P5281777069279610427

namespace A155041

/-- `2-(a(n-3)+and(1, n))` -/
def P5281777069279610427.Spec : Prop :=
  ∀ n, P5281777069279610427.a n = A155041 n

end A155041

/-! ## A155041.P4019791523097966265

`2-and(1, n)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A155041.P4019791523097966265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  2 - (Nat.land 1 n : ℤ) - a (n - 3)

end

end A155041.P4019791523097966265

namespace A155041

/-- `2-and(1, n)-a(n-3)` -/
def P4019791523097966265.Spec : Prop :=
  ∀ n, P4019791523097966265.a n = A155041 n

end A155041

/-! ## A155041.P2568474082093989065

`a(n-2)+(-1)^floor(n/3)` with `a(0)=1, a(1)=1`
-/

namespace A155041.P2568474082093989065
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + (-1 : ℚ) ^ (⌊(n : ℚ) / 3⌋ : ℤ)

end

end A155041.P2568474082093989065

namespace A155041

/-- `a(n-2)+(-1)^floor(n/3)` -/
def P2568474082093989065.Spec : Prop :=
  ∀ n, P2568474082093989065.a n = (A155041 n : ℚ)

end A155041

/-! ## A155041.P7336157034296367634

`a(n-5)+a(n-2)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=0, a(4)=1`
-/

namespace A155041.P7336157034296367634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 0, 1] fun n a =>
  a (n - 5) + a (n - 2) - a (n - 3)

end

end A155041.P7336157034296367634

namespace A155041

/-- `a(n-5)+a(n-2)-a(n-3)` -/
def P7336157034296367634.Spec : Prop :=
  ∀ n, P7336157034296367634.a n = A155041 n

/-- Found by the tactic `generating_function`. -/
theorem P7336157034296367634.correct : P7336157034296367634.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155041, Nat.add_sub_cancel, A155041.P7336157034296367634.a, A155041.P1702300603587038001.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155041

/-! ## A155041.P10002483592344735559

`A130151(n)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A155041.P10002483592344735559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A130151 n + a (n - 2)

end

end A155041.P10002483592344735559

namespace A155041

/-- `A130151(n)+a(n-2)` -/
def P10002483592344735559.Spec : Prop :=
  ∀ n, P10002483592344735559.a n = A155041 n

end A155041

/-! ## A155041.P9922938517168387003

`A040001(n)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A155041.P9922938517168387003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A040001 n - a (n - 3)

end

end A155041.P9922938517168387003

namespace A155041

/-- `A040001(n)-a(n-3)` -/
def P9922938517168387003.Spec : Prop :=
  ∀ n, P9922938517168387003.a n = A155041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9922938517168387003.correct : P9922938517168387003.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155041] [A155041.P9922938517168387003.a, A155041.P1702300603587038001.a] [A040001, A040001.P3736219326973752799.a]

end A155041

/-! ## A155041.P7535033014979189410

`A134451(n)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A155041.P7535033014979189410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A134451 n - a (n - 3)

end

end A155041.P7535033014979189410

namespace A155041

/-- `A134451(n)-a(n-3)` -/
def P7535033014979189410.Spec : Prop :=
  ∀ n, P7535033014979189410.a n = A155041 n

end A155041

/-! ## A155041.P10421854411191377355

`∑[A008611(n)*A033999(n)]`
-/

namespace A155041.P10421854411191377355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155041.P10421854411191377355

namespace A155041

/-- `∑[A008611(n)*A033999(n)]` -/
def P10421854411191377355.Spec : Prop :=
  ∀ n, P10421854411191377355.a n = A155041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10421854411191377355.correct : P10421854411191377355.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155041] [A155041.P10421854411191377355.f1, A155041.P10421854411191377355.a, A155041.P1702300603587038001.a] [A008611, A008611.P13529448793166959438.a, A033999, A033999.P17703899380244199787.a]

end A155041

/-! ## A155041.P8644806379413466172

`2*A154958(n)-A008619(n)`
-/

namespace A155041.P8644806379413466172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A154958 n - A008619 n

end

end A155041.P8644806379413466172

namespace A155041

/-- `2*A154958(n)-A008619(n)` -/
def P8644806379413466172.Spec : Prop :=
  ∀ n, P8644806379413466172.a n = A155041 n

end A155041

/-! ## A155041.P16199205828618176062

`∑[(A004442(n)-n)*A008611(n)]`
-/

namespace A155041.P16199205828618176062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004442 n - (n : ℤ)) * A008611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155041.P16199205828618176062

namespace A155041

/-- `∑[(A004442(n)-n)*A008611(n)]` -/
def P16199205828618176062.Spec : Prop :=
  ∀ n, P16199205828618176062.a n = A155041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16199205828618176062.correct : P16199205828618176062.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155041] [A155041.P16199205828618176062.f1, A155041.P16199205828618176062.a, A155041.P1702300603587038001.a] [A004442, A004442.P2439415777187857398.a, A008611, A008611.P13529448793166959438.a]

end A155041

/-! ## A155041.P17020858245733787123

`A260686(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A155041.P17020858245733787123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A260686 (n + 1) - a (n - 1)

end

end A155041.P17020858245733787123

namespace A155041

/-- `A260686(n+1)-a(n-1)` -/
def P17020858245733787123.Spec : Prop :=
  ∀ n, P17020858245733787123.a n = A155041 n

end A155041

/-! ## A155041.P5316455811801623311

`A131531(n+2)+1-A187035(n+1)`
-/

namespace A155041.P5316455811801623311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131531 (n + 2) + (1 - A187035 (n + 1))

end

end A155041.P5316455811801623311

namespace A155041

/-- `A131531(n+2)+1-A187035(n+1)` -/
def P5316455811801623311.Spec : Prop :=
  ∀ n, P5316455811801623311.a n = A155041 n

end A155041

/-! ## A155041.P18439951336665994804

`1-A008612(n+1)*A033999(n+1)`
-/

namespace A155041.P18439951336665994804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A008612 (n + 1) * A033999 (n + 1)

end

end A155041.P18439951336665994804

namespace A155041

/-- `1-A008612(n+1)*A033999(n+1)` -/
def P18439951336665994804.Spec : Prop :=
  ∀ n, P18439951336665994804.a n = A155041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18439951336665994804.correct : P18439951336665994804.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155041] [A155041.P18439951336665994804.a, A155041.P1702300603587038001.a] [A008612, A008612.P16648533606768999186.a, A033999, A033999.P17703899380244199787.a]

end A155041

/-! ## A155041.P18166799836146994245

`A154958(n)-A002264(A029578(n+2))`
-/

namespace A155041.P18166799836146994245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154958 n - A002264 (A029578 (n + 2)).toNat

end

end A155041.P18166799836146994245

namespace A155041

/-- `A154958(n)-A002264(A029578(n+2))` -/
def P18166799836146994245.Spec : Prop :=
  ∀ n, P18166799836146994245.a n = A155041 n

end A155041

/-!
# A155042: Row sums of A155039.

The programs for A155042, there is no canonical definition to state claims against.
-/

/-! ## A155042.P3362956663197001408

`Δ[2^n-A101172(n+1)]`
-/

namespace A155042.P3362956663197001408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A101172 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155042.P3362956663197001408

/-! ## A155042.P2876861586479134053

`A000079(n)-Δ[A101172(n+1)]`
-/

namespace A155042.P2876861586479134053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101172 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - (f1 (n + 1) - f1 n)

end

end A155042.P2876861586479134053

/-! ## A155042.P17440690620684405379

`2^n-A101173(n+1)`
-/

namespace A155042.P17440690620684405379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A101173 (n + 1)

end

end A155042.P17440690620684405379

/-! ## A155042.P3594242471449686413

`abs(A101173(n+1)-A000079(n))`
-/

namespace A155042.P3594242471449686413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A101173 (n + 1) - A000079 n|

end

end A155042.P3594242471449686413

/-! ## A155042.P13764916927229432945

`and(-A101173(n+1), A000225(n))`
-/

namespace A155042.P13764916927229432945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A101173 (n + 1)) (A000225 n)

end

end A155042.P13764916927229432945

/-!
# A155043: a(0)=0; for n >= 1, a(n) = 1 + a(n-d(n)), where d(n) is the number of divisors of n (A000005).

The programs for A155043, the canonical program `A155043.P15229404394103528317` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155043 has offset 0).

The definition of A155043 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155043.P15229404394103528317

`1+a(A049820(n))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A155043

/-- `1+a(A049820(n))` -/
def P15229404394103528317.Spec : Prop :=
  ∀ n, (P15229404394103528317.a n : ℤ) = A155043 n

theorem P15229404394103528317.correct : P15229404394103528317.Spec := by
  intro n
  simp only [A155043]

end A155043

/-! ## A155043.P12550619737368831354

`1+a(n-A000005(n))` with `a(0)=0`
-/

namespace A155043.P12550619737368831354
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  1 + a ((n : ℤ) - A000005 n).toNat

end

end A155043.P12550619737368831354

namespace A155043

/-- `1+a(n-A000005(n))` -/
def P12550619737368831354.Spec : Prop :=
  ∀ n, (P12550619737368831354.a n : ℤ) = A155043 n

end A155043

/-! ## A155043.P8180428604828099491

`A263270(A263266(n))`
-/

namespace A155043.P8180428604828099491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263270 (A263266 n).toNat

end

end A155043.P8180428604828099491

namespace A155043

/-- `A263270(A263266(n))` -/
def P8180428604828099491.Spec : Prop :=
  ∀ n, P8180428604828099491.a n = A155043 n

end A155043

/-! ## A155043.P13664406030027739650

`A262676(n)+A262677(n)`
-/

namespace A155043.P13664406030027739650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262676 n + A262677 n

end

end A155043.P13664406030027739650

namespace A155043

/-- `A262676(n)+A262677(n)` -/
def P13664406030027739650.Spec : Prop :=
  ∀ n, P13664406030027739650.a n = A155043 n

end A155043

/-! ## A155043.P17321976320684583595

`A262904(n)+A263254(n)`
-/

namespace A155043.P17321976320684583595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262904 n + A263254 n

end

end A155043.P17321976320684583595

namespace A155043

/-- `A262904(n)+A263254(n)` -/
def P17321976320684583595.Spec : Prop :=
  ∀ n, P17321976320684583595.a n = A155043 n

end A155043

/-! ## A155043.P13676070445570152848

`a(n-∏{e}[n, #+1])+1` with `a(0)=0`
-/

namespace A155043.P13676070445570152848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) + 1

end

end A155043.P13676070445570152848

namespace A155043

/-- `a(n-∏{e}[n, #+1])+1` -/
def P13676070445570152848.Spec : Prop :=
  ∀ n, (P13676070445570152848.a n : ℤ) = A155043 n

end A155043

/-! ## A155043.P2898486498257175293

`∑[A264893(abs(1-n))]`
-/

namespace A155043.P2898486498257175293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264893 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155043.P2898486498257175293

namespace A155043

/-- `∑[A264893(abs(1-n))]` -/
def P2898486498257175293.Spec : Prop :=
  ∀ n, P2898486498257175293.a n = A155043 n

end A155043

/-! ## A155043.P17667651306838183214

`A264893(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A155043.P17667651306838183214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A264893 (n - 1) + a (n - 1)

end

end A155043.P17667651306838183214

namespace A155043

/-- `A264893(n-1)+a(n-1)` -/
def P17667651306838183214.Spec : Prop :=
  ∀ n, P17667651306838183214.a n = A155043 n

end A155043

/-! ## A155043.P6939261246131323272

`∑[A264893(n)]-A264893(n)`
-/

namespace A155043.P6939261246131323272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264893 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A264893 n

end

end A155043.P6939261246131323272

namespace A155043

/-- `∑[A264893(n)]-A264893(n)` -/
def P6939261246131323272.Spec : Prop :=
  ∀ n, P6939261246131323272.a n = A155043 n

end A155043

/-!
# A155045: Primes with distinct odd digits.

The programs for A155045, there is no canonical definition to state claims against.
-/

/-! ## A155045.P11419454745468872580

`∩[A014261(n+1), A029743(n+1)]`
-/

namespace A155045.P11419454745468872580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014261 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029743 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155045.P11419454745468872580

/-! ## A155045.P16737923437566559139

`∩[A029743(n+1), A030096(n+1)]`
-/

namespace A155045.P16737923437566559139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029743 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155045.P16737923437566559139

/-! ## A155045.P8646423191210799010

`∩[A029743(n+1), A062086(n+1)]`
-/

namespace A155045.P8646423191210799010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029743 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062086 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155045.P8646423191210799010

/-! ## A155045.P2320195915332983987

`∩[A029743(n+1), A066640(n+1)]`
-/

namespace A155045.P2320195915332983987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029743 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155045.P2320195915332983987

/-! ## A155045.P12042037117681381921

`∩[A030096(n+1), A283161(n+1)]`
-/

namespace A155045.P12042037117681381921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030096 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283161 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155045.P12042037117681381921

/-! ## A155045.P13569683246961725486

`∩[A029743(n+1), A333369(n+1)]`
-/

namespace A155045.P13569683246961725486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029743 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155045.P13569683246961725486

/-! ## A155045.P5275261164474299920

`∩[A029743(n+1), A355773(n+1)]`
-/

namespace A155045.P5275261164474299920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029743 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355773 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155045.P5275261164474299920

/-! ## A155045.P4895816952921784724

`∩[A082646(n+1), A333369(n+1)]`
-/

namespace A155045.P4895816952921784724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082646 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333369 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155045.P4895816952921784724

/-! ## A155045.P974282552739908385

`∩[A155055(n+1), A283161(n+1)]`
-/

namespace A155045.P974282552739908385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155055 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283161 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155045.P974282552739908385

/-! ## A155045.P14356122575701321878

`∩[A082646(n+1), A355773(n+1)]`
-/

namespace A155045.P14356122575701321878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082646 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355773 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155045.P14356122575701321878

/-!
# A155046: List of pairs: first pair is (1,1); then follow (x,y) with (x+2y, x+y).

The programs for A155046, the canonical program `A155046.P11846162240050115571` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155046 has offset 1).

The definition of A155046 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155046.P972672099988433626

`ogf((1+x+x^2)/(1-2x^2-x^4))`
-/

namespace A155046.P972672099988433626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1] [1, 0, -2, 0, -1] n

end

end A155046.P972672099988433626

namespace A155046

/-- `ogf((1+x+x^2)/(1-2x^2-x^4))` -/
def P972672099988433626.Spec : Prop :=
  ∀ n, P972672099988433626.a n = A155046 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P972672099988433626.correct : P972672099988433626.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155046, Nat.add_sub_cancel, A155046.P972672099988433626.a, A155046.P11846162240050115571.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A155046

/-! ## A155046.P11846162240050115571

`2*a(n-2)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=2`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155046

/-- `2*a(n-2)+a(n-4)` -/
def P11846162240050115571.Spec : Prop :=
  ∀ n, (P11846162240050115571.a n : ℤ) = A155046 (n + 1)

theorem P11846162240050115571.correct : P11846162240050115571.Spec := by
  intro n
  simp only [A155046, Nat.add_sub_cancel]

end A155046

/-! ## A155046.P15110755567981876176

`a(n-2)+a(n-2)+a(n-4)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=2`
-/

namespace A155046.P15110755567981876176
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3, 2] fun n a =>
  a (n - 2) + (a (n - 2) + a (n - 4))

end

end A155046.P15110755567981876176

namespace A155046

/-- `a(n-2)+a(n-2)+a(n-4)` -/
def P15110755567981876176.Spec : Prop :=
  ∀ n, (P15110755567981876176.a n : ℤ) = A155046 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P15110755567981876176.correct : P15110755567981876176.Spec := by
  intro n
  simp only [A155046, Nat.add_sub_cancel, A155046.P15110755567981876176.a, A155046.P11846162240050115571.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A155046

/-! ## A155046.P14158807514158447369

`A002965(xor(1, n+2))`
-/

namespace A155046.P14158807514158447369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002965 (Nat.xor 1 (n + 2))

end

end A155046.P14158807514158447369

namespace A155046

/-- `A002965(xor(1, n+2))` -/
def P14158807514158447369.Spec : Prop :=
  ∀ n, P14158807514158447369.a n = A155046 (n + 1)

end A155046

/-! ## A155046.P11247093371729957214

`A092550(A114119(n))`
-/

namespace A155046.P11247093371729957214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092550 (A114119 n).toNat

end

end A155046.P11247093371729957214

namespace A155046

/-- `A092550(A114119(n))` -/
def P11247093371729957214.Spec : Prop :=
  ∀ n, P11247093371729957214.a n = A155046 (n + 1)

end A155046

/-! ## A155046.P3938543466472445800

`A249576(A168200(n+1))`
-/

namespace A155046.P3938543466472445800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249576 (A168200 (n + 1)).toNat

end

end A155046.P3938543466472445800

namespace A155046

/-- `A249576(A168200(n+1))` -/
def P3938543466472445800.Spec : Prop :=
  ∀ n, P3938543466472445800.a n = A155046 (n + 1)

end A155046

/-! ## A155046.P17796891963567435174

`A116560(3*n+7)`
-/

namespace A155046.P17796891963567435174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116560 (3 * n + 7)

end

end A155046.P17796891963567435174

namespace A155046

/-- `A116560(3*n+7)` -/
def P17796891963567435174.Spec : Prop :=
  ∀ n, P17796891963567435174.a n = A155046 (n + 1)

end A155046

/-! ## A155046.P1158305595462100325

`A119016(n+2)/A000034(n)`
-/

namespace A155046.P1158305595462100325
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A119016 (n + 2) : ℚ) / (A000034 n : ℚ)

end

end A155046.P1158305595462100325

namespace A155046

/-- `A119016(n+2)/A000034(n)` -/
def P1158305595462100325.Spec : Prop :=
  ∀ n, P1158305595462100325.a n = (A155046 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1158305595462100325.correct : P1158305595462100325.Spec := by
  sequence_tactic Tactics.window7_closers_references [A155046] [A155046.P1158305595462100325.a, A155046.P11846162240050115571.a] [A000034, A000034.P10773112074177680709.a, A119016, A119016.P1320719277521536636.a]

end A155046

/-! ## A155046.P643340979360553531

`A082766(n+2)/(A000035(n)+1)`
-/

namespace A155046.P643340979360553531
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082766 (n + 2) : ℚ) / (A000035 n + 1 : ℚ)

end

end A155046.P643340979360553531

namespace A155046

/-- `A082766(n+2)/(A000035(n)+1)` -/
def P643340979360553531.Spec : Prop :=
  ∀ n, P643340979360553531.a n = (A155046 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P643340979360553531.correct : P643340979360553531.Spec := by
  sequence_tactic Tactics.window7_closers_references [A155046] [A155046.P643340979360553531.a, A155046.P11846162240050115571.a] [A000035, A000035.P2023072528413494694.a, A082766, A082766.P396328281695764804.a]

end A155046

/-! ## A155046.P11737917668736889519

`A082766(n+2)/(A260394(4*n+1)+1)`
-/

namespace A155046.P11737917668736889519
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082766 (n + 2) : ℚ) / (A260394 (4 * n + 1) + 1 : ℚ)

end

end A155046.P11737917668736889519

namespace A155046

/-- `A082766(n+2)/(A260394(4*n+1)+1)` -/
def P11737917668736889519.Spec : Prop :=
  ∀ n, P11737917668736889519.a n = (A155046 (n + 1) : ℚ)

end A155046

/-! ## A155046.P6322240197635163616

`lcm(2, A082766(n+2))/2`
-/

namespace A155046.P6322240197635163616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A082766 (n + 2)) : ℚ) / 2

end

end A155046.P6322240197635163616

namespace A155046

/-- `lcm(2, A082766(n+2))/2` -/
def P6322240197635163616.Spec : Prop :=
  ∀ n, P6322240197635163616.a n = (A155046 (n + 1) : ℚ)

end A155046

/-!
# A155047: a(1) = 1, a(2) = 2, then a(n) = largest prime factor of the partial sum up to a(n-1).

The programs for A155047, the canonical program `A155047.P11798444430094429295` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155047 has offset 1).

The definition of A155047 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155047.P12392715409279022614

`A076272(1+n)+char[2]`
-/

namespace A155047.P12392715409279022614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076272 (1 + n) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A155047.P12392715409279022614

namespace A155047

/-- `A076272(1+n)+char[2]` -/
def P12392715409279022614.Spec : Prop :=
  ∀ n, P12392715409279022614.a n = A155047 (n + 1)

end A155047

/-! ## A155047.P11798444430094429295

`A076272(Δ[floor(14*(n-3)/12)]!+n)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A155047

/-- `A076272(Δ[floor(14*(n-3)/12)]!+n)` -/
def P11798444430094429295.Spec : Prop :=
  ∀ n, P11798444430094429295.a n = A155047 (n + 1)

theorem P11798444430094429295.correct : P11798444430094429295.Spec := by
  intro n
  simp only [A155047, Nat.add_sub_cancel]

end A155047

/-! ## A155047.P9535205271516284812

`A006530(A394084(n+1))`
-/

namespace A155047.P9535205271516284812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A394084 (n + 1)).toNat

end

end A155047.P9535205271516284812

namespace A155047

/-- `A006530(A394084(n+1))` -/
def P9535205271516284812.Spec : Prop :=
  ∀ n, P9535205271516284812.a n = A155047 (n + 1)

end A155047

/-! ## A155047.P14190651399056226737

`A185012(n)+A076272(n+1)`
-/

namespace A155047.P14190651399056226737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185012 n + A076272 (n + 1)

end

end A155047.P14190651399056226737

namespace A155047

/-- `A185012(n)+A076272(n+1)` -/
def P14190651399056226737.Spec : Prop :=
  ∀ n, P14190651399056226737.a n = A155047 (n + 1)

end A155047

/-! ## A155047.P1363850647179279935

`or(A007814(or(2, n)), A076272(n+1))`
-/

namespace A155047.P1363850647179279935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A007814 (Nat.lor 2 n)) (A076272 (n + 1))

end

end A155047.P1363850647179279935

namespace A155047

/-- `or(A007814(or(2, n)), A076272(n+1))` -/
def P1363850647179279935.Spec : Prop :=
  ∀ n, P1363850647179279935.a n = A155047 (n + 1)

end A155047

/-! ## A155047.P15360855593508886344

`char[2]+A036441(n+1)-A076271(n+1)`
-/

namespace A155047.P15360855593508886344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (A036441 (n + 1) - A076271 (n + 1))

end

end A155047.P15360855593508886344

namespace A155047

/-- `char[2]+A036441(n+1)-A076271(n+1)` -/
def P15360855593508886344.Spec : Prop :=
  ∀ n, P15360855593508886344.a n = A155047 (n + 1)

end A155047

/-! ## A155047.P1153650641648914397

`char[2]+Δ[A006530(a(n-1))+a(n-1)]` with `a(0)=1`
-/

namespace A155047.P1153650641648914397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A006530 (f2 (n - 1)).toNat + f2 (n - 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (f2 (n + 1) - f2 n)

end

end A155047.P1153650641648914397

namespace A155047

/-- `char[2]+Δ[A006530(a(n-1))+a(n-1)]` -/
def P1153650641648914397.Spec : Prop :=
  ∀ n, P1153650641648914397.a n = A155047 (n + 1)

end A155047

/-! ## A155047.P4042419998323991228

`char[2]+A006530(record[A291577(n)])`
-/

namespace A155047.P4042419998323991228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291577 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + A006530 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

end

end A155047.P4042419998323991228

namespace A155047

/-- `char[2]+A006530(record[A291577(n)])` -/
def P4042419998323991228.Spec : Prop :=
  ∀ n, P4042419998323991228.a n = A155047 (n + 1)

end A155047

/-! ## A155047.P12326731128017471283

`A006530((n+2-a(n-2))*a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A155047.P12326731128017471283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A006530 (((n + 2 : ℤ) - a (n - 2)) * a (n - 1)).toNat

end

end A155047.P12326731128017471283

namespace A155047

/-- `A006530((n+2-a(n-2))*a(n-1))` -/
def P12326731128017471283.Spec : Prop :=
  ∀ n, P12326731128017471283.a n = A155047 (n + 1)

end A155047

/-! ## A155047.P6226474323994313141

`A180101(A175723(A367504(n+1))+n)`
-/

namespace A155047.P6226474323994313141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180101 (A175723 (A367504 (n + 1)).toNat + (n : ℤ)).toNat

end

end A155047.P6226474323994313141

namespace A155047

/-- `A180101(A175723(A367504(n+1))+n)` -/
def P6226474323994313141.Spec : Prop :=
  ∀ n, P6226474323994313141.a n = A155047 (n + 1)

end A155047

/-!
# A155048: Primes p such that number of prime digits of prime(p) = number of nonprime digits of prime(p).

The programs for A155048, there is no canonical definition to state claims against.
-/

/-! ## A155048.P13970973211563356488

`p?[A000720(A156343(n+1))]`
-/

namespace A155048.P13970973211563356488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A156343 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155048.P13970973211563356488

/-! ## A155048.P6511218845812735541

`∩[A000040(1+n), A000720(A156343(n+1))]`
-/

namespace A155048.P6511218845812735541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A156343 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155048.P6511218845812735541

/-!
# A155049: Expansion of (1 + 5*x)/(1 - 13*x + 10*x^2).

The programs for A155049, the canonical program `A155049.P4793470909140058778` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155049 has offset 0).

The definition of A155049 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+5x)/(1-13x+10x^2))` (program `A155049.P4793470909140058778`, by `A155049.P4793470909140058778.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155049.P4793470909140058778

`ogf((1+5x)/(1-13x+10x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155049

/-- `ogf((1+5x)/(1-13x+10x^2))` -/
def P4793470909140058778.Spec : Prop :=
  ∀ n, P4793470909140058778.a n = A155049 n

theorem P4793470909140058778.correct : P4793470909140058778.Spec := by
  intro n
  simp only [A155049]

end A155049

/-! ## A155049.P8756675562383106243

`13*a(n-1)-10*a(n-2)` with `a(0)=1, a(1)=18`
-/

namespace A155049.P8756675562383106243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  13 * a (n - 1) - 10 * a (n - 2)

end

end A155049.P8756675562383106243

namespace A155049

/-- `13*a(n-1)-10*a(n-2)` -/
def P8756675562383106243.Spec : Prop :=
  ∀ n, P8756675562383106243.a n = A155049 n

/-- Found by the tactic `generating_function`. -/
theorem P8756675562383106243.correct : P8756675562383106243.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155049, Nat.add_sub_cancel, A155049.P8756675562383106243.a, A155049.P4793470909140058778.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155049

/-!
# A155050: A symmetric Catalan based triangle.

The programs for A155050, the canonical program `A155050.P11575013319854800830` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155050 has offset 0).

The definition of A155050 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155050.P11575013319854800830

`A000108(min(col(n), row(n)-col(n)))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A155050

/-- `A000108(min(col(n), row(n)-col(n)))` -/
def P11575013319854800830.Spec : Prop :=
  ∀ n, P11575013319854800830.a n = A155050 n

theorem P11575013319854800830.correct : P11575013319854800830.Spec := by
  intro n
  simp only [A155050]

end A155050

/-! ## A155050.P2409603562475702181

`A153452(A152714(n))`
-/

namespace A155050.P2409603562475702181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153452 (A152714 n).toNat

end

end A155050.P2409603562475702181

namespace A155050

/-- `A153452(A152714(n))` -/
def P2409603562475702181.Spec : Prop :=
  ∀ n, P2409603562475702181.a n = A155050 n

end A155050

/-! ## A155050.P12372003466097177507

`A008313(A004197(n)²)`
-/

namespace A155050.P12372003466097177507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008313 (A004197 n ^ 2).toNat

end

end A155050.P12372003466097177507

namespace A155050

/-- `A008313(A004197(n)²)` -/
def P12372003466097177507.Spec : Prop :=
  ∀ n, P12372003466097177507.a n = A155050 n

end A155050

/-! ## A155050.P13185463915865944042

`A259992(A004197(n)²)`
-/

namespace A155050.P13185463915865944042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259992 (A004197 n ^ 2).toNat

end

end A155050.P13185463915865944042

namespace A155050

/-- `A259992(A004197(n)²)` -/
def P13185463915865944042.Spec : Prop :=
  ∀ n, P13185463915865944042.a n = A155050 n

end A155050

/-! ## A155050.P13655516417586363497

`A120588(A004197(n)+1)`
-/

namespace A155050.P13655516417586363497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (A004197 n + 1).toNat

end

end A155050.P13655516417586363497

namespace A155050

/-- `A120588(A004197(n)+1)` -/
def P13655516417586363497.Spec : Prop :=
  ∀ n, P13655516417586363497.a n = A155050 n

end A155050

/-! ## A155050.P8493772381298750105

`A050144(A106255(n+1))`
-/

namespace A155050.P8493772381298750105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050144 (A106255 (n + 1)).toNat

end

end A155050.P8493772381298750105

namespace A155050

/-- `A050144(A106255(n+1))` -/
def P8493772381298750105.Spec : Prop :=
  ∀ n, P8493772381298750105.a n = A155050 n

end A155050

/-! ## A155050.P15522174531443664906

`A008482(A168281(n+1))`
-/

namespace A155050.P15522174531443664906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008482 (A168281 (n + 1)).toNat

end

end A155050.P15522174531443664906

namespace A155050

/-- `A008482(A168281(n+1))` -/
def P15522174531443664906.Spec : Prop :=
  ∀ n, P15522174531443664906.a n = A155050 n

end A155050

/-! ## A155050.P12243856673765706473

`A069739(A152717(n))`
-/

namespace A155050.P12243856673765706473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069739 (A152717 n).toNat

end

end A155050.P12243856673765706473

namespace A155050

/-- `A069739(A152717(n))` -/
def P12243856673765706473.Spec : Prop :=
  ∀ n, P12243856673765706473.a n = A155050 n

end A155050

/-!
# A155051: Expansion of c(x^2)*(1+x)/(1-x), c(x) the g.f. of A000108.

The programs for A155051, the canonical program `A155051.P17278447736844472372` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155051 has offset 0).

The definition of A155051 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 344 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155051.P372780701428549568

`∑[A089408(or(1, n))]`
-/

namespace A155051.P372780701428549568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089408 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P372780701428549568

namespace A155051

/-- `∑[A089408(or(1, n))]` -/
def P372780701428549568.Spec : Prop :=
  ∀ n, P372780701428549568.a n = A155051 n

end A155051

/-! ## A155051.P17278447736844472372

`∑[A097331(or(1, n))]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A155051

/-- `∑[A097331(or(1, n))]` -/
def P17278447736844472372.Spec : Prop :=
  ∀ n, P17278447736844472372.a n = A155051 n

theorem P17278447736844472372.correct : P17278447736844472372.Spec := by
  intro n
  simp only [A155051]

end A155051

/-! ## A155051.P8821438511741604544

`∑[A208355(abs(1-n))]`
-/

namespace A155051.P8821438511741604544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208355 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P8821438511741604544

namespace A155051

/-- `∑[A208355(abs(1-n))]` -/
def P8821438511741604544.Spec : Prop :=
  ∀ n, P8821438511741604544.a n = A155051 n

end A155051

/-! ## A155051.P14868254163862999267

`∑[A000108(floor(n/2))]`
-/

namespace A155051.P14868254163862999267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P14868254163862999267

namespace A155051

/-- `∑[A000108(floor(n/2))]` -/
def P14868254163862999267.Spec : Prop :=
  ∀ n, P14868254163862999267.a n = A155051 n

end A155051

/-! ## A155051.P13557315746720540434

`∑[A094876(3*(n+1))]`
-/

namespace A155051.P13557315746720540434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094876 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P13557315746720540434

namespace A155051

/-- `∑[A094876(3*(n+1))]` -/
def P13557315746720540434.Spec : Prop :=
  ∀ n, P13557315746720540434.a n = A155051 n

end A155051

/-! ## A155051.P4072333671766732766

`∑[abs(Δ[A090192(n)])]+1`
-/

namespace A155051.P4072333671766732766
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090192 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A155051.P4072333671766732766

namespace A155051

/-- `∑[abs(Δ[A090192(n)])]+1` -/
def P4072333671766732766.Spec : Prop :=
  ∀ n, P4072333671766732766.a n = A155051 n

end A155051

/-! ## A155051.P10540226693118551699

`∑[A120588(∑[(n+1)%2])]`
-/

namespace A155051.P10540226693118551699
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P10540226693118551699

namespace A155051

/-- `∑[A120588(∑[(n+1)%2])]` -/
def P10540226693118551699.Spec : Prop :=
  ∀ n, P10540226693118551699.a n = A155051 n

end A155051

/-! ## A155051.P1199653690226221743

`∑[A120588(∑[1-n%2])]`
-/

namespace A155051.P1199653690226221743
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((n % 2 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P1199653690226221743

namespace A155051

/-- `∑[A120588(∑[1-n%2])]` -/
def P1199653690226221743.Spec : Prop :=
  ∀ n, P1199653690226221743.a n = A155051 n

end A155051

/-! ## A155051.P1216183891480444176

`∑[A120588(∑[and(1, n+1)])]`
-/

namespace A155051.P1216183891480444176
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P1216183891480444176

namespace A155051

/-- `∑[A120588(∑[and(1, n+1)])]` -/
def P1216183891480444176.Spec : Prop :=
  ∀ n, P1216183891480444176.a n = A155051 n

end A155051

/-! ## A155051.P157154997114509240

`∑[A089408(Δ[ceil(n²/2)])]`
-/

namespace A155051.P157154997114509240
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n ^ 2 : ℚ) / 2⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089408 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P157154997114509240

namespace A155051

/-- `∑[A089408(Δ[ceil(n²/2)])]` -/
def P157154997114509240.Spec : Prop :=
  ∀ n, P157154997114509240.a n = A155051 n

end A155051

/-! ## A155051.P2658650254562511041

`A208355(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A155051.P2658650254562511041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A208355 (n - 1) + a (n - 1)

end

end A155051.P2658650254562511041

namespace A155051

/-- `A208355(n-1)+a(n-1)` -/
def P2658650254562511041.Spec : Prop :=
  ∀ n, P2658650254562511041.a n = A155051 n

end A155051

/-! ## A155051.P6350144394076570791

`a(n-1)+A000108(ceil((n-1)/2))` with `a(0)=1`
-/

namespace A155051.P6350144394076570791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A000108 ⌈((n : ℤ) - 1 : ℚ) / 2⌉.toNat

end

end A155051.P6350144394076570791

namespace A155051

/-- `a(n-1)+A000108(ceil((n-1)/2))` -/
def P6350144394076570791.Spec : Prop :=
  ∀ n, P6350144394076570791.a n = A155051 n

end A155051

/-! ## A155051.P3292041655583366932

`∑[A097331(A109613(n))]`
-/

namespace A155051.P3292041655583366932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 (A109613 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P3292041655583366932

namespace A155051

/-- `∑[A097331(A109613(n))]` -/
def P3292041655583366932.Spec : Prop :=
  ∀ n, P3292041655583366932.a n = A155051 n

end A155051

/-! ## A155051.P10033804181346326109

`∑[abs(A115140(A008619(n)))]`
-/

namespace A155051.P10033804181346326109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A115140 (A008619 n).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P10033804181346326109

namespace A155051

/-- `∑[abs(A115140(A008619(n)))]` -/
def P10033804181346326109.Spec : Prop :=
  ∀ n, P10033804181346326109.a n = A155051 n

end A155051

/-! ## A155051.P14921831460919608364

`∑[A120588(A004526(n)+1)]`
-/

namespace A155051.P14921831460919608364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (A004526 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P14921831460919608364

namespace A155051

/-- `∑[A120588(A004526(n)+1)]` -/
def P14921831460919608364.Spec : Prop :=
  ∀ n, P14921831460919608364.a n = A155051 n

end A155051

/-! ## A155051.P15602883275125838684

`∑[A097331(A052928(n)+1)]`
-/

namespace A155051.P15602883275125838684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 (A052928 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P15602883275125838684

namespace A155051

/-- `∑[A097331(A052928(n)+1)]` -/
def P15602883275125838684.Spec : Prop :=
  ∀ n, P15602883275125838684.a n = A155051 n

end A155051

/-! ## A155051.P3794930242963320983

`∑[gcd(A097331(n), A126120(n))]`
-/

namespace A155051.P3794930242963320983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A097331 n) (A126120 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P3794930242963320983

namespace A155051

/-- `∑[gcd(A097331(n), A126120(n))]` -/
def P3794930242963320983.Spec : Prop :=
  ∀ n, (P3794930242963320983.a n : ℤ) = A155051 n

end A155051

/-! ## A155051.P6733715074482089691

`∑[A120588(∑[A000035(n+1)])]`
-/

namespace A155051.P6733715074482089691
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P6733715074482089691

namespace A155051

/-- `∑[A120588(∑[A000035(n+1)])]` -/
def P6733715074482089691.Spec : Prop :=
  ∀ n, P6733715074482089691.a n = A155051 n

end A155051

/-! ## A155051.P2512000909748290855

`∑[A120588(∑[1-A000035(n)])]`
-/

namespace A155051.P2512000909748290855
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A000035 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P2512000909748290855

namespace A155051

/-- `∑[A120588(∑[1-A000035(n)])]` -/
def P2512000909748290855.Spec : Prop :=
  ∀ n, P2512000909748290855.a n = A155051 n

end A155051

/-! ## A155051.P7912126324648579545

`∑[gcd(A105523(n+1), A105523(n))]`
-/

namespace A155051.P7912126324648579545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A105523 (n + 1)) (A105523 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155051.P7912126324648579545

namespace A155051

/-- `∑[gcd(A105523(n+1), A105523(n))]` -/
def P7912126324648579545.Spec : Prop :=
  ∀ n, (P7912126324648579545.a n : ℤ) = A155051 n

end A155051

/-!
# A155052: Image of symmetric Catalan based triangle A155050 under ((1+x)/(1-x),x)^{-1}.

The programs for A155052, there is no canonical definition to state claims against.
-/

/-! ## A155052.P5527607910975718944

`A001227(A155971(n))*A097807(n)`
-/

namespace A155052.P5527607910975718944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (A155971 n).toNat * A097807 n

end

end A155052.P5527607910975718944

/-! ## A155052.P1153724990586483208

`A097807(n)*A122586(A045912(n))`
-/

namespace A155052.P1153724990586483208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A122586 (A045912 n).toNat

end

end A155052.P1153724990586483208

/-! ## A155052.P9799664047623580844

`A097807(n)*A140356(A152717(n))`
-/

namespace A155052.P9799664047623580844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A140356 (A152717 n).toNat

end

end A155052.P9799664047623580844

/-! ## A155052.P7218651620141990651

`A040001(A273712(n))*A097807(n)`
-/

namespace A155052.P7218651620141990651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A273712 n).toNat * A097807 n

end

end A155052.P7218651620141990651

/-! ## A155052.P10894003463565305123

`A097807(n)*A309863(A152714(n))`
-/

namespace A155052.P10894003463565305123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 n * A309863 (A152714 n).toNat

end

end A155052.P10894003463565305123

/-!
# A155053: Primes n with nonprime smallest digit of prime(n).

The programs for A155053, there is no canonical definition to state claims against.
-/

/-! ## A155053.P13113511966211910453

`p?[A000720(A154981(n+1))]`
-/

namespace A155053.P13113511966211910453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A154981 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155053.P13113511966211910453

/-! ## A155053.P3428906115019476153

`∩[A000040(n+1), A000720(A154981(n+1))]`
-/

namespace A155053.P3428906115019476153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A154981 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155053.P3428906115019476153

/-! ## A155053.P8035288774922370646

`∩[A008578(n+1), A000720(A154981(n+1))]`
-/

namespace A155053.P8035288774922370646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A154981 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155053.P8035288774922370646

/-! ## A155053.P6542426562527488701

`A000040(lt[A175398(3*n+2), n])`
-/

namespace A155053.P6542426562527488701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175398 (3 * n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A155053.P6542426562527488701

/-! ## A155053.P16278629986727519885

`A069678(lt[A175400(3*n+2), n])`
-/

namespace A155053.P16278629986727519885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175400 (3 * n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069678 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A155053.P16278629986727519885

/-!
# A155054: Primes p such that (number of prime digits of prime(p)) < (number of nonprime digits of prime(p)).

The programs for A155054, the canonical program `A155054.P1451719256099670011` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155054 has offset 1).

The definition of A155054 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 708 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155054.P1451719256099670011

`p?[A000720(A154386(n+1))]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A155054

/-- `p?[A000720(A154386(n+1))]` -/
def P1451719256099670011.Spec : Prop :=
  ∀ n, P1451719256099670011.a n = A155054 (n + 1)

theorem P1451719256099670011.correct : P1451719256099670011.Spec := by
  intro n
  simp only [A155054, Nat.add_sub_cancel]

end A155054

/-!
# A155055: Primes without positive even digits.

The programs for A155055, the canonical program `A155055.P6362800158186461931` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155055 has offset 1).

The definition of A155055 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2373 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155055.P4197069659665406326

`∩[A386338(n+1), A386346(n+1)]`
-/

namespace A155055.P4197069659665406326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386346 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155055.P4197069659665406326

namespace A155055

/-- `∩[A386338(n+1), A386346(n+1)]` -/
def P4197069659665406326.Spec : Prop :=
  ∀ n, (P4197069659665406326.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P6362800158186461931

`∩[A386337(n+1), A386348(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A155055

/-- `∩[A386337(n+1), A386348(n+1)]` -/
def P6362800158186461931.Spec : Prop :=
  ∀ n, (P6362800158186461931.a n : ℤ) = A155055 (n + 1)

theorem P6362800158186461931.correct : P6362800158186461931.Spec := by
  intro n
  simp only [A155055, Nat.add_sub_cancel]

end A155055

/-! ## A155055.P15797668927892167868

`∩[A386336(n+1), A386355(n+1)]`
-/

namespace A155055.P15797668927892167868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386355 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155055.P15797668927892167868

namespace A155055

/-- `∩[A386336(n+1), A386355(n+1)]` -/
def P15797668927892167868.Spec : Prop :=
  ∀ n, (P15797668927892167868.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P718098408535023076

`∩[A038616(n+1), A168501(n+1)]`
-/

namespace A155055.P718098408535023076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038616 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168501 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155055.P718098408535023076

namespace A155055

/-- `∩[A038616(n+1), A168501(n+1)]` -/
def P718098408535023076.Spec : Prop :=
  ∀ n, (P718098408535023076.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P7326404827414531062

`∩[A168501(n+1), A386338(n+1)]`
-/

namespace A155055.P7326404827414531062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168501 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386338 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155055.P7326404827414531062

namespace A155055

/-- `∩[A168501(n+1), A386338(n+1)]` -/
def P7326404827414531062.Spec : Prop :=
  ∀ n, (P7326404827414531062.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P13576676558289126824

`∩[A168501(n+1), A386348(n+1)]`
-/

namespace A155055.P13576676558289126824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168501 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386348 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155055.P13576676558289126824

namespace A155055

/-- `∩[A168501(n+1), A386348(n+1)]` -/
def P13576676558289126824.Spec : Prop :=
  ∀ n, (P13576676558289126824.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P11766529540127508297

`∩[A168501(n+1), A386355(n+1)]`
-/

namespace A155055.P11766529540127508297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168501 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386355 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155055.P11766529540127508297

namespace A155055

/-- `∩[A168501(n+1), A386355(n+1)]` -/
def P11766529540127508297.Spec : Prop :=
  ∀ n, (P11766529540127508297.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P4721693138944177211

`p?[record[A107128(n)]]`
-/

namespace A155055.P4721693138944177211
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107128 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155055.P4721693138944177211

namespace A155055

/-- `p?[record[A107128(n)]]` -/
def P4721693138944177211.Spec : Prop :=
  ∀ n, P4721693138944177211.a n = A155055 (n + 1)

end A155055

/-! ## A155055.P3134674720485896731

`p?[eq[0, A001613(n)]]`
-/

namespace A155055.P3134674720485896731
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001613 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A155055.P3134674720485896731

namespace A155055

/-- `p?[eq[0, A001613(n)]]` -/
def P3134674720485896731.Spec : Prop :=
  ∀ n, (P3134674720485896731.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P9142624437967742013

`p?[record[A121759(n+1)]]`
-/

namespace A155055.P9142624437967742013
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121759 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155055.P9142624437967742013

namespace A155055

/-- `p?[record[A121759(n+1)]]` -/
def P9142624437967742013.Spec : Prop :=
  ∀ n, P9142624437967742013.a n = A155055 (n + 1)

end A155055

/-! ## A155055.P7787643741760989645

`p?[gcd(2*n, A230101(n))]`
-/

namespace A155055.P7787643741760989645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * n : ℤ) (A230101 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A155055.P7787643741760989645

namespace A155055

/-- `p?[gcd(2*n, A230101(n))]` -/
def P7787643741760989645.Spec : Prop :=
  ∀ n, (P7787643741760989645.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P10555731402807511496

`p?[n*and(1, A051801(n))]`
-/

namespace A155055.P10555731402807511496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.land 1 (A051801 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155055.P10555731402807511496

namespace A155055

/-- `p?[n*and(1, A051801(n))]` -/
def P10555731402807511496.Spec : Prop :=
  ∀ n, P10555731402807511496.a n = A155055 (n + 1)

end A155055

/-! ## A155055.P5067188240365544008

`eq[A007918(n), A107128(n)]`
-/

namespace A155055.P5067188240365544008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107128 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155055.P5067188240365544008

namespace A155055

/-- `eq[A007918(n), A107128(n)]` -/
def P5067188240365544008.Spec : Prop :=
  ∀ n, (P5067188240365544008.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P7683158022042152969

`eq[A062584(n), A107128(n)]`
-/

namespace A155055.P7683158022042152969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062584 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107128 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155055.P7683158022042152969

namespace A155055

/-- `eq[A062584(n), A107128(n)]` -/
def P7683158022042152969.Spec : Prop :=
  ∀ n, (P7683158022042152969.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P12186355006309182191

`eq[A064502(n), A107128(n)]`
-/

namespace A155055.P12186355006309182191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064502 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107128 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155055.P12186355006309182191

namespace A155055

/-- `eq[A064502(n), A107128(n)]` -/
def P12186355006309182191.Spec : Prop :=
  ∀ n, (P12186355006309182191.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P464386252128745641

`eq[A084413(n), A107128(n)]`
-/

namespace A155055.P464386252128745641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084413 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107128 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155055.P464386252128745641

namespace A155055

/-- `eq[A084413(n), A107128(n)]` -/
def P464386252128745641.Spec : Prop :=
  ∀ n, (P464386252128745641.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P14578207688408701299

`eq[A107128(n), A272476(n)]`
-/

namespace A155055.P14578207688408701299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107128 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272476 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155055.P14578207688408701299

namespace A155055

/-- `eq[A107128(n), A272476(n)]` -/
def P14578207688408701299.Spec : Prop :=
  ∀ n, (P14578207688408701299.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P10819515176906704007

`eq[A107128(n), A338749(n)]`
-/

namespace A155055.P10819515176906704007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107128 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338749 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155055.P10819515176906704007

namespace A155055

/-- `eq[A107128(n), A338749(n)]` -/
def P10819515176906704007.Spec : Prop :=
  ∀ n, (P10819515176906704007.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P8399517975234281713

`eq[A038700(n+1), A107128(n)]`
-/

namespace A155055.P8399517975234281713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038700 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107128 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155055.P8399517975234281713

namespace A155055

/-- `eq[A038700(n+1), A107128(n)]` -/
def P8399517975234281713.Spec : Prop :=
  ∀ n, (P8399517975234281713.a n : ℤ) = A155055 (n + 1)

end A155055

/-! ## A155055.P1567794392736452957

`eq[A086508(n+1), A107128(n)]`
-/

namespace A155055.P1567794392736452957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086508 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107128 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155055.P1567794392736452957

namespace A155055

/-- `eq[A086508(n+1), A107128(n)]` -/
def P1567794392736452957.Spec : Prop :=
  ∀ n, (P1567794392736452957.a n : ℤ) = A155055 (n + 1)

end A155055

/-!
# A155056: Primes p such that number of prime digits of prime(p) > number of nonprime digits of prime(p).

The programs for A155056, there is no canonical definition to state claims against.
-/

/-! ## A155056.P9049495237741231475

`p?[A000720(A154385(n+1))]`
-/

namespace A155056.P9049495237741231475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A154385 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155056.P9049495237741231475

/-! ## A155056.P8429708979305899081

`p?[A003963(A154385(n+2))]`
-/

namespace A155056.P8429708979305899081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A154385 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155056.P8429708979305899081

/-! ## A155056.P4172507726140225151

`p?[record[A055396(A085557(n+1))]]`
-/

namespace A155056.P4172507726140225151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A085557 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155056.P4172507726140225151

/-! ## A155056.P780366393082550832

`p?[A055396(p?[A085557(n+1)])]`
-/

namespace A155056.P780366393082550832
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085557 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155056.P780366393082550832

/-!
# A155058: Primes with odd largest digit.

The programs for A155058, the canonical program `A155058.P1638704524620935071` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155058 has offset 1).

The definition of A155058 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 906 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155058.P2592617263333639727

`p?[n*A004185(n)%2]`
-/

namespace A155058.P2592617263333639727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.tmod (A004185 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155058.P2592617263333639727

namespace A155058

/-- `p?[n*A004185(n)%2]` -/
def P2592617263333639727.Spec : Prop :=
  ∀ n, P2592617263333639727.a n = A155058 (n + 1)

end A155058

/-! ## A155058.P4985896276605475640

`p?[n*A047842(n)%2]`
-/

namespace A155058.P4985896276605475640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.tmod (A047842 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155058.P4985896276605475640

namespace A155058

/-- `p?[n*A047842(n)%2]` -/
def P4985896276605475640.Spec : Prop :=
  ∀ n, P4985896276605475640.a n = A155058 (n + 1)

end A155058

/-! ## A155058.P1638704524620935071

`p?[n*A054055(n)%2]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A155058

/-- `p?[n*A054055(n)%2]` -/
def P1638704524620935071.Spec : Prop :=
  ∀ n, P1638704524620935071.a n = A155058 (n + 1)

theorem P1638704524620935071.correct : P1638704524620935071.Spec := by
  intro n
  simp only [A155058, Nat.add_sub_cancel]

end A155058

/-! ## A155058.P2798341852500610039

`p?[n*A328447(n)%2]`
-/

namespace A155058.P2798341852500610039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.tmod (A328447 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155058.P2798341852500610039

namespace A155058

/-- `p?[n*A328447(n)%2]` -/
def P2798341852500610039.Spec : Prop :=
  ∀ n, P2798341852500610039.a n = A155058 (n + 1)

end A155058

/-! ## A155058.P2047209885754189101

`p?[(n+1)*gcd(2, A180410(n+1))]`
-/

namespace A155058.P2047209885754189101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Int.gcd 2 (A180410 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A155058.P2047209885754189101

namespace A155058

/-- `p?[(n+1)*gcd(2, A180410(n+1))]` -/
def P2047209885754189101.Spec : Prop :=
  ∀ n, (P2047209885754189101.a n : ℤ) = A155058 (n + 1)

end A155058

/-! ## A155058.P17150923451317766130

`p?[n*A000035(A004185(n))]`
-/

namespace A155058.P17150923451317766130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000035 (A004185 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155058.P17150923451317766130

namespace A155058

/-- `p?[n*A000035(A004185(n))]` -/
def P17150923451317766130.Spec : Prop :=
  ∀ n, P17150923451317766130.a n = A155058 (n + 1)

end A155058

/-! ## A155058.P3865297430867408733

`p?[n*A000035(A328447(n))]`
-/

namespace A155058.P3865297430867408733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000035 (A328447 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155058.P3865297430867408733

namespace A155058

/-- `p?[n*A000035(A328447(n))]` -/
def P3865297430867408733.Spec : Prop :=
  ∀ n, P3865297430867408733.a n = A155058 (n + 1)

end A155058

/-! ## A155058.P10096781031981117113

`record[A014963((n+1)*A054055(n+3)%2+2)]`
-/

namespace A155058.P10096781031981117113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 ((n + 1 : ℤ) * Int.tmod (A054055 (n + 3)) 2 + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155058.P10096781031981117113

namespace A155058

/-- `record[A014963((n+1)*A054055(n+3)%2+2)]` -/
def P10096781031981117113.Spec : Prop :=
  ∀ n, P10096781031981117113.a n = A155058 (n + 1)

end A155058

/-! ## A155058.P1978056544838814846

`p?[n*A055399(9*(A004185(n)+1))]`
-/

namespace A155058.P1978056544838814846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A055399 (9 * (A004185 n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155058.P1978056544838814846

namespace A155058

/-- `p?[n*A055399(9*(A004185(n)+1))]` -/
def P1978056544838814846.Spec : Prop :=
  ∀ n, P1978056544838814846.a n = A155058 (n + 1)

end A155058

/-! ## A155058.P15404261944076951534

`p?[n*A244992(A113581(n))]`
-/

namespace A155058.P15404261944076951534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A244992 (A113581 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155058.P15404261944076951534

namespace A155058

/-- `p?[n*A244992(A113581(n))]` -/
def P15404261944076951534.Spec : Prop :=
  ∀ n, P15404261944076951534.a n = A155058 (n + 1)

end A155058

/-!
# A155067: First differences of A031368.

The programs for A155067, the canonical program `A155067.P7765073929489632747` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155067 has offset 1).

The definition of A155067 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155067.P7667970174479900096

`A001223(2*(n+1)-1)+A001223(2*(n+1))`
-/

namespace A155067.P7667970174479900096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (2 * (n + 1) - 1) + A001223 (2 * (n + 1))

end

end A155067.P7667970174479900096

namespace A155067

/-- `A001223(2*(n+1)-1)+A001223(2*(n+1))` -/
def P7667970174479900096.Spec : Prop :=
  ∀ n, P7667970174479900096.a n = A155067 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7667970174479900096.correct : P7667970174479900096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155067] [A155067.P7667970174479900096.a, A155067.P7765073929489632747.a] [A001223, A001223.P5034056745985311719.a, A031131, A031131.P2453725465626413076.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A155067

/-! ## A155067.P2543406805912783041

`A031368(n+2)-A031368(n+1)`
-/

namespace A155067.P2543406805912783041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (n + 2) - A031368 (n + 1)

end

end A155067.P2543406805912783041

namespace A155067

/-- `A031368(n+2)-A031368(n+1)` -/
def P2543406805912783041.Spec : Prop :=
  ∀ n, P2543406805912783041.a n = A155067 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2543406805912783041.correct : P2543406805912783041.Spec := by
  intro n
  simp only [A155067, Nat.add_sub_cancel, A155067.P2543406805912783041.a, A155067.P7765073929489632747.a, A031131, A031131.P2453725465626413076.a, A031368, A031368.P13740709942306963407.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155067

/-! ## A155067.P7765073929489632747

`A031131(2*n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A155067

/-- `A031131(2*n+1)` -/
def P7765073929489632747.Spec : Prop :=
  ∀ n, P7765073929489632747.a n = A155067 (n + 1)

theorem P7765073929489632747.correct : P7765073929489632747.Spec := by
  intro n
  simp only [A155067, Nat.add_sub_cancel]

end A155067

/-! ## A155067.P14328924838743380349

`Δ[A109723(n)-A109722(n)]`
-/

namespace A155067.P14328924838743380349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109723 n - A109722 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155067.P14328924838743380349

namespace A155067

/-- `Δ[A109723(n)-A109722(n)]` -/
def P14328924838743380349.Spec : Prop :=
  ∀ n, P14328924838743380349.a n = A155067 (n + 1)

end A155067

/-! ## A155067.P7149847801776113104

`A088680(n+1)+A078584(n+1)`
-/

namespace A155067.P7149847801776113104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088680 (n + 1) + A078584 (n + 1)

end

end A155067.P7149847801776113104

namespace A155067

/-- `A088680(n+1)+A078584(n+1)` -/
def P7149847801776113104.Spec : Prop :=
  ∀ n, P7149847801776113104.a n = A155067 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7149847801776113104.correct : P7149847801776113104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155067] [A155067.P7149847801776113104.a, A155067.P7765073929489632747.a] [A031131, A031131.P2453725465626413076.a, A078584, A078584.P9091488304949966444.a, A088680, A088680.P2200563258996376312.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A155067

/-! ## A155067.P4115040697100576721

`A135274(n+1)-A031215(n+1)`
-/

namespace A155067.P4115040697100576721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135274 (n + 1) - A031215 (n + 1)

end

end A155067.P4115040697100576721

namespace A155067

/-- `A135274(n+1)-A031215(n+1)` -/
def P4115040697100576721.Spec : Prop :=
  ∀ n, P4115040697100576721.a n = A155067 (n + 1)

end A155067

/-! ## A155067.P11395275714919953886

`A031215(n+1)-A135275(n+1)`
-/

namespace A155067.P11395275714919953886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031215 (n + 1) - A135275 (n + 1)

end

end A155067.P11395275714919953886

namespace A155067

/-- `A031215(n+1)-A135275(n+1)` -/
def P11395275714919953886.Spec : Prop :=
  ∀ n, P11395275714919953886.a n = A155067 (n + 1)

end A155067

/-! ## A155067.P55401926600927440

`A092163(n+1)-A100479(n+1)`
-/

namespace A155067.P55401926600927440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092163 (n + 1) - A100479 (n + 1)

end

end A155067.P55401926600927440

namespace A155067

/-- `A092163(n+1)-A100479(n+1)` -/
def P55401926600927440.Spec : Prop :=
  ∀ n, P55401926600927440.a n = A155067 (n + 1)

end A155067

/-! ## A155067.P16441755207885018882

`A155750(n+1)-A110854(n+1)`
-/

namespace A155067.P16441755207885018882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155750 (n + 1) - A110854 (n + 1)

end

end A155067.P16441755207885018882

namespace A155067

/-- `A155750(n+1)-A110854(n+1)` -/
def P16441755207885018882.Spec : Prop :=
  ∀ n, P16441755207885018882.a n = A155067 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16441755207885018882.correct : P16441755207885018882.Spec := by
  intro n
  simp only [A155067, Nat.add_sub_cancel, A155067.P16441755207885018882.a, A155067.P7765073929489632747.a, A031131, A031131.P2453725465626413076.a, A110854, A110854.P2471624004047318377.a, A155750, A155750.P12905767560372955311.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155067

/-! ## A155067.P8320510488337166094

`A078584(n+1)+A001223(2*(n+1))`
-/

namespace A155067.P8320510488337166094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078584 (n + 1) + A001223 (2 * (n + 1))

end

end A155067.P8320510488337166094

namespace A155067

/-- `A078584(n+1)+A001223(2*(n+1))` -/
def P8320510488337166094.Spec : Prop :=
  ∀ n, P8320510488337166094.a n = A155067 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8320510488337166094.correct : P8320510488337166094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155067] [A155067.P8320510488337166094.a, A155067.P7765073929489632747.a] [A001223, A001223.P5034056745985311719.a, A031131, A031131.P2453725465626413076.a, A078584, A078584.P9091488304949966444.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A155067

/-! ## A155067.P11828432468890531742

`A088680(n+1)+A001223(2*n+1)`
-/

namespace A155067.P11828432468890531742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088680 (n + 1) + A001223 (2 * n + 1)

end

end A155067.P11828432468890531742

namespace A155067

/-- `A088680(n+1)+A001223(2*n+1)` -/
def P11828432468890531742.Spec : Prop :=
  ∀ n, P11828432468890531742.a n = A155067 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11828432468890531742.correct : P11828432468890531742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155067] [A155067.P11828432468890531742.a, A155067.P7765073929489632747.a] [A001223, A001223.P5034056745985311719.a, A031131, A031131.P2453725465626413076.a, A088680, A088680.P2200563258996376312.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A155067

/-! ## A155067.P13915114235240851591

`Δ[A007504(2*n+1)-A007504(2*n)]`
-/

namespace A155067.P13915114235240851591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (2 * n + 1) - A007504 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155067.P13915114235240851591

namespace A155067

/-- `Δ[A007504(2*n+1)-A007504(2*n)]` -/
def P13915114235240851591.Spec : Prop :=
  ∀ n, P13915114235240851591.a n = A155067 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13915114235240851591.correct : P13915114235240851591.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A155067] [A155067.P13915114235240851591.f1, A155067.P13915114235240851591.a, A155067.P7765073929489632747.a] [A007504, A007504.P14310834286015847203.a, A031131, A031131.P2453725465626413076.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014284, A014284.P18183547548072881472.a]

end A155067

/-! ## A155067.P2630609612819360578

`Δ[A031368(1+n)]`
-/

namespace A155067.P2630609612819360578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031368 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155067.P2630609612819360578

namespace A155067

/-- `Δ[A031368(1+n)]` -/
def P2630609612819360578.Spec : Prop :=
  ∀ n, P2630609612819360578.a n = A155067 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2630609612819360578.correct : P2630609612819360578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155067] [A155067.P2630609612819360578.f1, A155067.P2630609612819360578.a, A155067.P7765073929489632747.a] [A031131, A031131.P2453725465626413076.a, A031368, A031368.P13740709942306963407.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A155067

/-! ## A155067.P6962794907044422202

`Δ[p?[A324812(n+1)]]`
-/

namespace A155067.P6962794907044422202
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324812 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155067.P6962794907044422202

namespace A155067

/-- `Δ[p?[A324812(n+1)]]` -/
def P6962794907044422202.Spec : Prop :=
  ∀ n, P6962794907044422202.a n = A155067 (n + 1)

end A155067

/-! ## A155067.P565772848389888747

`Δ[A156037(Δ[n²])]`
-/

namespace A155067.P565772848389888747
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A155067.P565772848389888747

namespace A155067

/-- `Δ[A156037(Δ[n²])]` -/
def P565772848389888747.Spec : Prop :=
  ∀ n, P565772848389888747.a n = A155067 (n + 1)

end A155067

/-! ## A155067.P7409129853802379864

`A075527(Δ[n²])`
-/

namespace A155067.P7409129853802379864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075527 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A155067.P7409129853802379864

namespace A155067

/-- `A075527(Δ[n²])` -/
def P7409129853802379864.Spec : Prop :=
  ∀ n, P7409129853802379864.a n = A155067 (n + 1)

end A155067

/-! ## A155067.P2929867883317878944

`A092163(n+1)-A001043(2*n+1)`
-/

namespace A155067.P2929867883317878944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092163 (n + 1) - A001043 (2 * n + 1)

end

end A155067.P2929867883317878944

namespace A155067

/-- `A092163(n+1)-A001043(2*n+1)` -/
def P2929867883317878944.Spec : Prop :=
  ∀ n, P2929867883317878944.a n = A155067 (n + 1)

end A155067

/-! ## A155067.P14344958069357780840

`A001043(2*(n+1))-A100479(n+1)`
-/

namespace A155067.P14344958069357780840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001043 (2 * (n + 1)) - A100479 (n + 1)

end

end A155067.P14344958069357780840

namespace A155067

/-- `A001043(2*(n+1))-A100479(n+1)` -/
def P14344958069357780840.Spec : Prop :=
  ∀ n, P14344958069357780840.a n = A155067 (n + 1)

end A155067

/-! ## A155067.P11110453835387622766

`A000040(2*(n+1))-A135275(n+1)`
-/

namespace A155067.P11110453835387622766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (2 * (n + 1)) - A135275 (n + 1)

end

end A155067.P11110453835387622766

namespace A155067

/-- `A000040(2*(n+1))-A135275(n+1)` -/
def P11110453835387622766.Spec : Prop :=
  ∀ n, P11110453835387622766.a n = A155067 (n + 1)

end A155067

/-! ## A155067.P3088767777767766850

`A215848(2*n+1)-A000040(2*n+1)`
-/

namespace A155067.P3088767777767766850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (2 * n + 1) - A000040 (2 * n + 1)

end

end A155067.P3088767777767766850

namespace A155067

/-- `A215848(2*n+1)-A000040(2*n+1)` -/
def P3088767777767766850.Spec : Prop :=
  ∀ n, P3088767777767766850.a n = A155067 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3088767777767766850.correct : P3088767777767766850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155067] [A155067.P3088767777767766850.a, A155067.P7765073929489632747.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031131, A031131.P2453725465626413076.a, A215848, A215848.P17068717743202425727.a]

end A155067

/-!
# A155069: Expansion of (3 - x - sqrt(1 - 6*x + x^2))/2.

The programs for A155069, the canonical program `A155069.P2113503701719238828` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155069 has offset 0).

The definition of A155069 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 136 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155069.P2113503701719238828

`abs(A086456(n))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A155069

/-- `abs(A086456(n))` -/
def P2113503701719238828.Spec : Prop :=
  ∀ n, P2113503701719238828.a n = A155069 n

theorem P2113503701719238828.correct : P2113503701719238828.Spec := by
  intro n
  simp only [A155069]

end A155069

/-! ## A155069.P12397299769504777866

`abs(A103137(n))`
-/

namespace A155069.P12397299769504777866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A103137 n|

end

end A155069.P12397299769504777866

namespace A155069

/-- `abs(A103137(n))` -/
def P12397299769504777866.Spec : Prop :=
  ∀ n, P12397299769504777866.a n = A155069 n

end A155069

/-! ## A155069.P17868668910477472506

`A132372(∑[n])`
-/

namespace A155069.P17868668910477472506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132372 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A155069.P17868668910477472506

namespace A155069

/-- `A132372(∑[n])` -/
def P17868668910477472506.Spec : Prop :=
  ∀ n, P17868668910477472506.a n = A155069 n

end A155069

/-! ## A155069.P4350552904832797468

`A073150(C(n, 2))`
-/

namespace A155069.P4350552904832797468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073150 (Nat.choose n 2)

end

end A155069.P4350552904832797468

namespace A155069

/-- `A073150(C(n, 2))` -/
def P4350552904832797468.Spec : Prop :=
  ∀ n, P4350552904832797468.a n = A155069 n

end A155069

/-! ## A155069.P17133261264159479675

`A080247(C(n, 2))`
-/

namespace A155069.P17133261264159479675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080247 (Nat.choose n 2)

end

end A155069.P17133261264159479675

namespace A155069

/-- `A080247(C(n, 2))` -/
def P17133261264159479675.Spec : Prop :=
  ∀ n, P17133261264159479675.a n = A155069 n

end A155069

/-! ## A155069.P6273700682288374222

`A133367(C(n, 2))`
-/

namespace A155069.P6273700682288374222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133367 (Nat.choose n 2)

end

end A155069.P6273700682288374222

namespace A155069

/-- `A133367(C(n, 2))` -/
def P6273700682288374222.Spec : Prop :=
  ∀ n, P6273700682288374222.a n = A155069 n

end A155069

/-! ## A155069.P15458895794920231689

`A351385(C(n, 2))`
-/

namespace A155069.P15458895794920231689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351385 (Nat.choose n 2)

end

end A155069.P15458895794920231689

namespace A155069

/-- `A351385(C(n, 2))` -/
def P15458895794920231689.Spec : Prop :=
  ∀ n, P15458895794920231689.a n = A155069 n

end A155069

/-! ## A155069.P8846269698871902704

`abs(A103136(∑[n]))`
-/

namespace A155069.P8846269698871902704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A103136 (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A155069.P8846269698871902704

namespace A155069

/-- `abs(A103136(∑[n]))` -/
def P8846269698871902704.Spec : Prop :=
  ∀ n, P8846269698871902704.a n = A155069 n

end A155069

/-! ## A155069.P13281707513190194803

`abs(A112477(∑[n]))`
-/

namespace A155069.P13281707513190194803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A112477 (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A155069.P13281707513190194803

namespace A155069

/-- `abs(A112477(∑[n]))` -/
def P13281707513190194803.Spec : Prop :=
  ∀ n, P13281707513190194803.a n = A155069 n

end A155069

/-! ## A155069.P12372484929808813762

`A033878(∑[n]+n)`
-/

namespace A155069.P12372484929808813762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033878 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A155069.P12372484929808813762

namespace A155069

/-- `A033878(∑[n]+n)` -/
def P12372484929808813762.Spec : Prop :=
  ∀ n, P12372484929808813762.a n = A155069 n

end A155069

/-! ## A155069.P17808342003097296717

`A106579(∑[n]+n)`
-/

namespace A155069.P17808342003097296717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106579 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A155069.P17808342003097296717

namespace A155069

/-- `A106579(∑[n]+n)` -/
def P17808342003097296717.Spec : Prop :=
  ∀ n, P17808342003097296717.a n = A155069 n

end A155069

/-! ## A155069.P11409007934514596379

`abs(A080245(∑[n]-n))`
-/

namespace A155069.P11409007934514596379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A080245 (∑ j ∈ Finset.range (n + 1), f1 j - n)|

end

end A155069.P11409007934514596379

namespace A155069

/-- `abs(A080245(∑[n]-n))` -/
def P11409007934514596379.Spec : Prop :=
  ∀ n, P11409007934514596379.a n = A155069 n

end A155069

/-! ## A155069.P3042577074707955454

`A006318((n-1)%(n+1))`
-/

namespace A155069.P3042577074707955454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006318 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A155069.P3042577074707955454

namespace A155069

/-- `A006318((n-1)%(n+1))` -/
def P3042577074707955454.Spec : Prop :=
  ∀ n, P3042577074707955454.a n = A155069 n

end A155069

/-! ## A155069.P4947881431282097982

`A033877(A179865(n+1))`
-/

namespace A155069.P4947881431282097982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033877 (A179865 (n + 1)).toNat

end

end A155069.P4947881431282097982

namespace A155069

/-- `A033877(A179865(n+1))` -/
def P4947881431282097982.Spec : Prop :=
  ∀ n, P4947881431282097982.a n = A155069 n

end A155069

/-! ## A155069.P11361005127971824830

`A000038(n)-A086456(n)`
-/

namespace A155069.P11361005127971824830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n - A086456 n

end

end A155069.P11361005127971824830

namespace A155069

/-- `A000038(n)-A086456(n)` -/
def P11361005127971824830.Spec : Prop :=
  ∀ n, P11361005127971824830.a n = A155069 n

end A155069

/-! ## A155069.P9658585326856832615

`A001003(n)-A238112(n)`
-/

namespace A155069.P9658585326856832615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001003 n - A238112 n

end

end A155069.P9658585326856832615

namespace A155069

/-- `A001003(n)-A238112(n)` -/
def P9658585326856832615.Spec : Prop :=
  ∀ n, P9658585326856832615.a n = A155069 n

/-- Found by the tactic `unfold_references`. -/
theorem P9658585326856832615.correct : P9658585326856832615.Spec := by
  intro n
  simp only [A155069, Nat.add_sub_cancel, A155069.P9658585326856832615.a, A155069.P2113503701719238828.a, A001003, A001003.P3652309286495105422.a, A086456, A086456.P993740706458250984.a, A238112, A238112.P3075264075609945640.a, A063524, A063524.P5631347671191003537.a, A065096, A065096.P14068809702748564482.f1, A065096.P14068809702748564482.a, A085403, A085403.P17921680985737888414.a, A000007, A000007.P6599383543502402472.a, A006318, A006318.P17083598872020112381.f1, A006318.P17083598872020112381.a, A000108, A000108.P17551949696095299361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A155069

/-! ## A155069.P9954143444759364226

`A033999(n)*A103137(n)`
-/

namespace A155069.P9954143444759364226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A103137 n

end

end A155069.P9954143444759364226

namespace A155069

/-- `A033999(n)*A103137(n)` -/
def P9954143444759364226.Spec : Prop :=
  ∀ n, P9954143444759364226.a n = A155069 n

end A155069

/-! ## A155069.P14392398438837013422

`gcd(A109771(n), A112478(n))`
-/

namespace A155069.P14392398438837013422
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A109771 n) (A112478 n)

end

end A155069.P14392398438837013422

namespace A155069

/-- `gcd(A109771(n), A112478(n))` -/
def P14392398438837013422.Spec : Prop :=
  ∀ n, (P14392398438837013422.a n : ℤ) = A155069 n

end A155069

/-! ## A155069.P14345935237945451423

`lcm(A006466(n), A086456(n))`
-/

namespace A155069.P14345935237945451423
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006466 n) (A086456 n)

end

end A155069.P14345935237945451423

namespace A155069

/-- `lcm(A006466(n), A086456(n))` -/
def P14345935237945451423.Spec : Prop :=
  ∀ n, (P14345935237945451423.a n : ℤ) = A155069 n

end A155069

/-! ## A155069.P251594654554173355

`lcm(A014709(n), A103137(n))`
-/

namespace A155069.P251594654554173355
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A014709 n) (A103137 n)

end

end A155069.P251594654554173355

namespace A155069

/-- `lcm(A014709(n), A103137(n))` -/
def P251594654554173355.Spec : Prop :=
  ∀ n, (P251594654554173355.a n : ℤ) = A155069 n

end A155069

/-!
# A155070: Primes with nonprime largest digit.

The programs for A155070, the canonical program `A155070.P18385671949588106025` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155070 has offset 1).

The definition of A155070 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 860 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155070.P18385671949588106025

`p?[(n+1)*A049076(A262401(n+1))]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A155070

/-- `p?[(n+1)*A049076(A262401(n+1))]` -/
def P18385671949588106025.Spec : Prop :=
  ∀ n, P18385671949588106025.a n = A155070 (n + 1)

theorem P18385671949588106025.correct : P18385671949588106025.Spec := by
  intro n
  simp only [A155070, Nat.add_sub_cancel]

end A155070

/-! ## A155070.P18387620414791504127

`A020631(A292512(n+1)+∑{e}[n+1, #])`
-/

namespace A155070.P18387620414791504127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020631 (A292512 (n + 1) + ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)).toNat

end

end A155070.P18387620414791504127

namespace A155070

/-- `A020631(A292512(n+1)+∑{e}[n+1, #])` -/
def P18387620414791504127.Spec : Prop :=
  ∀ n, P18387620414791504127.a n = A155070 (n + 1)

end A155070

/-!
# A155071: Primes with two odd digits.

The programs for A155071, the canonical program `A155071.P6054164492315748015` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155071 has offset 1).

The definition of A155071 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155071.P6054164492315748015

`p?[A294601(n+2)+1]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A155071

/-- `p?[A294601(n+2)+1]` -/
def P6054164492315748015.Spec : Prop :=
  ∀ n, P6054164492315748015.a n = A155071 (n + 1)

theorem P6054164492315748015.correct : P6054164492315748015.Spec := by
  intro n
  simp only [A155071, Nat.add_sub_cancel]

end A155071

/-! ## A155071.P15154265746729897105

`p?[eq[2, A196564(n)]]`
-/

namespace A155071.P15154265746729897105
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A155071.P15154265746729897105

namespace A155071

/-- `p?[eq[2, A196564(n)]]` -/
def P15154265746729897105.Spec : Prop :=
  ∀ n, (P15154265746729897105.a n : ℤ) = A155071 (n + 1)

end A155071

/-! ## A155071.P8777423831709323513

`eq[A005127(n), A196564(n)]`
-/

namespace A155071.P8777423831709323513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005127 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155071.P8777423831709323513

namespace A155071

/-- `eq[A005127(n), A196564(n)]` -/
def P8777423831709323513.Spec : Prop :=
  ∀ n, (P8777423831709323513.a n : ℤ) = A155071 (n + 1)

end A155071

/-! ## A155071.P3345140509403174992

`eq[A005128(n), A196564(n)]`
-/

namespace A155071.P3345140509403174992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005128 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155071.P3345140509403174992

namespace A155071

/-- `eq[A005128(n), A196564(n)]` -/
def P3345140509403174992.Spec : Prop :=
  ∀ n, (P3345140509403174992.a n : ℤ) = A155071 (n + 1)

end A155071

/-! ## A155071.P5335753040079953036

`eq[A062830(n), A196564(n)]`
-/

namespace A155071.P5335753040079953036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062830 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155071.P5335753040079953036

namespace A155071

/-- `eq[A062830(n), A196564(n)]` -/
def P5335753040079953036.Spec : Prop :=
  ∀ n, (P5335753040079953036.a n : ℤ) = A155071 (n + 1)

end A155071

/-! ## A155071.P11067555102017281488

`eq[A196564(n), A322366(n)]`
-/

namespace A155071.P11067555102017281488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322366 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155071.P11067555102017281488

namespace A155071

/-- `eq[A196564(n), A322366(n)]` -/
def P11067555102017281488.Spec : Prop :=
  ∀ n, (P11067555102017281488.a n : ℤ) = A155071 (n + 1)

end A155071

/-! ## A155071.P17891022345932828568

`eq[A196564(n), A381516(n)]`
-/

namespace A155071.P17891022345932828568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381516 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155071.P17891022345932828568

namespace A155071

/-- `eq[A196564(n), A381516(n)]` -/
def P17891022345932828568.Spec : Prop :=
  ∀ n, (P17891022345932828568.a n : ℤ) = A155071 (n + 1)

end A155071

/-! ## A155071.P18106657861714969571

`eq[A196564(n), A341982(n+2)]`
-/

namespace A155071.P18106657861714969571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341982 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155071.P18106657861714969571

namespace A155071

/-- `eq[A196564(n), A341982(n+2)]` -/
def P18106657861714969571.Spec : Prop :=
  ∀ n, (P18106657861714969571.a n : ℤ) = A155071 (n + 1)

end A155071

/-! ## A155071.P9513552106985129931

`eq[A007012(n), A196564(n)]`
-/

namespace A155071.P9513552106985129931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007012 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196564 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155071.P9513552106985129931

namespace A155071

/-- `eq[A007012(n), A196564(n)]` -/
def P9513552106985129931.Spec : Prop :=
  ∀ n, (P9513552106985129931.a n : ℤ) = A155071 (n + 1)

end A155071

/-! ## A155071.P7344132659940980884

`∩[A119449(n+1), A377989(n+1)]`
-/

namespace A155071.P7344132659940980884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377989 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155071.P7344132659940980884

namespace A155071

/-- `∩[A119449(n+1), A377989(n+1)]` -/
def P7344132659940980884.Spec : Prop :=
  ∀ n, (P7344132659940980884.a n : ℤ) = A155071 (n + 1)

end A155071

/-!
# A155072: Positive integers n such that the base-2 MR-expansion of 1/n is periodic with period (n-1)/4.

The programs for A155072, there is no canonical definition to state claims against.
-/

/-! ## A155072.P16862130545517149637

`∩[A002144(n+1), A115591(n+1)]`
-/

namespace A155072.P16862130545517149637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P16862130545517149637

/-! ## A155072.P18336141999304017816

`∩[A002313(n+1), A115591(n+1)]`
-/

namespace A155072.P18336141999304017816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P18336141999304017816

/-! ## A155072.P16229196189324373985

`∩[A003653(n+1), A115591(n+1)]`
-/

namespace A155072.P16229196189324373985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003653 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P16229196189324373985

/-! ## A155072.P14992299740261028955

`∩[A004625(n+1), A115591(n+1)]`
-/

namespace A155072.P14992299740261028955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004625 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P14992299740261028955

/-! ## A155072.P16024504173968820922

`∩[A007519(n+1), A115591(n+1)]`
-/

namespace A155072.P16024504173968820922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P16024504173968820922

/-! ## A155072.P13490697851321355224

`∩[A008846(n+1), A115591(n+1)]`
-/

namespace A155072.P13490697851321355224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P13490697851321355224

/-! ## A155072.P12756991576130158025

`∩[A014662(n+1), A115591(n+1)]`
-/

namespace A155072.P12756991576130158025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014662 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P12756991576130158025

/-! ## A155072.P5758112455285646514

`∩[A033200(n+1), A115591(n+1)]`
-/

namespace A155072.P5758112455285646514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P5758112455285646514

/-! ## A155072.P13708523495216614182

`∩[A033203(n+1), A115591(n+1)]`
-/

namespace A155072.P13708523495216614182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P13708523495216614182

/-! ## A155072.P6259840276368700563

`∩[A040100(n+1), A115591(n+1)]`
-/

namespace A155072.P6259840276368700563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P6259840276368700563

/-! ## A155072.P12624077724025910564

`∩[A042998(n+1), A115591(n+1)]`
-/

namespace A155072.P12624077724025910564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P12624077724025910564

/-! ## A155072.P8301723754715038585

`∩[A045316(n+1), A115591(n+1)]`
-/

namespace A155072.P8301723754715038585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045316 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P8301723754715038585

/-! ## A155072.P8857892709069292135

`∩[A045390(n+1), A115591(n+1)]`
-/

namespace A155072.P8857892709069292135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045390 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P8857892709069292135

/-! ## A155072.P6306241411722682631

`∩[A045403(n+1), A115591(n+1)]`
-/

namespace A155072.P6306241411722682631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045403 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P6306241411722682631

/-! ## A155072.P13235350789065214046

`∩[A055025(n+1), A115591(n+1)]`
-/

namespace A155072.P13235350789065214046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P13235350789065214046

/-! ## A155072.P7050097219673049985

`∩[A059349(n+1), A115591(n+1)]`
-/

namespace A155072.P7050097219673049985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P7050097219673049985

/-! ## A155072.P10627517519409727027

`∩[A070179(n+1), A115591(n+1)]`
-/

namespace A155072.P10627517519409727027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P10627517519409727027

/-! ## A155072.P4276055090281915156

`∩[A085317(n+1), A115591(n+1)]`
-/

namespace A155072.P4276055090281915156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085317 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P4276055090281915156

/-! ## A155072.P8526782190024448914

`∩[A085759(n+1), A115591(n+1)]`
-/

namespace A155072.P8526782190024448914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085759 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P8526782190024448914

/-! ## A155072.P10677323668806576622

`∩[A091317(n+1), A115591(n+1)]`
-/

namespace A155072.P10677323668806576622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091317 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155072.P10677323668806576622

/-!
# A155073: Expansion of (1 + 6*x)/(1 - 12*x - 8*x^2).

The programs for A155073, the canonical program `A155073.P2585561034897763579` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155073 has offset 0).

The definition of A155073 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+6x)/(1-12x-8x^2))` (program `A155073.P2585561034897763579`, by `A155073.P2585561034897763579.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155073.P2585561034897763579

`ogf((1+6x)/(1-12x-8x^2))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155073

/-- `ogf((1+6x)/(1-12x-8x^2))` -/
def P2585561034897763579.Spec : Prop :=
  ∀ n, P2585561034897763579.a n = A155073 n

theorem P2585561034897763579.correct : P2585561034897763579.Spec := by
  intro n
  simp only [A155073]

end A155073

/-! ## A155073.P12648720908405123156

`(A180029(n)+A135030(n))*A000079(n)`
-/

namespace A155073.P12648720908405123156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A180029 n + A135030 n) * A000079 n

end

end A155073.P12648720908405123156

namespace A155073

/-- `(A180029(n)+A135030(n))*A000079(n)` -/
def P12648720908405123156.Spec : Prop :=
  ∀ n, P12648720908405123156.a n = A155073 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12648720908405123156.correct : P12648720908405123156.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155073] [A155073.P12648720908405123156.a, A155073.P2585561034897763579.a] [A000079, A000079.P10855139691139572931.a, A135030, A135030.P265761760394196871.a, A180029, A180029.P1565344692144437614.a]

end A155073

/-! ## A155073.P11928373601244708290

`(A180029(n)+A135030(n))*∑[A011782(n)]`
-/

namespace A155073.P11928373601244708290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A180029 n + A135030 n) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A155073.P11928373601244708290

namespace A155073

/-- `(A180029(n)+A135030(n))*∑[A011782(n)]` -/
def P11928373601244708290.Spec : Prop :=
  ∀ n, P11928373601244708290.a n = A155073 n

end A155073

/-! ## A155073.P13145447863865489618

`(A180029(n)+A135030(n))*Δ[A000051(n)]`
-/

namespace A155073.P13145447863865489618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A180029 n + A135030 n) * (f1 (n + 1) - f1 n)

end

end A155073.P13145447863865489618

namespace A155073

/-- `(A180029(n)+A135030(n))*Δ[A000051(n)]` -/
def P13145447863865489618.Spec : Prop :=
  ∀ n, P13145447863865489618.a n = A155073 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13145447863865489618.correct : P13145447863865489618.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155073] [A155073.P13145447863865489618.f1, A155073.P13145447863865489618.a, A155073.P2585561034897763579.a] [A000051, A000051.P14067217022188782580.a, A135030, A135030.P265761760394196871.a, A180029, A180029.P1565344692144437614.a]

end A155073

/-! ## A155073.P4140034420072095766

`(A180029(n)+A135030(n))*Δ[A000225(n)]`
-/

namespace A155073.P4140034420072095766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A180029 n + A135030 n) * (f1 (n + 1) - f1 n)

end

end A155073.P4140034420072095766

namespace A155073

/-- `(A180029(n)+A135030(n))*Δ[A000225(n)]` -/
def P4140034420072095766.Spec : Prop :=
  ∀ n, P4140034420072095766.a n = A155073 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4140034420072095766.correct : P4140034420072095766.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155073] [A155073.P4140034420072095766.f1, A155073.P4140034420072095766.a, A155073.P2585561034897763579.a] [A000225, A000225.P6535533121115206393.a, A135030, A135030.P265761760394196871.a, A180029, A180029.P1565344692144437614.a]

end A155073

/-! ## A155073.P2778688597455287599

`(A180029(n)+A135030(n))*record[A130321(n)]`
-/

namespace A155073.P2778688597455287599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A180029 n + A135030 n) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155073.P2778688597455287599

namespace A155073

/-- `(A180029(n)+A135030(n))*record[A130321(n)]` -/
def P2778688597455287599.Spec : Prop :=
  ∀ n, P2778688597455287599.a n = A155073 n

end A155073

/-! ## A155073.P3388131462030952781

`(A180029(n)+A135030(n))*A011782(n+1)`
-/

namespace A155073.P3388131462030952781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A180029 n + A135030 n) * A011782 (n + 1)

end

end A155073.P3388131462030952781

namespace A155073

/-- `(A180029(n)+A135030(n))*A011782(n+1)` -/
def P3388131462030952781.Spec : Prop :=
  ∀ n, P3388131462030952781.a n = A155073 n

end A155073

/-! ## A155073.P13094965280250784943

`(A180029(n)+A135030(n))*A060546(2*n)`
-/

namespace A155073.P13094965280250784943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A180029 n + A135030 n) * A060546 (2 * n)

end

end A155073.P13094965280250784943

namespace A155073

/-- `(A180029(n)+A135030(n))*A060546(2*n)` -/
def P13094965280250784943.Spec : Prop :=
  ∀ n, P13094965280250784943.a n = A155073 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13094965280250784943.correct : P13094965280250784943.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155073] [A155073.P13094965280250784943.a, A155073.P2585561034897763579.a] [A060546, A060546.P1654444225821562750.a, A135030, A135030.P265761760394196871.a, A180029, A180029.P1565344692144437614.a, A016116, A016116.P661627231399665482.a]

end A155073

/-! ## A155073.P14051637412413720662

`(A180029(n)+A135030(n))*record[A057728(n+1)]`
-/

namespace A155073.P14051637412413720662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057728 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A180029 n + A135030 n) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A155073.P14051637412413720662

namespace A155073

/-- `(A180029(n)+A135030(n))*record[A057728(n+1)]` -/
def P14051637412413720662.Spec : Prop :=
  ∀ n, P14051637412413720662.a n = A155073 n

end A155073

/-! ## A155073.P3878145217418515397

`(A180029(n)+A135030(n))*A057728(A167499(n+5)+2)`
-/

namespace A155073.P3878145217418515397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A180029 n + A135030 n) * A057728 (A167499 (n + 5) + 2).toNat

end

end A155073.P3878145217418515397

namespace A155073

/-- `(A180029(n)+A135030(n))*A057728(A167499(n+5)+2)` -/
def P3878145217418515397.Spec : Prop :=
  ∀ n, P3878145217418515397.a n = A155073 n

end A155073

/-!
# A155074: Primes that appear as a substring in the concatenation of primes.

The programs for A155074, there is no canonical definition to state claims against.
-/

/-! ## A155074.P772295005644903542

`A165450(A060526(n+1)%A165448(n))`
-/

namespace A155074.P772295005644903542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165450 (Int.tmod (A060526 (n + 1)) (A165448 n)).toNat

end

end A155074.P772295005644903542

/-! ## A155074.P1062227430858828569

`A165450(A028986(n+1))`
-/

namespace A155074.P1062227430858828569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165450 (A028986 (n + 1)).toNat

end

end A155074.P1062227430858828569

/-!
# A155075: Primes with one digit used exactly twice, all others digits distinct.

The programs for A155075, there is no canonical definition to state claims against.
-/

/-! ## A155075.P6000573391071355480

`p?[n*A107846(n)]`
-/

namespace A155075.P6000573391071355480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A107846 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155075.P6000573391071355480

/-! ## A155075.P6111166233276501113

`eq[A107846(n), A143862(n)]`
-/

namespace A155075.P6111166233276501113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143862 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155075.P6111166233276501113

/-! ## A155075.P4341330958773299911

`eq[A107846(n), A217668(n)]`
-/

namespace A155075.P4341330958773299911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217668 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155075.P4341330958773299911

/-! ## A155075.P6679076055635776384

`eq[A107846(n), A317086(n)]`
-/

namespace A155075.P6679076055635776384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317086 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155075.P6679076055635776384

/-! ## A155075.P4167482015636434368

`eq[A107846(n), A327642(n)]`
-/

namespace A155075.P4167482015636434368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327642 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155075.P4167482015636434368

/-! ## A155075.P17206519677556583007

`eq[A107846(n), A395097(n)]`
-/

namespace A155075.P17206519677556583007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395097 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155075.P17206519677556583007

/-! ## A155075.P16142812311083462738

`eq[A107846(n), A331991(n+1)]`
-/

namespace A155075.P16142812311083462738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331991 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155075.P16142812311083462738

/-! ## A155075.P5586318977991994893

`eq[1, A105700(n)*A107846(n)]`
-/

namespace A155075.P5586318977991994893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n * A107846 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A155075.P5586318977991994893

/-! ## A155075.P11098515832359945064

`eq[A107846(n), A236937(n)]`
-/

namespace A155075.P11098515832359945064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236937 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155075.P11098515832359945064

/-! ## A155075.P14813755366226609136

`eq[A107846(n), A236938(n)]`
-/

namespace A155075.P14813755366226609136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236938 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155075.P14813755366226609136

/-! ## A155075.P2102845489935615008

`eq[1, A105700(n*A107846(n))]`
-/

namespace A155075.P2102845489935615008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 ((n : ℤ) * A107846 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A155075.P2102845489935615008

/-!
# A155076: Triangle read by rows. The main diagonal is positive. If rowindex >= 2*columnindex then -1 else 0.

The programs for A155076, the canonical program `A155076.P9504009048706138996` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155076 has offset 1).

The definition of A155076 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A155076.P4029301982972512915

`T(n-1,k-1)-T(col(n), row(n)*T(n-1,k-1)+2*col(n))` with `a(0)=1`
-/

namespace A155076.P4029301982972512915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triRow n : ℤ) * SequenceMachineLib.triUpLeft a n + (2 * SequenceMachineLib.triCol n : ℤ))

end

end A155076.P4029301982972512915

namespace A155076

/-- `T(n-1,k-1)-T(col(n), row(n)*T(n-1,k-1)+2*col(n))` -/
def P4029301982972512915.Spec : Prop :=
  ∀ n, P4029301982972512915.a n = A155076 (n + 1)

end A155076

/-! ## A155076.P15100865999725915170

`ceil(sqrt(8*(n+1)))%2-char[comp[∑[n-1]]]`
-/

namespace A155076.P15100865999725915170
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈Real.sqrt (8 * (n + 1) : ℝ)⌉ 2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A155076.P15100865999725915170

namespace A155076

/-- `ceil(sqrt(8*(n+1)))%2-char[comp[∑[n-1]]]` -/
def P15100865999725915170.Spec : Prop :=
  ∀ n, P15100865999725915170.a n = A155076 (n + 1)

end A155076

/-! ## A155076.P3085004235073116517

`floor(acot(A111505(n)-1))`
-/

namespace A155076.P3085004235073116517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A111505 n - 1 : ℝ)⌋

end

end A155076.P3085004235073116517

namespace A155076

/-- `floor(acot(A111505(n)-1))` -/
def P3085004235073116517.Spec : Prop :=
  ∀ n, P3085004235073116517.a n = A155076 (n + 1)

end A155076

/-! ## A155076.P16140523141870189631

`floor(acot(A246187(n)-1))`
-/

namespace A155076.P16140523141870189631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A246187 n - 1 : ℝ)⌋

end

end A155076.P16140523141870189631

namespace A155076

/-- `floor(acot(A246187(n)-1))` -/
def P16140523141870189631.Spec : Prop :=
  ∀ n, P16140523141870189631.a n = A155076 (n + 1)

end A155076

/-! ## A155076.P9757794692372471062

`C(2, A085383(n+1))-1`
-/

namespace A155076.P9757794692372471062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (A085383 (n + 1)).toNat : ℤ) - 1

end

end A155076.P9757794692372471062

namespace A155076

/-- `C(2, A085383(n+1))-1` -/
def P9757794692372471062.Spec : Prop :=
  ∀ n, P9757794692372471062.a n = A155076 (n + 1)

end A155076

/-! ## A155076.P9504009048706138996

`A101688(n)-A023532(n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A155076

/-- `A101688(n)-A023532(n)` -/
def P9504009048706138996.Spec : Prop :=
  ∀ n, P9504009048706138996.a n = A155076 (n + 1)

theorem P9504009048706138996.correct : P9504009048706138996.Spec := by
  intro n
  simp only [A155076, Nat.add_sub_cancel]

end A155076

/-! ## A155076.P5889433139255751459

`A008683(11-Δ[A049581(n)])`
-/

namespace A155076.P5889433139255751459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (11 - (f1 (n + 1) - f1 n)).toNat

end

end A155076.P5889433139255751459

namespace A155076

/-- `A008683(11-Δ[A049581(n)])` -/
def P5889433139255751459.Spec : Prop :=
  ∀ n, P5889433139255751459.a n = A155076 (n + 1)

end A155076

/-! ## A155076.P16326162796343218996

`A004736(n+2)-A237447(n+1)`
-/

namespace A155076.P16326162796343218996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 2) - A237447 (n + 1)

end

end A155076.P16326162796343218996

namespace A155076

/-- `A004736(n+2)-A237447(n+1)` -/
def P16326162796343218996.Spec : Prop :=
  ∀ n, P16326162796343218996.a n = A155076 (n + 1)

end A155076

/-! ## A155076.P13266770858806459076

`A117569(A210535(n+1)²-1)`
-/

namespace A155076.P13266770858806459076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117569 (A210535 (n + 1) ^ 2 - 1).toNat

end

end A155076.P13266770858806459076

namespace A155076

/-- `A117569(A210535(n+1)²-1)` -/
def P13266770858806459076.Spec : Prop :=
  ∀ n, P13266770858806459076.a n = A155076 (n + 1)

end A155076

/-! ## A155076.P6626808401935626201

`floor(acot(A105868(n)-1))`
-/

namespace A155076.P6626808401935626201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A105868 n - 1 : ℝ)⌋

end

end A155076.P6626808401935626201

namespace A155076

/-- `floor(acot(A105868(n)-1))` -/
def P6626808401935626201.Spec : Prop :=
  ∀ n, P6626808401935626201.a n = A155076 (n + 1)

end A155076

/-! ## A155076.P271169999917725103

`A134824(A137629(n+1))`
-/

namespace A155076.P271169999917725103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134824 (A137629 (n + 1)).toNat

end

end A155076.P271169999917725103

namespace A155076

/-- `A134824(A137629(n+1))` -/
def P271169999917725103.Spec : Prop :=
  ∀ n, P271169999917725103.a n = A155076 (n + 1)

end A155076

/-!
# A155077: Matrix inverse of A155076.

The programs for A155077, there is no canonical definition to state claims against.
-/

/-! ## A155077.P8285258246505147779

`∑{e}[A225466(A026794(n+1)), #]`
-/

namespace A155077.P8285258246505147779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225466 (A026794 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A155077.P8285258246505147779

/-! ## A155077.P7326124555685397234

`floor(ratio[A131507(A156353(n+1))])`
-/

namespace A155077.P7326124555685397234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131507 (A156353 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋

end

end A155077.P7326124555685397234

/-! ## A155077.P7320497287986059464

`A265404(A184180(n+1))`
-/

namespace A155077.P7320497287986059464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265404 (A184180 (n + 1)).toNat

end

end A155077.P7320497287986059464

/-! ## A155077.P10170954673888763950

`A362716(A105147(n+1))`
-/

namespace A155077.P10170954673888763950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362716 (A105147 (n + 1)).toNat

end

end A155077.P10170954673888763950

/-! ## A155077.P6111433439974696183

`A124768(A026794(n+1)^A124780(n+3))`
-/

namespace A155077.P6111433439974696183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124768 (SequenceMachineLib.roundAway ((A026794 (n + 1) : ℚ) ^ (A124780 (n + 3) : ℤ))).toNat

end

end A155077.P6111433439974696183

/-!
# A155081: Primes p such that the largest digit of the concatenation of p and the p-th prime is a prime.

The programs for A155081, there is no canonical definition to state claims against.
-/

/-! ## A155081.P17041388761545720301

`A000040(lt[A005047(n+1), A061035(2*(n+2))])`
-/

namespace A155081.P17041388761545720301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005047 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061035 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A155081.P17041388761545720301

/-! ## A155081.P4930943651469968384

`A000040(lt[A070106(n+1), A047999(n+4)])`
-/

namespace A155081.P4930943651469968384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070106 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047999 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A155081.P4930943651469968384

/-! ## A155081.P6717343084590272231

`p?[∑[A001221(A191706(n+1))]]`
-/

namespace A155081.P6717343084590272231
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A191706 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155081.P6717343084590272231

/-! ## A155081.P10018690655490034168

`p?[∑[A165073(A172033(3*n+1))]]`
-/

namespace A155081.P10018690655490034168
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165073 (A172033 (3 * n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155081.P10018690655490034168

/-! ## A155081.P16842013580278481767

`p?[lt[A196395(n+1), A196359(n+1)]]`
-/

namespace A155081.P16842013580278481767
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196395 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196359 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A155081.P16842013580278481767

/-!
# A155084: A Catalan transform of [x^n](1/(1-2x-2x^2)) (A002605).

The programs for A155084, the canonical program `A155084.P2229013086387761332` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155084 has offset 0).

The definition of A155084 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155084.P2229013086387761332

`∑{#}[n, A039599(C(n+1, 2)+#)*A108411(#)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A155084

/-- `∑{#}[n, A039599(C(n+1, 2)+#)*A108411(#)]` -/
def P2229013086387761332.Spec : Prop :=
  ∀ n, P2229013086387761332.a n = A155084 n

theorem P2229013086387761332.correct : P2229013086387761332.Spec := by
  intro n
  simp only [A155084]

end A155084

/-! ## A155084.P10203420971847583488

`A005843(A176280(n))-A087944(n)`
-/

namespace A155084.P10203420971847583488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A176280 n).toNat - A087944 n

end

end A155084.P10203420971847583488

namespace A155084

/-- `A005843(A176280(n))-A087944(n)` -/
def P10203420971847583488.Spec : Prop :=
  ∀ n, P10203420971847583488.a n = A155084 n

end A155084

/-! ## A155084.P6973578312752032726

`∑[∑[A289441(A138185(3*n+2))]]`
-/

namespace A155084.P6973578312752032726
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289441 (A138185 (3 * n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155084.P6973578312752032726

namespace A155084

/-- `∑[∑[A289441(A138185(3*n+2))]]` -/
def P6973578312752032726.Spec : Prop :=
  ∀ n, P6973578312752032726.a n = A155084 n

end A155084

/-!
# A155085: a(n) = n + sum of divisors of n.

The programs for A155085, the canonical program `A155085.P2440965829929837208` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155085 has offset 1).

The definition of A155085 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A155085.P2440965829929837208

`n+1+A000203(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A155085

/-- `n+1+A000203(n+1)` -/
def P2440965829929837208.Spec : Prop :=
  ∀ n, P2440965829929837208.a n = A155085 (n + 1)

theorem P2440965829929837208.correct : P2440965829929837208.Spec := by
  intro n
  simp only [A155085, Nat.add_sub_cancel]

end A155085

/-! ## A155085.P10784076381386496145

`A001065(n+1)+2*(n+1)`
-/

namespace A155085.P10784076381386496145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1) + (2 * (n + 1) : ℤ)

end

end A155085.P10784076381386496145

namespace A155085

/-- `A001065(n+1)+2*(n+1)` -/
def P10784076381386496145.Spec : Prop :=
  ∀ n, P10784076381386496145.a n = A155085 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10784076381386496145.correct : P10784076381386496145.Spec := by
  intro n
  simp only [A155085, Nat.add_sub_cancel, A155085.P10784076381386496145.a, A155085.P2440965829929837208.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155085

/-! ## A155085.P1354999525847670389

`∑[1+Δ[∑{d}[n, #]]]`
-/

namespace A155085.P1354999525847670389
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155085.P1354999525847670389

namespace A155085

/-- `∑[1+Δ[∑{d}[n, #]]]` -/
def P1354999525847670389.Spec : Prop :=
  ∀ n, P1354999525847670389.a n = A155085 (n + 1)

end A155085

/-! ## A155085.P11920819403920544130

`1+∑{d}[1+n, #]+n`
-/

namespace A155085.P11920819403920544130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ d ∈ Nat.divisors (f1 n), d + n

end

end A155085.P11920819403920544130

namespace A155085

/-- `1+∑{d}[1+n, #]+n` -/
def P11920819403920544130.Spec : Prop :=
  ∀ n, (P11920819403920544130.a n : ℤ) = A155085 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11920819403920544130.correct : P11920819403920544130.Spec := by
  intro n
  simp only [A155085, Nat.add_sub_cancel, A155085.P11920819403920544130.f1, A155085.P11920819403920544130.a, A155085.P2440965829929837208.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155085

/-! ## A155085.P3809395874234874569

`∑{d}[xor(n, -1), #]-xor(n, -1)`
-/

namespace A155085.P3809395874234874569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℤ) - Int.xor (n : ℤ) (-1)

end

end A155085.P3809395874234874569

namespace A155085

/-- `∑{d}[xor(n, -1), #]-xor(n, -1)` -/
def P3809395874234874569.Spec : Prop :=
  ∀ n, P3809395874234874569.a n = A155085 (n + 1)

end A155085

/-! ## A155085.P12802004732002781363

`A088580(1+n)+n`
-/

namespace A155085.P12802004732002781363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (1 + n) + (n : ℤ)

end

end A155085.P12802004732002781363

namespace A155085

/-- `A088580(1+n)+n` -/
def P12802004732002781363.Spec : Prop :=
  ∀ n, P12802004732002781363.a n = A155085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12802004732002781363.correct : P12802004732002781363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155085] [A155085.P12802004732002781363.a, A155085.P2440965829929837208.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A088580, A088580.P3089093194242277422.a]

end A155085

/-! ## A155085.P12821610763551830317

`∑{d}[n+1, A121048(#)]`
-/

namespace A155085.P12821610763551830317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A121048 d

end

end A155085.P12821610763551830317

namespace A155085

/-- `∑{d}[n+1, A121048(#)]` -/
def P12821610763551830317.Spec : Prop :=
  ∀ n, P12821610763551830317.a n = A155085 (n + 1)

end A155085

/-! ## A155085.P17379851565910189041

`∑[A340793(n+1)+1]`
-/

namespace A155085.P17379851565910189041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155085.P17379851565910189041

namespace A155085

/-- `∑[A340793(n+1)+1]` -/
def P17379851565910189041.Spec : Prop :=
  ∀ n, P17379851565910189041.a n = A155085 (n + 1)

end A155085

/-! ## A155085.P5151554754413647367

`Δ[A160664(n)]+1+n`
-/

namespace A155085.P5151554754413647367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1 + (n : ℤ)

end

end A155085.P5151554754413647367

namespace A155085

/-- `Δ[A160664(n)]+1+n` -/
def P5151554754413647367.Spec : Prop :=
  ∀ n, P5151554754413647367.a n = A155085 (n + 1)

end A155085

/-! ## A155085.P511101502940645167

`A039653(n+1)+2+n`
-/

namespace A155085.P511101502940645167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 (n + 1) + 2 + (n : ℤ)

end

end A155085.P511101502940645167

namespace A155085

/-- `A039653(n+1)+2+n` -/
def P511101502940645167.Spec : Prop :=
  ∀ n, P511101502940645167.a n = A155085 (n + 1)

end A155085

/-! ## A155085.P13258469014151898416

`A224880(n+1)-(n+1)`
-/

namespace A155085.P13258469014151898416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224880 (n + 1) - (n + 1 : ℤ)

end

end A155085.P13258469014151898416

namespace A155085

/-- `A224880(n+1)-(n+1)` -/
def P13258469014151898416.Spec : Prop :=
  ∀ n, P13258469014151898416.a n = A155085 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13258469014151898416.correct : P13258469014151898416.Spec := by
  intro n
  simp only [A155085, Nat.add_sub_cancel, A155085.P13258469014151898416.a, A155085.P2440965829929837208.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A224880, A224880.P6780601834210635688.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155085

/-! ## A155085.P11230403635406349651

`A387001(n+1)-(n+2)`
-/

namespace A155085.P11230403635406349651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387001 (n + 1) - (n + 2 : ℤ)

end

end A155085.P11230403635406349651

namespace A155085

/-- `A387001(n+1)-(n+2)` -/
def P11230403635406349651.Spec : Prop :=
  ∀ n, P11230403635406349651.a n = A155085 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11230403635406349651.correct : P11230403635406349651.Spec := by
  intro n
  simp only [A155085, Nat.add_sub_cancel, A155085.P11230403635406349651.a, A155085.P2440965829929837208.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A387001, A387001.P16811340479551848930.a, A224880, A224880.P6780601834210635688.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A155085

/-! ## A155085.P17089898937185193696

`ceil(sqrt(A258774(n+1))+n)`
-/

namespace A155085.P17089898937185193696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A258774 (n + 1) : ℝ) + (n : ℝ)⌉

end

end A155085.P17089898937185193696

namespace A155085

/-- `ceil(sqrt(A258774(n+1))+n)` -/
def P17089898937185193696.Spec : Prop :=
  ∀ n, P17089898937185193696.a n = A155085 (n + 1)

end A155085

/-! ## A155085.P2078939270207165729

`ceil(sqrt(A258974(n+1))+n)`
-/

namespace A155085.P2078939270207165729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A258974 (n + 1) : ℝ) + (n : ℝ)⌉

end

end A155085.P2078939270207165729

namespace A155085

/-- `ceil(sqrt(A258974(n+1))+n)` -/
def P2078939270207165729.Spec : Prop :=
  ∀ n, P2078939270207165729.a n = A155085 (n + 1)

end A155085

/-! ## A155085.P11915278005967369576

`A245092(Δ[n²])+n+1`
-/

namespace A155085.P11915278005967369576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + (n + 1 : ℤ)

end

end A155085.P11915278005967369576

namespace A155085

/-- `A245092(Δ[n²])+n+1` -/
def P11915278005967369576.Spec : Prop :=
  ∀ n, P11915278005967369576.a n = A155085 (n + 1)

end A155085

/-! ## A155085.P10425932959431017675

`∑{d}[n+1, A000010(#)+#]`
-/

namespace A155085.P10425932959431017675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 d + (d : ℤ))

end

end A155085.P10425932959431017675

namespace A155085

/-- `∑{d}[n+1, A000010(#)+#]` -/
def P10425932959431017675.Spec : Prop :=
  ∀ n, P10425932959431017675.a n = A155085 (n + 1)

end A155085

/-! ## A155085.P10938452337040224819

`abs(A143348(n+1))+1+n`
-/

namespace A155085.P10938452337040224819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A143348 (n + 1)| + 1 + (n : ℤ)

end

end A155085.P10938452337040224819

namespace A155085

/-- `abs(A143348(n+1))+1+n` -/
def P10938452337040224819.Spec : Prop :=
  ∀ n, P10938452337040224819.a n = A155085 (n + 1)

end A155085

/-! ## A155085.P11499598440881676586

`sqrt(A072861(n+1))+1+n`
-/

namespace A155085.P11499598440881676586
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A072861 (n + 1) : ℝ) + 1 + (n : ℝ)

end

end A155085.P11499598440881676586

namespace A155085

/-- `sqrt(A072861(n+1))+1+n` -/
def P11499598440881676586.Spec : Prop :=
  ∀ n, P11499598440881676586.a n = (A155085 (n + 1) : ℝ)

end A155085

/-! ## A155085.P9979598492270912850

`∑[n+2]-A024816(n+1)`
-/

namespace A155085.P9979598492270912850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A024816 (n + 1)

end

end A155085.P9979598492270912850

namespace A155085

/-- `∑[n+2]-A024816(n+1)` -/
def P9979598492270912850.Spec : Prop :=
  ∀ n, P9979598492270912850.a n = A155085 (n + 1)

end A155085

/-! ## A155085.P4632427236466316073

`ceil(sqrt(sqrt(A259308(n+1)))+n)`
-/

namespace A155085.P4632427236466316073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Real.sqrt (A259308 (n + 1) : ℝ)) + (n : ℝ)⌉

end

end A155085.P4632427236466316073

namespace A155085

/-- `ceil(sqrt(sqrt(A259308(n+1)))+n)` -/
def P4632427236466316073.Spec : Prop :=
  ∀ n, P4632427236466316073.a n = A155085 (n + 1)

end A155085

/-!
# A155086: Numbers k such that k^2 == -1 (mod 13).

The programs for A155086, the canonical program `A155086.P10332282708764724611` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155086 has offset 1).

The definition of A155086 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A155086.anchor (n : ℕ) (hn : 1 ≤ n) : A155086 n = (Nat.nth (fun k : ℕ => (k : ℤ) ^ 2 ≡ -1 [ZMOD 13]) (n - 1) : ℤ)` in `Proof.A155.A155086`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155086.P10332282708764724611

`a(n-2)+13` with `a(0)=5, a(1)=8`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155086

/-- `a(n-2)+13` -/
def P10332282708764724611.Spec : Prop :=
  ∀ n, (P10332282708764724611.a n : ℤ) = A155086 (n + 1)

theorem P10332282708764724611.correct : P10332282708764724611.Spec := by
  intro n
  simp only [A155086, Nat.add_sub_cancel]

end A155086

/-! ## A155086.P2361058452513196187

`ogf((5+3x+5x^2)/(1-x-x^2+x^3))`
-/

namespace A155086.P2361058452513196187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 3, 5] [1, -1, -1, 1] n

end

end A155086.P2361058452513196187

namespace A155086

/-- `ogf((5+3x+5x^2)/(1-x-x^2+x^3))` -/
def P2361058452513196187.Spec : Prop :=
  ∀ n, P2361058452513196187.a n = A155086 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2361058452513196187.correct : P2361058452513196187.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155086, Nat.add_sub_cancel, A155086.P2361058452513196187.a, A155086.P10332282708764724611.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155086

/-! ## A155086.P5040725562248088355

`13*(n+1-1/2)/2-7*(-1)^(n+1)/4`
-/

namespace A155086.P5040725562248088355
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  13 * ((n + 1 : ℚ) - (1 : ℚ) / 2) / 2 - (7 * (-1) ^ (n + 1) : ℚ) / 4

end

end A155086.P5040725562248088355

namespace A155086

/-- `13*(n+1-1/2)/2-7*(-1)^(n+1)/4` -/
def P5040725562248088355.Spec : Prop :=
  ∀ n, P5040725562248088355.a n = (A155086 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5040725562248088355.correct : P5040725562248088355.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155086, Nat.add_sub_cancel, A155086.P5040725562248088355.a, A155086.P10332282708764724611.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h2 := ih m (by omega)
      simp only [A155086, Nat.add_sub_cancel, A155086.P5040725562248088355.a, A155086.P10332282708764724611.a, SequenceMachineLib.memo_apply] at h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h2 ⊢
      rw [← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155086

/-! ## A155086.P94623812984290407

`∑[13-a(n-1)]` with `a(0)=5, a(1)=3`
-/

namespace A155086.P94623812984290407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 3] fun n f1 =>
  13 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155086.P94623812984290407

namespace A155086

/-- `∑[13-a(n-1)]` -/
def P94623812984290407.Spec : Prop :=
  ∀ n, P94623812984290407.a n = A155086 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P94623812984290407.correct : P94623812984290407.Spec := by
  sequence_tactic Tactics.keepers_merged [A155086] [A155086.P94623812984290407.f1, A155086.P94623812984290407.a, A155086.P10332282708764724611.a] []

end A155086

/-! ## A155086.P9727538904436195557

`13*n-a(n-1)` with `a(0)=5`
-/

namespace A155086.P9727538904436195557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  (13 * n : ℤ) - a (n - 1)

end

end A155086.P9727538904436195557

namespace A155086

/-- `13*n-a(n-1)` -/
def P9727538904436195557.Spec : Prop :=
  ∀ n, P9727538904436195557.a n = A155086 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9727538904436195557.correct : P9727538904436195557.Spec := by
  sequence_tactic Tactics.keepers_merged [A155086] [A155086.P9727538904436195557.a, A155086.P10332282708764724611.a] []

end A155086

/-! ## A155086.P13559700726758807575

`∑[∑[ogf((5+3x+5x^2)/(1+x))]]`
-/

namespace A155086.P13559700726758807575
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 3, 5] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155086.P13559700726758807575

namespace A155086

/-- `∑[∑[ogf((5+3x+5x^2)/(1+x))]]` -/
def P13559700726758807575.Spec : Prop :=
  ∀ n, P13559700726758807575.a n = A155086 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13559700726758807575.correct : P13559700726758807575.Spec := by
  sequence_tactic Tactics.keepers_merged [A155086] [A155086.P13559700726758807575.f2, A155086.P13559700726758807575.f1, A155086.P13559700726758807575.a, A155086.P10332282708764724611.a] []

end A155086

/-! ## A155086.P2138047581417255977

`∑[A040433(n)%16]`
-/

namespace A155086.P2138047581417255977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A040433 n) 16

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155086.P2138047581417255977

namespace A155086

/-- `∑[A040433(n)%16]` -/
def P2138047581417255977.Spec : Prop :=
  ∀ n, P2138047581417255977.a n = A155086 (n + 1)

end A155086

/-! ## A155086.P8768077019012475702

`∑[A138261(a(n-1))]` with `a(0)=5`
-/

namespace A155086.P8768077019012475702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  A138261 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155086.P8768077019012475702

namespace A155086

/-- `∑[A138261(a(n-1))]` -/
def P8768077019012475702.Spec : Prop :=
  ∀ n, P8768077019012475702.a n = A155086 (n + 1)

end A155086

/-! ## A155086.P16436713741787269300

`A314538(A001651(n+1))`
-/

namespace A155086.P16436713741787269300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314538 (A001651 (n + 1)).toNat

end

end A155086.P16436713741787269300

namespace A155086

/-- `A314538(A001651(n+1))` -/
def P16436713741787269300.Spec : Prop :=
  ∀ n, P16436713741787269300.a n = A155086 (n + 1)

end A155086

/-! ## A155086.P1381946321772081979

`A023448(A106389(n+2))`
-/

namespace A155086.P1381946321772081979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023448 (A106389 (n + 2)).toNat

end

end A155086.P1381946321772081979

namespace A155086

/-- `A023448(A106389(n+2))` -/
def P1381946321772081979.Spec : Prop :=
  ∀ n, P1381946321772081979.a n = A155086 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1381946321772081979.correct : P1381946321772081979.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155086] [A155086.P1381946321772081979.a, A155086.P10332282708764724611.a] [A023448, A023448.P4394137644875426517.a, A106389, A106389.P9531224548990535256.a]

end A155086

/-! ## A155086.P2524671249524225545

`eq[A040965(n), A329505(n)]`
-/

namespace A155086.P2524671249524225545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040965 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329505 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155086.P2524671249524225545

namespace A155086

/-- `eq[A040965(n), A329505(n)]` -/
def P2524671249524225545.Spec : Prop :=
  ∀ n, (P2524671249524225545.a n : ℤ) = A155086 (n + 1)

end A155086

/-! ## A155086.P2968792618584575018

`eq[A040965(n), A329509(n)]`
-/

namespace A155086.P2968792618584575018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040965 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329509 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155086.P2968792618584575018

namespace A155086

/-- `eq[A040965(n), A329509(n)]` -/
def P2968792618584575018.Spec : Prop :=
  ∀ n, (P2968792618584575018.a n : ℤ) = A155086 (n + 1)

end A155086

/-! ## A155086.P5251823092456536082

`eq[A040541(n), A217789(n+1)]`
-/

namespace A155086.P5251823092456536082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040541 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217789 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155086.P5251823092456536082

namespace A155086

/-- `eq[A040541(n), A217789(n+1)]` -/
def P5251823092456536082.Spec : Prop :=
  ∀ n, (P5251823092456536082.a n : ℤ) = A155086 (n + 1)

end A155086

/-! ## A155086.P4117883051370949523

`eq[A040965(n), A297217(n+1)]`
-/

namespace A155086.P4117883051370949523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040965 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297217 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155086.P4117883051370949523

namespace A155086

/-- `eq[A040965(n), A297217(n+1)]` -/
def P4117883051370949523.Spec : Prop :=
  ∀ n, (P4117883051370949523.a n : ℤ) = A155086 (n + 1)

end A155086

/-! ## A155086.P4843004170414682931

`A168230(A127547(n))`
-/

namespace A155086.P4843004170414682931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168230 (A127547 n).toNat

end

end A155086.P4843004170414682931

namespace A155086

/-- `A168230(A127547(n))` -/
def P4843004170414682931.Spec : Prop :=
  ∀ n, P4843004170414682931.a n = A155086 (n + 1)

end A155086

/-! ## A155086.P3558532999976091369

`∑[A040022(n²)]`
-/

namespace A155086.P3558532999976091369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040022 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155086.P3558532999976091369

namespace A155086

/-- `∑[A040022(n²)]` -/
def P3558532999976091369.Spec : Prop :=
  ∀ n, P3558532999976091369.a n = A155086 (n + 1)

end A155086

/-! ## A155086.P12193068748960638153

`A194529(A156718(n+1))`
-/

namespace A155086.P12193068748960638153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194529 (A156718 (n + 1)).toNat

end

end A155086.P12193068748960638153

namespace A155086

/-- `A194529(A156718(n+1))` -/
def P12193068748960638153.Spec : Prop :=
  ∀ n, P12193068748960638153.a n = A155086 (n + 1)

end A155086

/-!
# A155087: Primes p such that Omega(c(p)) is composite, where Omega(n) is the number of prime divisors of n counted with multiplicity (A001222) and c(n) is the n-th composite number (A002808).

The programs for A155087, there is no canonical definition to state claims against.
-/

/-! ## A155087.P16882734291036964858

`p?[A066246(A067028(n+1))]`
-/

namespace A155087.P16882734291036964858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066246 (A067028 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155087.P16882734291036964858

/-! ## A155087.P12178454742704629119

`p?[n*A267679(A062502(n+1))]`
-/

namespace A155087.P12178454742704629119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A267679 (A062502 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A155087.P12178454742704629119

/-! ## A155087.P16261663576084030470

`eq[A107286(n), A267679(A062502(n+1))]`
-/

namespace A155087.P16261663576084030470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107286 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267679 (A062502 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155087.P16261663576084030470

/-! ## A155087.P16884316172385218065

`lt[A277894(n), A277894(A062502(n+1))]`
-/

namespace A155087.P16884316172385218065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277894 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277894 (A062502 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A155087.P16884316172385218065

/-! ## A155087.P5139914152044342459

`eq[A107286(A062502(n+1)), A289052(n+1)]`
-/

namespace A155087.P5139914152044342459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107286 (A062502 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289052 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155087.P5139914152044342459

/-!
# A155088: Numbers n such that n and prime(n) contain prime digits only.

The programs for A155088, there is no canonical definition to state claims against.
-/

/-! ## A155088.P6873300044941622983

`A000720(A167483(n+1))`
-/

namespace A155088.P6873300044941622983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A167483 (n + 1)).toNat

end

end A155088.P6873300044941622983

/-! ## A155088.P6457183089624718625

`A061395(or(1, A167483(n+1)))`
-/

namespace A155088.P6457183089624718625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (Int.lor 1 (A167483 (n + 1))).toNat

end

end A155088.P6457183089624718625

/-! ## A155088.P9768857953135253904

`∑{d}[A167483(n+1), A061395(#)]`
-/

namespace A155088.P9768857953135253904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167483 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A061395 d

end

end A155088.P9768857953135253904

/-! ## A155088.P2449641999446070505

`∩[A000720(A019546(n+1)), A046034(n+1)]`
-/

namespace A155088.P2449641999446070505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A019546 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046034 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155088.P2449641999446070505

/-!
# A155089: Primes p such that the largest digit of the concatenation of p and the p-th prime is either 1 or 9.

The programs for A155089, there is no canonical definition to state claims against.
-/

/-! ## A155089.P6051072843266732053

`A253969(lt[A337890(n+2), A358451(n+1)])`
-/

namespace A155089.P6051072843266732053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337890 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358451 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253969 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A155089.P6051072843266732053

/-!
# A155090: Composites k such that composite(k) is odd.

The programs for A155090, there is no canonical definition to state claims against.
-/

/-! ## A155090.P2552287325712115959

`filter[A073432(n+1), A066247(#)]`
-/

namespace A155090.P2552287325712115959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073432 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A155090.P2552287325712115959

/-! ## A155090.P16493686909034620786

`filter[A073432(n+2), A005171(#)]`
-/

namespace A155090.P16493686909034620786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073432 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A155090.P16493686909034620786

/-! ## A155090.P5365545786271568992

`lt[A339579(n+1), A181923(n+1)]`
-/

namespace A155090.P5365545786271568992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339579 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181923 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A155090.P5365545786271568992

/-! ## A155090.P11629413278567782279

`eq[A014237(n+1)%2, A055671(n)]`
-/

namespace A155090.P11629413278567782279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014237 (n + 1)) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A155090.P11629413278567782279

/-! ## A155090.P13833225075787570380

`∩[A002808(n+1), A073432(n+1)]`
-/

namespace A155090.P13833225075787570380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073432 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155090.P13833225075787570380

/-! ## A155090.P17470586928657299153

`∩[A018252(n+1), A073432(n+2)]`
-/

namespace A155090.P17470586928657299153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073432 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155090.P17470586928657299153

/-! ## A155090.P16044192164196861806

`∩[A073432(n+1), A141468(n+3)]`
-/

namespace A155090.P16044192164196861806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155090.P16044192164196861806

/-! ## A155090.P9232805185005925218

`∩[A018252(n+1), A047845(n+2)+n]`
-/

namespace A155090.P9232805185005925218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047845 (n + 2) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155090.P9232805185005925218

/-! ## A155090.P13531459811892964785

`∩[abs(2-A104275(n+1))+n, A018252(n+2)]`
-/

namespace A155090.P13531459811892964785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A104275 (n + 1)| + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A155090.P13531459811892964785

/-! ## A155090.P8353745355535839159

`lt[3, A354187(n+1)^(A018252(n+2)%2)]+1`
-/

namespace A155090.P8353745355535839159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A354187 (n + 1) : ℚ) ^ (Int.tmod (A018252 (n + 2)) 2 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A155090.P8353745355535839159

/-!
# A155091: Triangle read by rows. Signed version of A145362. Main diagonal positive, rest of the nonzero terms negative.

The programs for A155091, there is no canonical definition to state claims against.
-/

/-! ## A155091.P4969168228199466978

`or(T(n-1,k-1), T(n-2,k-1))` with `a(0)=1, a(1)=-1`
-/

namespace A155091.P4969168228199466978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n a =>
  Int.lor (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp2Left a n)

end

end A155091.P4969168228199466978

/-! ## A155091.P7161828707047073818

`floor(Δ[sqrt(T(n-1,k)+T(n-1,k-1))])` with `a(0)=0, a(1)=1`
-/

namespace A155091.P7161828707047073818
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  Real.sqrt (SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋

end

end A155091.P7161828707047073818

/-! ## A155091.P1942643218155804972

`floor(1/Δ[T(n-1,k)+T(n-1,k-1)])` with `a(0)=8, a(1)=9`
-/

namespace A155091.P1942643218155804972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8, 9] fun n f1 =>
  SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)⌋

end

end A155091.P1942643218155804972

/-! ## A155091.P2419232800772739128

`T(n-1,k)*T(n-1,k-1)+T(n-1,k-1)+T(n-2,k-1)` with `a(0)=1, a(1)=-1`
-/

namespace A155091.P2419232800772739128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n a =>
  SequenceMachineLib.triUp a n * SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2Left a n)

end

end A155091.P2419232800772739128

/-! ## A155091.P3592075112479372073

`T(n-2,k-1)-(1-T(n-1,k+1)*T(n-1,k+1))*(T(n-1,k)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A155091.P3592075112479372073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2Left a n - (1 - SequenceMachineLib.triUpRight a n * SequenceMachineLib.triUpRight a n) * (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A155091.P3592075112479372073

/-! ## A155091.P6717969719025085945

`T(n-2,k-1)-(1-T(n-2,k)*T(n-2,k))*(T(n-1,k)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A155091.P6717969719025085945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2Left a n - (1 - SequenceMachineLib.triUp2 a n * SequenceMachineLib.triUp2 a n) * (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A155091.P6717969719025085945

/-! ## A155091.P12728676136682243043

`T(n-1,k-1)-T(T(n-1,k-1), 2*col(n)+1-row(n))` with `a(0)=1`
-/

namespace A155091.P12728676136682243043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n) ((2 * SequenceMachineLib.triCol n + 1 : ℤ) - (SequenceMachineLib.triRow n : ℤ))

end

end A155091.P12728676136682243043

/-! ## A155091.P1510612243249663336

`(-(ceil(sqrt(8*n+9))%2))^(1-char[∑[n-1]])`
-/

namespace A155091.P1510612243249663336
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-Int.tmod ⌈Real.sqrt (8 * n + 9 : ℝ)⌉ 2 : ℚ) ^ (1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) : ℤ)

end

end A155091.P1510612243249663336

/-! ## A155091.P14315718768852345291

`floor(1/Δ[A113413(n)])`
-/

namespace A155091.P14315718768852345291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113413 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (f1 (n + 1) - f1 n : ℚ)⌋

end

end A155091.P14315718768852345291

/-! ## A155091.P13186952979782308981

`floor(ratio[A309557(n)])-1`
-/

namespace A155091.P13186952979782308981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309557 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋ - 1

end

end A155091.P13186952979782308981

/-!
# A155092: Matrix inverse of A155091.

The programs for A155092, there is no canonical definition to state claims against.
-/

/-! ## A155092.P14581839409971876229

`A111660(2*A095133(n+1))`
-/

namespace A155092.P14581839409971876229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111660 (2 * A095133 (n + 1)).toNat

end

end A155092.P14581839409971876229

/-! ## A155092.P15688256189975794195

`A095133(n+1)-A025466(A327805(n))`
-/

namespace A155092.P15688256189975794195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095133 (n + 1) - A025466 (A327805 n).toNat

end

end A155092.P15688256189975794195

/-! ## A155092.P10351103955059048242

`A295300(A095133(n+1)%A270339(n+4))`
-/

namespace A155092.P10351103955059048242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295300 (Int.tmod (A095133 (n + 1)) (A270339 (n + 4))).toNat

end

end A155092.P10351103955059048242

/-!
# A155093: Primes k such that the largest digit of the concatenation of k and the k-th prime is an even nonprime.

The programs for A155093, there is no canonical definition to state claims against.
-/

/-! ## A155093.P6552161532920154447

`A000040(lt[A376776(n+1), A257345(n)])`
-/

namespace A155093.P6552161532920154447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376776 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257345 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A155093.P6552161532920154447

/-! ## A155093.P3191733174904149374

`A352442(xor(n, A279730(n+3)))`
-/

namespace A155093.P3191733174904149374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352442 (Int.xor (n : ℤ) (A279730 (n + 3))).toNat

end

end A155093.P3191733174904149374

/-!
# A155095: Numbers k such that k^2 == -1 (mod 17).

The programs for A155095, the canonical program `A155095.P1620565032668509491` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155095 has offset 1).

The definition of A155095 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A155095.anchor (n : ℕ) (hn : 1 ≤ n) : A155095 n = (Nat.nth (fun k : ℕ => (k : ℤ) ^ 2 ≡ -1 [ZMOD 17]) (n - 1) : ℤ)` in `Proof.A155.A155095`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155095.P1620565032668509491

`a(n-2)+17` with `a(0)=4, a(1)=13`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155095

/-- `a(n-2)+17` -/
def P1620565032668509491.Spec : Prop :=
  ∀ n, (P1620565032668509491.a n : ℤ) = A155095 (n + 1)

theorem P1620565032668509491.correct : P1620565032668509491.Spec := by
  intro n
  simp only [A155095, Nat.add_sub_cancel]

end A155095

/-! ## A155095.P18189073189152004925

`ogf((4+9x+4x^2)/(1-x-x^2+x^3))`
-/

namespace A155095.P18189073189152004925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 9, 4] [1, -1, -1, 1] n

end

end A155095.P18189073189152004925

namespace A155095

/-- `ogf((4+9x+4x^2)/(1-x-x^2+x^3))` -/
def P18189073189152004925.Spec : Prop :=
  ∀ n, P18189073189152004925.a n = A155095 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18189073189152004925.correct : P18189073189152004925.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155095, Nat.add_sub_cancel, A155095.P18189073189152004925.a, A155095.P1620565032668509491.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155095

/-! ## A155095.P8691994945553921935

`(34*(n+1)+(-1)^(n+1)-17)/4`
-/

namespace A155095.P8691994945553921935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((34 * (n + 1) : ℤ) + (-1) ^ (n + 1) - 17 : ℚ) / 4

end

end A155095.P8691994945553921935

namespace A155095

/-- `(34*(n+1)+(-1)^(n+1)-17)/4` -/
def P8691994945553921935.Spec : Prop :=
  ∀ n, P8691994945553921935.a n = (A155095 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8691994945553921935.correct : P8691994945553921935.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A155095, Nat.add_sub_cancel, A155095.P8691994945553921935.a, A155095.P1620565032668509491.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h2 := ih m (by omega)
      simp only [A155095, Nat.add_sub_cancel, A155095.P8691994945553921935.a, A155095.P1620565032668509491.a, SequenceMachineLib.memo_apply] at h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h2 ⊢
      rw [← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A155095

/-! ## A155095.P10335184128486755208

`∑[8+n%2]-4`
-/

namespace A155095.P10335184128486755208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 + n % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 4

end

end A155095.P10335184128486755208

namespace A155095

/-- `∑[8+n%2]-4` -/
def P10335184128486755208.Spec : Prop :=
  ∀ n, P10335184128486755208.a n = A155095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10335184128486755208.correct : P10335184128486755208.Spec := by
  sequence_tactic Tactics.keepers_merged [A155095] [A155095.P10335184128486755208.f1, A155095.P10335184128486755208.a, A155095.P1620565032668509491.a] []

end A155095

/-! ## A155095.P4564460652469432841

`∑[10-gcd(2, n)]-4`
-/

namespace A155095.P4564460652469432841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - (Nat.gcd 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 4

end

end A155095.P4564460652469432841

namespace A155095

/-- `∑[10-gcd(2, n)]-4` -/
def P4564460652469432841.Spec : Prop :=
  ∀ n, P4564460652469432841.a n = A155095 (n + 1)

end A155095

/-! ## A155095.P4533694168193698339

`∑[and(1, n)+8]-4`
-/

namespace A155095.P4533694168193698339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n + 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 4

end

end A155095.P4533694168193698339

namespace A155095

/-- `∑[and(1, n)+8]-4` -/
def P4533694168193698339.Spec : Prop :=
  ∀ n, P4533694168193698339.a n = A155095 (n + 1)

end A155095

/-! ## A155095.P16539757930460480672

`∑[abs(a(n-2))]` with `a(0)=4, a(1)=9, a(2)=8`
-/

namespace A155095.P16539757930460480672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 9, 8] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155095.P16539757930460480672

namespace A155095

/-- `∑[abs(a(n-2))]` -/
def P16539757930460480672.Spec : Prop :=
  ∀ n, (P16539757930460480672.a n : ℤ) = A155095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16539757930460480672.correct : P16539757930460480672.Spec := by
  sequence_tactic Tactics.keepers_merged [A155095] [A155095.P16539757930460480672.f1, A155095.P16539757930460480672.a, A155095.P1620565032668509491.a] []

end A155095

/-! ## A155095.P13172328866948121065

`∑[17-a(n-1)]` with `a(0)=4, a(1)=9`
-/

namespace A155095.P13172328866948121065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 9] fun n f1 =>
  17 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155095.P13172328866948121065

namespace A155095

/-- `∑[17-a(n-1)]` -/
def P13172328866948121065.Spec : Prop :=
  ∀ n, P13172328866948121065.a n = A155095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13172328866948121065.correct : P13172328866948121065.Spec := by
  sequence_tactic Tactics.keepers_merged [A155095] [A155095.P13172328866948121065.f1, A155095.P13172328866948121065.a, A155095.P1620565032668509491.a] []

end A155095

/-! ## A155095.P12709985037989177196

`17*n-a(n-1)` with `a(0)=4`
-/

namespace A155095.P12709985037989177196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  (17 * n : ℤ) - a (n - 1)

end

end A155095.P12709985037989177196

namespace A155095

/-- `17*n-a(n-1)` -/
def P12709985037989177196.Spec : Prop :=
  ∀ n, P12709985037989177196.a n = A155095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12709985037989177196.correct : P12709985037989177196.Spec := by
  sequence_tactic Tactics.keepers_merged [A155095] [A155095.P12709985037989177196.a, A155095.P1620565032668509491.a] []

end A155095

/-! ## A155095.P16640157162515420175

`fp[round((2*n+1)/17)]`
-/

namespace A155095.P16640157162515420175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 * n + 1 : ℚ) / 17)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A155095.P16640157162515420175

namespace A155095

/-- `fp[round((2*n+1)/17)]` -/
def P16640157162515420175.Spec : Prop :=
  ∀ n, (P16640157162515420175.a n : ℤ) = A155095 (n + 1)

end A155095

/-! ## A155095.P7890917865247705925

`∑[∑[ogf((4+9x+4x^2)/(1+x))]]`
-/

namespace A155095.P7890917865247705925
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 9, 4] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155095.P7890917865247705925

namespace A155095

/-- `∑[∑[ogf((4+9x+4x^2)/(1+x))]]` -/
def P7890917865247705925.Spec : Prop :=
  ∀ n, P7890917865247705925.a n = A155095 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7890917865247705925.correct : P7890917865247705925.Spec := by
  sequence_tactic Tactics.keepers_merged [A155095] [A155095.P7890917865247705925.f2, A155095.P7890917865247705925.f1, A155095.P7890917865247705925.a, A155095.P1620565032668509491.a] []

end A155095

/-! ## A155095.P14064227322109136877

`8*n+4+∑[and(1, n)]`
-/

namespace A155095.P14064227322109136877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n + 4 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155095.P14064227322109136877

namespace A155095

/-- `8*n+4+∑[and(1, n)]` -/
def P14064227322109136877.Spec : Prop :=
  ∀ n, (P14064227322109136877.a n : ℤ) = A155095 (n + 1)

end A155095

/-! ## A155095.P1387115819423341886

`ceil(lcm(4, 2*n+1)+n/2)`
-/

namespace A155095.P1387115819423341886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lcm 4 (2 * n + 1) : ℚ) + (n : ℚ) / 2⌉

end

end A155095.P1387115819423341886

namespace A155095

/-- `ceil(lcm(4, 2*n+1)+n/2)` -/
def P1387115819423341886.Spec : Prop :=
  ∀ n, P1387115819423341886.a n = A155095 (n + 1)

end A155095

/-! ## A155095.P5372453840974844150

`round(cosh(log(Δ[(3*n)²]-n-1)))`
-/

namespace A155095.P5372453840974844150
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh (Real.log ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ) - 1 : ℝ)))

end

end A155095.P5372453840974844150

namespace A155095

/-- `round(cosh(log(Δ[(3*n)²]-n-1)))` -/
def P5372453840974844150.Spec : Prop :=
  ∀ n, P5372453840974844150.a n = A155095 (n + 1)

end A155095

/-! ## A155095.P9304199873977439642

`∑[A010732(n)]-4`
-/

namespace A155095.P9304199873977439642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010732 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 4

end

end A155095.P9304199873977439642

namespace A155095

/-- `∑[A010732(n)]-4` -/
def P9304199873977439642.Spec : Prop :=
  ∀ n, P9304199873977439642.a n = A155095 (n + 1)

end A155095

/-! ## A155095.P5652765169105712171

`∑[A109942(a(n-1))]` with `a(0)=4`
-/

namespace A155095.P5652765169105712171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  A109942 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155095.P5652765169105712171

namespace A155095

/-- `∑[A109942(a(n-1))]` -/
def P5652765169105712171.Spec : Prop :=
  ∀ n, P5652765169105712171.a n = A155095 (n + 1)

end A155095

/-! ## A155095.P5936319628139926195

`∑[A116667(a(n-1))]` with `a(0)=4`
-/

namespace A155095.P5936319628139926195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  A116667 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155095.P5936319628139926195

namespace A155095

/-- `∑[A116667(a(n-1))]` -/
def P5936319628139926195.Spec : Prop :=
  ∀ n, P5936319628139926195.a n = A155095 (n + 1)

end A155095

/-! ## A155095.P5901974075502993958

`∑[A231470(a(n-1))]` with `a(0)=4`
-/

namespace A155095.P5901974075502993958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  A231470 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155095.P5901974075502993958

namespace A155095

/-- `∑[A231470(a(n-1))]` -/
def P5901974075502993958.Spec : Prop :=
  ∀ n, P5901974075502993958.a n = A155095 (n + 1)

end A155095

/-! ## A155095.P11605487285972290047

`∑[A340222(a(n-1))]` with `a(0)=4`
-/

namespace A155095.P11605487285972290047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  A340222 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155095.P11605487285972290047

namespace A155095

/-- `∑[A340222(a(n-1))]` -/
def P11605487285972290047.Spec : Prop :=
  ∀ n, P11605487285972290047.a n = A155095 (n + 1)

end A155095

/-! ## A155095.P14566930355262657454

`floor(A173512(n)+n/2)`
-/

namespace A155095.P14566930355262657454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A173512 n : ℚ) + (n : ℚ) / 2⌋

end

end A155095.P14566930355262657454

namespace A155095

/-- `floor(A173512(n)+n/2)` -/
def P14566930355262657454.Spec : Prop :=
  ∀ n, P14566930355262657454.a n = A155095 (n + 1)

end A155095

/-!
# A155096: Numbers k such that k^2 == -1 (mod 29).

The programs for A155096, the canonical program `A155096.P17751544122654514715` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155096 has offset 1).

The definition of A155096 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A155096.anchor (n : ℕ) (hn : 1 ≤ n) : A155096 n = (Nat.nth (fun k : ℕ => (k : ℤ) ^ 2 ≡ -1 [ZMOD 29]) (n - 1) : ℤ)` in `Proof.A155.A155096`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155096.P17751544122654514715

`a(n-2)+29` with `a(0)=12, a(1)=17`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155096

/-- `a(n-2)+29` -/
def P17751544122654514715.Spec : Prop :=
  ∀ n, (P17751544122654514715.a n : ℤ) = A155096 (n + 1)

theorem P17751544122654514715.correct : P17751544122654514715.Spec := by
  intro n
  simp only [A155096, Nat.add_sub_cancel]

end A155096

/-! ## A155096.P15327870839796707606

`ogf((12+5x+12x^2)/(1-x-x^2+x^3))`
-/

namespace A155096.P15327870839796707606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, 5, 12] [1, -1, -1, 1] n

end

end A155096.P15327870839796707606

namespace A155096

/-- `ogf((12+5x+12x^2)/(1-x-x^2+x^3))` -/
def P15327870839796707606.Spec : Prop :=
  ∀ n, P15327870839796707606.a n = A155096 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15327870839796707606.correct : P15327870839796707606.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155096, Nat.add_sub_cancel, A155096.P15327870839796707606.a, A155096.P17751544122654514715.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155096

/-! ## A155096.P14154940787833483959

`∑[29-a(n-1)]` with `a(0)=12, a(1)=5`
-/

namespace A155096.P14154940787833483959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [12, 5] fun n f1 =>
  29 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155096.P14154940787833483959

namespace A155096

/-- `∑[29-a(n-1)]` -/
def P14154940787833483959.Spec : Prop :=
  ∀ n, P14154940787833483959.a n = A155096 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14154940787833483959.correct : P14154940787833483959.Spec := by
  sequence_tactic Tactics.keepers_merged [A155096] [A155096.P14154940787833483959.f1, A155096.P14154940787833483959.a, A155096.P17751544122654514715.a] []

end A155096

/-! ## A155096.P5616783256339759155

`29*n-a(n-1)` with `a(0)=12`
-/

namespace A155096.P5616783256339759155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [12] fun n a =>
  (29 * n : ℤ) - a (n - 1)

end

end A155096.P5616783256339759155

namespace A155096

/-- `29*n-a(n-1)` -/
def P5616783256339759155.Spec : Prop :=
  ∀ n, P5616783256339759155.a n = A155096 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5616783256339759155.correct : P5616783256339759155.Spec := by
  sequence_tactic Tactics.keepers_merged [A155096] [A155096.P5616783256339759155.a, A155096.P17751544122654514715.a] []

end A155096

/-! ## A155096.P12682787653913514076

`∑[xor(1, A040139(n)+1)]`
-/

namespace A155096.P12682787653913514076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A040139 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155096.P12682787653913514076

namespace A155096

/-- `∑[xor(1, A040139(n)+1)]` -/
def P12682787653913514076.Spec : Prop :=
  ∀ n, P12682787653913514076.a n = A155096 (n + 1)

end A155096

/-! ## A155096.P15974746732529572820

`∑[A040135(n)]-∑[n%2]`
-/

namespace A155096.P15974746732529572820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040135 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A155096.P15974746732529572820

namespace A155096

/-- `∑[A040135(n)]-∑[n%2]` -/
def P15974746732529572820.Spec : Prop :=
  ∀ n, P15974746732529572820.a n = A155096 (n + 1)

end A155096

/-! ## A155096.P9618076338646794816

`A248474(n+1)-A028242(n)`
-/

namespace A155096.P9618076338646794816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248474 (n + 1) - A028242 n

end

end A155096.P9618076338646794816

namespace A155096

/-- `A248474(n+1)-A028242(n)` -/
def P9618076338646794816.Spec : Prop :=
  ∀ n, P9618076338646794816.a n = A155096 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9618076338646794816.correct : P9618076338646794816.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155096] [A155096.P9618076338646794816.a, A155096.P17751544122654514715.a] [A028242, A028242.P334475472552892041.a, A248474, A248474.P7394030702355487542.a]

end A155096

/-! ## A155096.P6137446285120894737

`A272100(n+1)-A007494(n)`
-/

namespace A155096.P6137446285120894737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272100 (n + 1) - A007494 n

end

end A155096.P6137446285120894737

namespace A155096

/-- `A272100(n+1)-A007494(n)` -/
def P6137446285120894737.Spec : Prop :=
  ∀ n, P6137446285120894737.a n = A155096 (n + 1)

end A155096

/-! ## A155096.P7856056733536260962

`A272100(n+1)-comp[A016777(n)]`
-/

namespace A155096.P7856056733536260962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272100 (n + 1) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A155096.P7856056733536260962

namespace A155096

/-- `A272100(n+1)-comp[A016777(n)]` -/
def P7856056733536260962.Spec : Prop :=
  ∀ n, P7856056733536260962.a n = A155096 (n + 1)

end A155096

/-! ## A155096.P3540804974968494252

`A158803(n+1)-A092242(n+1)`
-/

namespace A155096.P3540804974968494252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158803 (n + 1) - A092242 (n + 1)

end

end A155096.P3540804974968494252

namespace A155096

/-- `A158803(n+1)-A092242(n+1)` -/
def P3540804974968494252.Spec : Prop :=
  ∀ n, P3540804974968494252.a n = A155096 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3540804974968494252.correct : P3540804974968494252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155096] [A155096.P3540804974968494252.a, A155096.P17751544122654514715.a] [A092242, A092242.P17412425220549431758.a, A158803, A158803.P1606808208767845752.a]

end A155096

/-! ## A155096.P6099232262219918810

`A270296(n+1)-A164131(n+1)`
-/

namespace A155096.P6099232262219918810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270296 (n + 1) - A164131 (n + 1)

end

end A155096.P6099232262219918810

namespace A155096

/-- `A270296(n+1)-A164131(n+1)` -/
def P6099232262219918810.Spec : Prop :=
  ∀ n, P6099232262219918810.a n = A155096 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6099232262219918810.correct : P6099232262219918810.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155096] [A155096.P6099232262219918810.a, A155096.P17751544122654514715.a] [A164131, A164131.P5745600518702844297.a, A270296, A270296.P17548243857982245723.a, A001651, A001651.P13723075172717705446.a]

end A155096

/-! ## A155096.P11041679029196383108

`12*n+A168210(n+2)-A110654(n+1)`
-/

namespace A155096.P11041679029196383108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (12 * n : ℤ) + (A168210 (n + 2) - A110654 (n + 1))

end

end A155096.P11041679029196383108

namespace A155096

/-- `12*n+A168210(n+2)-A110654(n+1)` -/
def P11041679029196383108.Spec : Prop :=
  ∀ n, P11041679029196383108.a n = A155096 (n + 1)

end A155096

/-! ## A155096.P15091924191206545846

`∑[A040236(2*n)]-A047341(n+1)`
-/

namespace A155096.P15091924191206545846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040236 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A047341 (n + 1)

end

end A155096.P15091924191206545846

namespace A155096

/-- `∑[A040236(2*n)]-A047341(n+1)` -/
def P15091924191206545846.Spec : Prop :=
  ∀ n, P15091924191206545846.a n = A155096 (n + 1)

end A155096

/-! ## A155096.P923737743222930824

`A315707(A047221(n+1))`
-/

namespace A155096.P923737743222930824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315707 (A047221 (n + 1)).toNat

end

end A155096.P923737743222930824

namespace A155096

/-- `A315707(A047221(n+1))` -/
def P923737743222930824.Spec : Prop :=
  ∀ n, P923737743222930824.a n = A155096 (n + 1)

end A155096

/-! ## A155096.P12061443620845552391

`A158803(n+1)-A166519(A166519(n)+n)`
-/

namespace A155096.P12061443620845552391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158803 (n + 1) - A166519 (A166519 n + (n : ℤ)).toNat

end

end A155096.P12061443620845552391

namespace A155096

/-- `A158803(n+1)-A166519(A166519(n)+n)` -/
def P12061443620845552391.Spec : Prop :=
  ∀ n, P12061443620845552391.a n = A155096 (n + 1)

end A155096

/-! ## A155096.P1134249960178451498

`A047621(A047621(n+1)-n)+A047209(n+1)`
-/

namespace A155096.P1134249960178451498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047621 (A047621 (n + 1) - (n : ℤ)).toNat + A047209 (n + 1)

end

end A155096.P1134249960178451498

namespace A155096

/-- `A047621(A047621(n+1)-n)+A047209(n+1)` -/
def P1134249960178451498.Spec : Prop :=
  ∀ n, P1134249960178451498.a n = A155096 (n + 1)

end A155096

/-! ## A155096.P7562327820507388583

`∑[A010209(4*n)]`
-/

namespace A155096.P7562327820507388583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010209 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155096.P7562327820507388583

namespace A155096

/-- `∑[A010209(4*n)]` -/
def P7562327820507388583.Spec : Prop :=
  ∀ n, P7562327820507388583.a n = A155096 (n + 1)

end A155096

/-! ## A155096.P14329013186472979781

`A008585(A156638(n+1))+A014601(n)-n`
-/

namespace A155096.P14329013186472979781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 (A156638 (n + 1)).toNat + (A014601 n - (n : ℤ))

end

end A155096.P14329013186472979781

namespace A155096

/-- `A008585(A156638(n+1))+A014601(n)-n` -/
def P14329013186472979781.Spec : Prop :=
  ∀ n, P14329013186472979781.a n = A155096 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14329013186472979781.correct : P14329013186472979781.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155096] [A155096.P14329013186472979781.a, A155096.P17751544122654514715.a] [A008585, A008585.P13732812384316341435.a, A014601, A014601.P15167012504094999713.a, A156638, A156638.P14018531804375866489.a]

end A155096

/-! ## A155096.P17000277922733654140

`A298793(A090773(n+1))`
-/

namespace A155096.P17000277922733654140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298793 (A090773 (n + 1)).toNat

end

end A155096.P17000277922733654140

namespace A155096

/-- `A298793(A090773(n+1))` -/
def P17000277922733654140.Spec : Prop :=
  ∀ n, P17000277922733654140.a n = A155096 (n + 1)

end A155096

/-! ## A155096.P9874284159996993975

`A311554(A285440(n+1))`
-/

namespace A155096.P9874284159996993975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311554 (A285440 (n + 1)).toNat

end

end A155096.P9874284159996993975

namespace A155096

/-- `A311554(A285440(n+1))` -/
def P9874284159996993975.Spec : Prop :=
  ∀ n, P9874284159996993975.a n = A155096 (n + 1)

end A155096

/-!
# A155097: Numbers k such that k^2 == -1 (mod 37).

The programs for A155097, the canonical program `A155097.P12460899812211951792` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155097 has offset 1).

The definition of A155097 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A155097.anchor (n : ℕ) (hn : 1 ≤ n) : A155097 n = (Nat.nth (fun k : ℕ => (k : ℤ) ^ 2 ≡ -1 [ZMOD 37]) (n - 1) : ℤ)` in `Proof.A155.A155097`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155097.P12460899812211951792

`a(n-2)+37` with `a(0)=6, a(1)=31`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155097

/-- `a(n-2)+37` -/
def P12460899812211951792.Spec : Prop :=
  ∀ n, (P12460899812211951792.a n : ℤ) = A155097 (n + 1)

theorem P12460899812211951792.correct : P12460899812211951792.Spec := by
  intro n
  simp only [A155097, Nat.add_sub_cancel]

end A155097

/-! ## A155097.P2819623096354915791

`ogf((6+25x+6x^2)/(1-x-x^2+x^3))`
-/

namespace A155097.P2819623096354915791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 25, 6] [1, -1, -1, 1] n

end

end A155097.P2819623096354915791

namespace A155097

/-- `ogf((6+25x+6x^2)/(1-x-x^2+x^3))` -/
def P2819623096354915791.Spec : Prop :=
  ∀ n, P2819623096354915791.a n = A155097 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2819623096354915791.correct : P2819623096354915791.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A155097, Nat.add_sub_cancel, A155097.P2819623096354915791.a, A155097.P12460899812211951792.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A155097

/-! ## A155097.P18385706481452888415

`6*(-1)^(n+2)+37*floor((n+1)/2)`
-/

namespace A155097.P18385706481452888415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (-1) ^ (n + 2) + 37 * ⌊(n + 1 : ℚ) / 2⌋

end

end A155097.P18385706481452888415

namespace A155097

/-- `6*(-1)^(n+2)+37*floor((n+1)/2)` -/
def P18385706481452888415.Spec : Prop :=
  ∀ n, P18385706481452888415.a n = A155097 (n + 1)

end A155097

/-! ## A155097.P2613661128063102862

`∑[floor(a(n-2))]` with `a(0)=6, a(1)=25, a(2)=12`

`floor` is left out, it is the identity on integers.
-/

namespace A155097.P2613661128063102862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 25, 12] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155097.P2613661128063102862

namespace A155097

/-- `∑[floor(a(n-2))]` -/
def P2613661128063102862.Spec : Prop :=
  ∀ n, (P2613661128063102862.a n : ℤ) = A155097 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2613661128063102862.correct : P2613661128063102862.Spec := by
  sequence_tactic Tactics.keepers_merged [A155097] [A155097.P2613661128063102862.f1, A155097.P2613661128063102862.a, A155097.P12460899812211951792.a] []

end A155097

/-! ## A155097.P1480907851875524684

`∑[37-a(n-1)]` with `a(0)=6, a(1)=25`
-/

namespace A155097.P1480907851875524684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6, 25] fun n f1 =>
  37 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155097.P1480907851875524684

namespace A155097

/-- `∑[37-a(n-1)]` -/
def P1480907851875524684.Spec : Prop :=
  ∀ n, P1480907851875524684.a n = A155097 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1480907851875524684.correct : P1480907851875524684.Spec := by
  sequence_tactic Tactics.keepers_merged [A155097] [A155097.P1480907851875524684.f1, A155097.P1480907851875524684.a, A155097.P12460899812211951792.a] []

end A155097

/-! ## A155097.P6919736195324688281

`37*n-a(n-1)` with `a(0)=6`
-/

namespace A155097.P6919736195324688281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  (37 * n : ℤ) - a (n - 1)

end

end A155097.P6919736195324688281

namespace A155097

/-- `37*n-a(n-1)` -/
def P6919736195324688281.Spec : Prop :=
  ∀ n, P6919736195324688281.a n = A155097 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6919736195324688281.correct : P6919736195324688281.Spec := by
  sequence_tactic Tactics.keepers_merged [A155097] [A155097.P6919736195324688281.a, A155097.P12460899812211951792.a] []

end A155097

/-! ## A155097.P7847743672604432137

`∑[A249114(a(n-1))]` with `a(0)=6`
-/

namespace A155097.P7847743672604432137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  A249114 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155097.P7847743672604432137

namespace A155097

/-- `∑[A249114(a(n-1))]` -/
def P7847743672604432137.Spec : Prop :=
  ∀ n, P7847743672604432137.a n = A155097 (n + 1)

end A155097

/-! ## A155097.P16985758700516100230

`A206526(n+1)%A053742(n)`
-/

namespace A155097.P16985758700516100230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A206526 (n + 1)) (A053742 n)

end

end A155097.P16985758700516100230

namespace A155097

/-- `A206526(n+1)%A053742(n)` -/
def P16985758700516100230.Spec : Prop :=
  ∀ n, P16985758700516100230.a n = A155097 (n + 1)

end A155097

/-! ## A155097.P15043883018631800139

`A157116(n+1)%A206526(n+1)`
-/

namespace A155097.P15043883018631800139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157116 (n + 1)) (A206526 (n + 1))

end

end A155097.P15043883018631800139

namespace A155097

/-- `A157116(n+1)%A206526(n+1)` -/
def P15043883018631800139.Spec : Prop :=
  ∀ n, P15043883018631800139.a n = A155097 (n + 1)

end A155097

/-! ## A155097.P1272445182802116107

`A315332(A047336(n+1))`
-/

namespace A155097.P1272445182802116107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315332 (A047336 (n + 1)).toNat

end

end A155097.P1272445182802116107

namespace A155097

/-- `A315332(A047336(n+1))` -/
def P1272445182802116107.Spec : Prop :=
  ∀ n, P1272445182802116107.a n = A155097 (n + 1)

end A155097

/-! ## A155097.P17126840252467216374

`A020725(A169610(n+1))`
-/

namespace A155097.P17126840252467216374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A169610 (n + 1)).toNat

end

end A155097.P17126840252467216374

namespace A155097

/-- `A020725(A169610(n+1))` -/
def P17126840252467216374.Spec : Prop :=
  ∀ n, P17126840252467216374.a n = A155097 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17126840252467216374.correct : P17126840252467216374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A155097] [A155097.P17126840252467216374.a, A155097.P12460899812211951792.a] [A020725, A020725.P9662279067013051637.a, A169610, A169610.P8290148996841071506.a]

end A155097

/-!
# A155098: Numbers k such that k^2 == -1 (mod 41).

The programs for A155098, the canonical program `A155098.P6254847933335124224` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A155098 has offset 1).

The definition of A155098 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A155098.anchor (n : ℕ) (hn : 1 ≤ n) : A155098 n = (Nat.nth (fun k : ℕ => (k : ℤ) ^ 2 ≡ -1 [ZMOD 41]) (n - 1) : ℤ)` in `Proof.A155.A155098`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A155098.P6254847933335124224

`a(n-2)+41` with `a(0)=9, a(1)=32`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A155098

/-- `a(n-2)+41` -/
def P6254847933335124224.Spec : Prop :=
  ∀ n, (P6254847933335124224.a n : ℤ) = A155098 (n + 1)

theorem P6254847933335124224.correct : P6254847933335124224.Spec := by
  intro n
  simp only [A155098, Nat.add_sub_cancel]

end A155098

/-! ## A155098.P10719234558872332489

`9*(-1)^(n+2)+41*floor((n+1)/2)`
-/

namespace A155098.P10719234558872332489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * (-1) ^ (n + 2) + 41 * ⌊(n + 1 : ℚ) / 2⌋

end

end A155098.P10719234558872332489

namespace A155098

/-- `9*(-1)^(n+2)+41*floor((n+1)/2)` -/
def P10719234558872332489.Spec : Prop :=
  ∀ n, P10719234558872332489.a n = A155098 (n + 1)

end A155098

/-! ## A155098.P2075846586850417710

`∑[floor(a(n-2))]` with `a(0)=9, a(1)=23, a(2)=18`

`floor` is left out, it is the identity on integers.
-/

namespace A155098.P2075846586850417710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [9, 23, 18] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155098.P2075846586850417710

namespace A155098

/-- `∑[floor(a(n-2))]` -/
def P2075846586850417710.Spec : Prop :=
  ∀ n, (P2075846586850417710.a n : ℤ) = A155098 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2075846586850417710.correct : P2075846586850417710.Spec := by
  sequence_tactic Tactics.keepers_merged [A155098] [A155098.P2075846586850417710.f1, A155098.P2075846586850417710.a, A155098.P6254847933335124224.a] []

end A155098

/-! ## A155098.P7938073262575788209

`∑[41-a(n-1)]` with `a(0)=9, a(1)=23`
-/

namespace A155098.P7938073262575788209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [9, 23] fun n f1 =>
  41 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A155098.P7938073262575788209

namespace A155098

/-- `∑[41-a(n-1)]` -/
def P7938073262575788209.Spec : Prop :=
  ∀ n, P7938073262575788209.a n = A155098 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7938073262575788209.correct : P7938073262575788209.Spec := by
  sequence_tactic Tactics.keepers_merged [A155098] [A155098.P7938073262575788209.f1, A155098.P7938073262575788209.a, A155098.P6254847933335124224.a] []

end A155098

/-! ## A155098.P7120152918963444562

`41*n-a(n-1)` with `a(0)=9`
-/

namespace A155098.P7120152918963444562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  (41 * n : ℤ) - a (n - 1)

end

end A155098.P7120152918963444562

namespace A155098

/-- `41*n-a(n-1)` -/
def P7120152918963444562.Spec : Prop :=
  ∀ n, P7120152918963444562.a n = A155098 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7120152918963444562.correct : P7120152918963444562.Spec := by
  sequence_tactic Tactics.keepers_merged [A155098] [A155098.P7120152918963444562.a, A155098.P6254847933335124224.a] []

end A155098

/-! ## A155098.P710123095386559301

`A312938(A063289(n+3))`
-/

namespace A155098.P710123095386559301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A312938 (A063289 (n + 3)).toNat

end

end A155098.P710123095386559301

namespace A155098

/-- `A312938(A063289(n+3))` -/
def P710123095386559301.Spec : Prop :=
  ∀ n, P710123095386559301.a n = A155098 (n + 1)

end A155098

/-! ## A155098.P10386206842933403881

`A316055(4*n+2)`
-/

namespace A155098.P10386206842933403881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316055 (4 * n + 2)

end

end A155098.P10386206842933403881

namespace A155098

/-- `A316055(4*n+2)` -/
def P10386206842933403881.Spec : Prop :=
  ∀ n, P10386206842933403881.a n = A155098 (n + 1)

end A155098

/-!
# A155099: Third column of A155092.

The programs for A155099, there is no canonical definition to state claims against.
-/

/-! ## A155099.P9248693073874478116

`A155092(∑[n+2]+4)`
-/

namespace A155099.P9248693073874478116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155092 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A155099.P9248693073874478116

/-! ## A155099.P6827384482052718449

`A004001(A079408((n+1)*2*n))`
-/

namespace A155099.P6827384482052718449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004001 (A079408 ((n + 1) * (2 * n))).toNat

end

end A155099.P6827384482052718449

/-! ## A155099.P2465720387270157790

`A232746(A005317(n))`
-/

namespace A155099.P2465720387270157790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232746 (A005317 n).toNat

end

end A155099.P2465720387270157790

/-! ## A155099.P17691492722720030616

`A206718(A054151(n))`
-/

namespace A155099.P17691492722720030616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206718 (A054151 n).toNat

end

end A155099.P17691492722720030616

/-! ## A155099.P13744484634415767699

`A225687(A045627(n))`
-/

namespace A155099.P13744484634415767699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225687 (A045627 n).toNat

end

end A155099.P13744484634415767699

