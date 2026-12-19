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
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C051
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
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
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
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
import Seq.B011.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A175600: Primes of form 4k+1 where k is a Pythagorean prime.

The programs for A175600, there is no canonical definition to state claims against.
-/

/-! ## A175600.P2231747857701037554

`p?[4*p?[4*n+1]+1]`
-/

namespace A175600.P2231747857701037554
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A175600.P2231747857701037554

/-! ## A175600.P9665579038607193947

`p?[1-A220861(n+2)]`
-/

namespace A175600.P9665579038607193947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A220861 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A175600.P9665579038607193947

/-! ## A175600.P3330837207986787455

`1+4*A113601(n+1)`
-/

namespace A175600.P3330837207986787455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 4 * A113601 (n + 1)

end

end A175600.P3330837207986787455

/-! ## A175600.P3433523867669529748

`p?[2*A294091(n+1)-1]`
-/

namespace A175600.P3433523867669529748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A294091 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A175600.P3433523867669529748

/-! ## A175600.P7851248741200358491

`p?[4*A002144(n+1)+1]`
-/

namespace A175600.P7851248741200358491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002144 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A175600.P7851248741200358491

/-!
# A175601: a(n) = 7*(10^n - 9).

The programs for A175601, the canonical program `A175601.P12307129743606923055` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175601 has offset 1).

The definition of A175601 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*(10^(n+1)-9)` (program `A175601.P12307129743606923055`, by `A175601.P12307129743606923055.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175601.P7909408114228220665

`ogf((7+560x)/(1-11x+10x^2))`
-/

namespace A175601.P7909408114228220665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 560] [1, -11, 10] n

end

end A175601.P7909408114228220665

namespace A175601

/-- `ogf((7+560x)/(1-11x+10x^2))` -/
def P7909408114228220665.Spec : Prop :=
  ∀ n, P7909408114228220665.a n = A175601 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7909408114228220665.correct : P7909408114228220665.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A175601, Nat.add_sub_cancel, A175601.P7909408114228220665.a, A175601.P12307129743606923055.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A175601

/-! ## A175601.P12307129743606923055

`7*(10^(n+1)-9)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175601

/-- `7*(10^(n+1)-9)` -/
def P12307129743606923055.Spec : Prop :=
  ∀ n, P12307129743606923055.a n = A175601 (n + 1)

theorem P12307129743606923055.correct : P12307129743606923055.Spec := by
  intro n
  simp only [A175601, Nat.add_sub_cancel]

end A175601

/-! ## A175601.P10002336145224860875

`11*a(n-1)-10*a(n-2)` with `a(0)=7, a(1)=637`
-/

namespace A175601.P10002336145224860875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 637] fun n a =>
  11 * a (n - 1) - 10 * a (n - 2)

end

end A175601.P10002336145224860875

namespace A175601

/-- `11*a(n-1)-10*a(n-2)` -/
def P10002336145224860875.Spec : Prop :=
  ∀ n, P10002336145224860875.a n = A175601 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P10002336145224860875.correct : P10002336145224860875.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A175601, Nat.add_sub_cancel, A175601.P10002336145224860875.a, A175601.P12307129743606923055.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A175601, Nat.add_sub_cancel, A175601.P10002336145224860875.a, A175601.P12307129743606923055.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A175601

/-! ## A175601.P13463183965415599620

`∑[lcm(9, 10*a(n-1))]` with `a(0)=7`
-/

namespace A175601.P13463183965415599620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7] fun n f1 =>
  Nat.lcm 9 (10 * f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175601.P13463183965415599620

namespace A175601

/-- `∑[lcm(9, 10*a(n-1))]` -/
def P13463183965415599620.Spec : Prop :=
  ∀ n, (P13463183965415599620.a n : ℤ) = A175601 (n + 1)

end A175601

/-! ## A175601.P16641545804558430194

`A177114(n+1)+A177114(n+1)-A170955(n+1)`
-/

namespace A175601.P16641545804558430194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177114 (n + 1) + (A177114 (n + 1) - A170955 (n + 1))

end

end A175601.P16641545804558430194

namespace A175601

/-- `A177114(n+1)+A177114(n+1)-A170955(n+1)` -/
def P16641545804558430194.Spec : Prop :=
  ∀ n, P16641545804558430194.a n = A175601 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16641545804558430194.correct : P16641545804558430194.Spec := by
  intro n
  simp only [A175601, Nat.add_sub_cancel, A175601.P16641545804558430194.a, A175601.P12307129743606923055.a, A170955, A170955.P2957400710442398076.a, A177114, A177114.P5452810173761328659.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A175601

/-!
# A175602: a(n) = 8*(10^n - 3).

The programs for A175602, the canonical program `A175602.P13831249186335419417` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175602 has offset 1).

The definition of A175602 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*(10^(n+1)-3)` (program `A175602.P13831249186335419417`, by `A175602.P13831249186335419417.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175602.P8880950638843470873

`ogf((56+160x)/(1-11x+10x^2))`
-/

namespace A175602.P8880950638843470873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [56, 160] [1, -11, 10] n

end

end A175602.P8880950638843470873

namespace A175602

/-- `ogf((56+160x)/(1-11x+10x^2))` -/
def P8880950638843470873.Spec : Prop :=
  ∀ n, P8880950638843470873.a n = A175602 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8880950638843470873.correct : P8880950638843470873.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A175602, Nat.add_sub_cancel, A175602.P8880950638843470873.a, A175602.P13831249186335419417.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A175602

/-! ## A175602.P13831249186335419417

`8*(10^(n+1)-3)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175602

/-- `8*(10^(n+1)-3)` -/
def P13831249186335419417.Spec : Prop :=
  ∀ n, P13831249186335419417.a n = A175602 (n + 1)

theorem P13831249186335419417.correct : P13831249186335419417.Spec := by
  intro n
  simp only [A175602, Nat.add_sub_cancel]

end A175602

/-! ## A175602.P2474455412868180145

`11*a(n-1)-10*a(n-2)` with `a(0)=56, a(1)=776`
-/

namespace A175602.P2474455412868180145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [56, 776] fun n a =>
  11 * a (n - 1) - 10 * a (n - 2)

end

end A175602.P2474455412868180145

namespace A175602

/-- `11*a(n-1)-10*a(n-2)` -/
def P2474455412868180145.Spec : Prop :=
  ∀ n, P2474455412868180145.a n = A175602 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P2474455412868180145.correct : P2474455412868180145.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A175602, Nat.add_sub_cancel, A175602.P2474455412868180145.a, A175602.P13831249186335419417.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A175602, Nat.add_sub_cancel, A175602.P2474455412868180145.a, A175602.P13831249186335419417.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A175602

/-! ## A175602.P7014425601554007650

`lcm(8, 3-10^(n+1))`
-/

namespace A175602.P7014425601554007650
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 8 (3 - (10 ^ (n + 1) : ℤ))

end

end A175602.P7014425601554007650

namespace A175602

/-- `lcm(8, 3-10^(n+1))` -/
def P7014425601554007650.Spec : Prop :=
  ∀ n, (P7014425601554007650.a n : ℤ) = A175602 (n + 1)

end A175602

/-! ## A175602.P16448030611973761371

`6*(∑[10*a(n-1)]-1)-10` with `a(0)=12`
-/

namespace A175602.P16448030611973761371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [12] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1) - 10

end

end A175602.P16448030611973761371

namespace A175602

/-- `6*(∑[10*a(n-1)]-1)-10` -/
def P16448030611973761371.Spec : Prop :=
  ∀ n, P16448030611973761371.a n = A175602 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16448030611973761371.correct : P16448030611973761371.Spec := by
  sequence_tactic Tactics.offset_window_closers [A175602] [A175602.P16448030611973761371.f1, A175602.P16448030611973761371.a, A175602.P13831249186335419417.a] []

end A175602

/-! ## A175602.P14319492252156850975

`A175603(n+1)+16`
-/

namespace A175602.P14319492252156850975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175603 (n + 1) + 16

end

end A175602.P14319492252156850975

namespace A175602

/-- `A175603(n+1)+16` -/
def P14319492252156850975.Spec : Prop :=
  ∀ n, P14319492252156850975.a n = A175602 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14319492252156850975.correct : P14319492252156850975.Spec := by
  intro n
  simp only [A175602, Nat.add_sub_cancel, A175602.P14319492252156850975.a, A175602.P13831249186335419417.a, A175603, A175603.P15994713667527612193.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A175602

/-! ## A175602.P17418976974158996068

`Δ[A002282(n+1)]-24`
-/

namespace A175602.P17418976974158996068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002282 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 24

end

end A175602.P17418976974158996068

namespace A175602

/-- `Δ[A002282(n+1)]-24` -/
def P17418976974158996068.Spec : Prop :=
  ∀ n, P17418976974158996068.a n = A175602 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17418976974158996068.correct : P17418976974158996068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175602] [A175602.P17418976974158996068.f1, A175602.P17418976974158996068.a, A175602.P13831249186335419417.a] [A002282, A002282.P11594694327652366288.a]

end A175602

/-! ## A175602.P16140319218420372854

`Δ[A173810(n+1)]-24`
-/

namespace A175602.P16140319218420372854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 24

end

end A175602.P16140319218420372854

namespace A175602

/-- `Δ[A173810(n+1)]-24` -/
def P16140319218420372854.Spec : Prop :=
  ∀ n, P16140319218420372854.a n = A175602 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16140319218420372854.correct : P16140319218420372854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175602] [A175602.P16140319218420372854.f1, A175602.P16140319218420372854.a, A175602.P13831249186335419417.a] [A173810, A173810.P6540871740987554199.a]

end A175602

/-! ## A175602.P7696134943971112652

`A177079(n+1)+A086947(n+1)`
-/

namespace A175602.P7696134943971112652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177079 (n + 1) + A086947 (n + 1)

end

end A175602.P7696134943971112652

namespace A175602

/-- `A177079(n+1)+A086947(n+1)` -/
def P7696134943971112652.Spec : Prop :=
  ∀ n, P7696134943971112652.a n = A175602 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7696134943971112652.correct : P7696134943971112652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175602] [A175602.P7696134943971112652.a, A175602.P13831249186335419417.a] [A086947, A086947.P13867445499297307631.a, A177079, A177079.P2376175718702476342.a]

end A175602

/-! ## A175602.P2425145028059183620

`4*A177108(n+1)/2`
-/

namespace A175602.P2425145028059183620
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A177108 (n + 1) : ℚ) / 2

end

end A175602.P2425145028059183620

namespace A175602

/-- `4*A177108(n+1)/2` -/
def P2425145028059183620.Spec : Prop :=
  ∀ n, P2425145028059183620.a n = (A175602 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2425145028059183620.correct : P2425145028059183620.Spec := by
  intro n
  simp only [A175602, Nat.add_sub_cancel, A175602.P2425145028059183620.a, A175602.P13831249186335419417.a, A177108, A177108.P13190284186003191451.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A175602

/-!
# A175603: a(n) = 8*(10^n-5).

The programs for A175603, the canonical program `A175603.P15994713667527612193` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175603 has offset 1).

The definition of A175603 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*(10^(n+1)-5)` (program `A175603.P15994713667527612193`, by `A175603.P15994713667527612193.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175603.P6375763863162866146

`ogf((40+320x)/(1-11x+10x^2))`
-/

namespace A175603.P6375763863162866146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [40, 320] [1, -11, 10] n

end

end A175603.P6375763863162866146

namespace A175603

/-- `ogf((40+320x)/(1-11x+10x^2))` -/
def P6375763863162866146.Spec : Prop :=
  ∀ n, P6375763863162866146.a n = A175603 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6375763863162866146.correct : P6375763863162866146.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A175603, Nat.add_sub_cancel, A175603.P6375763863162866146.a, A175603.P15994713667527612193.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A175603

/-! ## A175603.P15994713667527612193

`8*(10^(n+1)-5)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175603

/-- `8*(10^(n+1)-5)` -/
def P15994713667527612193.Spec : Prop :=
  ∀ n, P15994713667527612193.a n = A175603 (n + 1)

theorem P15994713667527612193.correct : P15994713667527612193.Spec := by
  intro n
  simp only [A175603, Nat.add_sub_cancel]

end A175603

/-! ## A175603.P4681268571333688809

`lcm(8, 5-10^(n+1))`
-/

namespace A175603.P4681268571333688809
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 8 (5 - (10 ^ (n + 1) : ℤ))

end

end A175603.P4681268571333688809

namespace A175603

/-- `lcm(8, 5-10^(n+1))` -/
def P4681268571333688809.Spec : Prop :=
  ∀ n, (P4681268571333688809.a n : ℤ) = A175603 (n + 1)

end A175603

/-! ## A175603.P9607952542485312853

`10*(a(n-1)+36)` with `a(0)=40`
-/

namespace A175603.P9607952542485312853
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [40] fun n a =>
  10 * (a (n - 1) + 36)

end

end A175603.P9607952542485312853

namespace A175603

/-- `10*(a(n-1)+36)` -/
def P9607952542485312853.Spec : Prop :=
  ∀ n, (P9607952542485312853.a n : ℤ) = A175603 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P9607952542485312853.correct : P9607952542485312853.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A175603, Nat.add_sub_cancel, A175603.P9607952542485312853.a, A175603.P15994713667527612193.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A175603, Nat.add_sub_cancel, A175603.P9607952542485312853.a, A175603.P15994713667527612193.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A175603

/-! ## A175603.P2540102457511719935

`A198973(n+1)-39`
-/

namespace A175603.P2540102457511719935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198973 (n + 1) - 39

end

end A175603.P2540102457511719935

namespace A175603

/-- `A198973(n+1)-39` -/
def P2540102457511719935.Spec : Prop :=
  ∀ n, P2540102457511719935.a n = A175603 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2540102457511719935.correct : P2540102457511719935.Spec := by
  intro n
  simp only [A175603, Nat.add_sub_cancel, A175603.P2540102457511719935.a, A175603.P15994713667527612193.a, A198973, A198973.P11116975079667283746.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A175603

/-! ## A175603.P16030866289775799412

`Δ[A173810(n+1)]-40`
-/

namespace A175603.P16030866289775799412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 40

end

end A175603.P16030866289775799412

namespace A175603

/-- `Δ[A173810(n+1)]-40` -/
def P16030866289775799412.Spec : Prop :=
  ∀ n, P16030866289775799412.a n = A175603 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16030866289775799412.correct : P16030866289775799412.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175603] [A175603.P16030866289775799412.f1, A175603.P16030866289775799412.a, A175603.P15994713667527612193.a] [A173810, A173810.P6540871740987554199.a]

end A175603

/-! ## A175603.P6327850970165417254

`or(8, A175604(n+1)+8)`
-/

namespace A175603.P6327850970165417254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 8 (A175604 (n + 1) + 8)

end

end A175603.P6327850970165417254

namespace A175603

/-- `or(8, A175604(n+1)+8)` -/
def P6327850970165417254.Spec : Prop :=
  ∀ n, P6327850970165417254.a n = A175603 (n + 1)

end A175603

/-! ## A175603.P9720953716687300260

`A177112(n+1)+A177108(n+1)`
-/

namespace A175603.P9720953716687300260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177112 (n + 1) + A177108 (n + 1)

end

end A175603.P9720953716687300260

namespace A175603

/-- `A177112(n+1)+A177108(n+1)` -/
def P9720953716687300260.Spec : Prop :=
  ∀ n, P9720953716687300260.a n = A175603 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9720953716687300260.correct : P9720953716687300260.Spec := by
  intro n
  simp only [A175603, Nat.add_sub_cancel, A175603.P9720953716687300260.a, A175603.P15994713667527612193.a, A177108, A177108.P13190284186003191451.a, A177112, A177112.P4606431005453224732.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A175603

/-! ## A175603.P5404248613528787674

`A173813(n+1)+3*A173813(n+1)`
-/

namespace A175603.P5404248613528787674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173813 (n + 1) + 3 * A173813 (n + 1)

end

end A175603.P5404248613528787674

namespace A175603

/-- `A173813(n+1)+3*A173813(n+1)` -/
def P5404248613528787674.Spec : Prop :=
  ∀ n, P5404248613528787674.a n = A175603 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5404248613528787674.correct : P5404248613528787674.Spec := by
  intro n
  simp only [A175603, Nat.add_sub_cancel, A175603.P5404248613528787674.a, A175603.P15994713667527612193.a, A173813, A173813.P6758449640873830313.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A175603

/-! ## A175603.P16584521973208561158

`4*A177109(n+1)/2`
-/

namespace A175603.P16584521973208561158
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A177109 (n + 1) : ℚ) / 2

end

end A175603.P16584521973208561158

namespace A175603

/-- `4*A177109(n+1)/2` -/
def P16584521973208561158.Spec : Prop :=
  ∀ n, P16584521973208561158.a n = (A175603 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16584521973208561158.correct : P16584521973208561158.Spec := by
  intro n
  simp only [A175603, Nat.add_sub_cancel, A175603.P16584521973208561158.a, A175603.P15994713667527612193.a, A177109, A177109.P3745638739064712018.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A175603

/-!
# A175604: a(n) = 8*(10^n - 7).

The programs for A175604, the canonical program `A175604.P229425849513988799` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175604 has offset 1).

The definition of A175604 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*(10^(n+1)-7)` (program `A175604.P229425849513988799`, by `A175604.P229425849513988799.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175604.P14379429680919605745

`ogf((24+480x)/(1-11x+10x^2))`
-/

namespace A175604.P14379429680919605745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24, 480] [1, -11, 10] n

end

end A175604.P14379429680919605745

namespace A175604

/-- `ogf((24+480x)/(1-11x+10x^2))` -/
def P14379429680919605745.Spec : Prop :=
  ∀ n, P14379429680919605745.a n = A175604 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14379429680919605745.correct : P14379429680919605745.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A175604, Nat.add_sub_cancel, A175604.P14379429680919605745.a, A175604.P229425849513988799.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A175604

/-! ## A175604.P229425849513988799

`8*(10^(n+1)-7)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175604

/-- `8*(10^(n+1)-7)` -/
def P229425849513988799.Spec : Prop :=
  ∀ n, P229425849513988799.a n = A175604 (n + 1)

theorem P229425849513988799.correct : P229425849513988799.Spec := by
  intro n
  simp only [A175604, Nat.add_sub_cancel]

end A175604

/-! ## A175604.P12819338250406154454

`10*a(n-1)+504` with `a(0)=24`
-/

namespace A175604.P12819338250406154454
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [24] fun n a =>
  10 * a (n - 1) + 504

end

end A175604.P12819338250406154454

namespace A175604

/-- `10*a(n-1)+504` -/
def P12819338250406154454.Spec : Prop :=
  ∀ n, (P12819338250406154454.a n : ℤ) = A175604 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P12819338250406154454.correct : P12819338250406154454.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A175604, Nat.add_sub_cancel, A175604.P12819338250406154454.a, A175604.P229425849513988799.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A175604, Nat.add_sub_cancel, A175604.P12819338250406154454.a, A175604.P229425849513988799.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A175604

/-! ## A175604.P13567025484914108936

`lcm(8, 7-10^(n+1))`
-/

namespace A175604.P13567025484914108936
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 8 (7 - (10 ^ (n + 1) : ℤ))

end

end A175604.P13567025484914108936

namespace A175604

/-- `lcm(8, 7-10^(n+1))` -/
def P13567025484914108936.Spec : Prop :=
  ∀ n, (P13567025484914108936.a n : ℤ) = A175604 (n + 1)

end A175604

/-! ## A175604.P415987428548057371

`∑[10*lcm(9, a(n-1))]` with `a(0)=24`
-/

namespace A175604.P415987428548057371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [24] fun n f1 =>
  10 * Nat.lcm 9 (f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175604.P415987428548057371

namespace A175604

/-- `∑[10*lcm(9, a(n-1))]` -/
def P415987428548057371.Spec : Prop :=
  ∀ n, (P415987428548057371.a n : ℤ) = A175604 (n + 1)

end A175604

/-! ## A175604.P14960340717837700190

`4*A177112(n+1)/2`
-/

namespace A175604.P14960340717837700190
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A177112 (n + 1) : ℚ) / 2

end

end A175604.P14960340717837700190

namespace A175604

/-- `4*A177112(n+1)/2` -/
def P14960340717837700190.Spec : Prop :=
  ∀ n, P14960340717837700190.a n = (A175604 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14960340717837700190.correct : P14960340717837700190.Spec := by
  intro n
  simp only [A175604, Nat.add_sub_cancel, A175604.P14960340717837700190.a, A175604.P229425849513988799.a, A177112, A177112.P4606431005453224732.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A175604

/-! ## A175604.P5466334321441665442

`4*A177098(n+1)/3`
-/

namespace A175604.P5466334321441665442
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A177098 (n + 1) : ℚ) / 3

end

end A175604.P5466334321441665442

namespace A175604

/-- `4*A177098(n+1)/3` -/
def P5466334321441665442.Spec : Prop :=
  ∀ n, P5466334321441665442.a n = (A175604 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5466334321441665442.correct : P5466334321441665442.Spec := by
  intro n
  simp only [A175604, Nat.add_sub_cancel, A175604.P5466334321441665442.a, A175604.P229425849513988799.a, A177098, A177098.P15375478941725217463.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A175604

/-!
# A175605: a(n) = concatenation of n^3 with itself.

The programs for A175605, the canonical program `A175605.P10081554546059668767` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175605 has offset 1).

The definition of A175605 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A175605.P10081554546059668767

`(A239463(n+1)-n)*Δ[∑[n]²]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A175605

/-- `(A239463(n+1)-n)*Δ[∑[n]²]` -/
def P10081554546059668767.Spec : Prop :=
  ∀ n, P10081554546059668767.a n = A175605 (n + 1)

theorem P10081554546059668767.correct : P10081554546059668767.Spec := by
  intro n
  simp only [A175605, Nat.add_sub_cancel]

end A175605

/-! ## A175605.P17853219502727154035

`A001704((n+1)^3)-1`
-/

namespace A175605.P17853219502727154035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001704 ((n + 1) ^ 3) - 1

end

end A175605.P17853219502727154035

namespace A175605

/-- `A001704((n+1)^3)-1` -/
def P17853219502727154035.Spec : Prop :=
  ∀ n, P17853219502727154035.a n = A175605 (n + 1)

end A175605

/-! ## A175605.P14757925979441157933

`A127421(Δ[∑[n]²]+1)-1`
-/

namespace A175605.P14757925979441157933
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127421 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat - 1

end

end A175605.P14757925979441157933

namespace A175605

/-- `A127421(Δ[∑[n]²]+1)-1` -/
def P14757925979441157933.Spec : Prop :=
  ∀ n, P14757925979441157933.a n = A175605 (n + 1)

end A175605

/-! ## A175605.P5020313032465920617

`A020338(Δ[∑[n]²])`
-/

namespace A175605.P5020313032465920617
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020338 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A175605.P5020313032465920617

namespace A175605

/-- `A020338(Δ[∑[n]²])` -/
def P5020313032465920617.Spec : Prop :=
  ∀ n, P5020313032465920617.a n = A175605 (n + 1)

end A175605

/-!
# A175606: Primes p of the form 4*k+3 such that p+2 is prime and p-1 is nonsquarefree.

The programs for A175606, the canonical program `A175606.P13223848916122149879` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175606 has offset 1).

The definition of A175606 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 135 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A175606.P16069750214578806058

`∩[A071698(n+1), A075432(n+1)]`
-/

namespace A175606.P16069750214578806058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071698 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075432 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175606.P16069750214578806058

namespace A175606

/-- `∩[A071698(n+1), A075432(n+1)]` -/
def P16069750214578806058.Spec : Prop :=
  ∀ n, (P16069750214578806058.a n : ℤ) = A175606 (n + 1)

end A175606

/-! ## A175606.P13223848916122149879

`∩[A144834(n+1), A258211(n+1)]+1`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A175606

/-- `∩[A144834(n+1), A258211(n+1)]+1` -/
def P13223848916122149879.Spec : Prop :=
  ∀ n, (P13223848916122149879.a n : ℤ) = A175606 (n + 1)

theorem P13223848916122149879.correct : P13223848916122149879.Spec := by
  intro n
  simp only [A175606, Nat.add_sub_cancel]

end A175606

/-! ## A175606.P5233776167974151785

`∩[A049092(n+1), A040976(A080147(n+1))]`
-/

namespace A175606.P5233776167974151785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (A080147 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175606.P5233776167974151785

namespace A175606

/-- `∩[A049092(n+1), A040976(A080147(n+1))]` -/
def P5233776167974151785.Spec : Prop :=
  ∀ n, (P5233776167974151785.a n : ℤ) = A175606 (n + 1)

end A175606

/-! ## A175606.P3533381555722674781

`p?[A009001(A155139(n+1))-2]`
-/

namespace A175606.P3533381555722674781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009001 (A155139 (n + 1)).toNat - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A175606.P3533381555722674781

namespace A175606

/-- `p?[A009001(A155139(n+1))-2]` -/
def P3533381555722674781.Spec : Prop :=
  ∀ n, P3533381555722674781.a n = A175606 (n + 1)

end A175606

/-!
# A175607: Largest number k such that the greatest prime factor of k^2 - 1 is prime(n).

The programs for A175607, there is no canonical definition to state claims against.
-/

/-! ## A175607.P1807694664636444072

`A223701(A379345(n+1))`
-/

namespace A175607.P1807694664636444072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223701 (A379345 (n + 1)).toNat

end

end A175607.P1807694664636444072

/-! ## A175607.P14359049443362406885

`2*A145606(A061147(n+1))+1`
-/

namespace A175607.P14359049443362406885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A145606 (A061147 (n + 1)).toNat + 1

end

end A175607.P14359049443362406885

/-!
# A175608: Characteristic function of squarefree triangular integers: 1 if n(n+1)/2 is squarefree else 0.

The programs for A175608, the canonical program `A175608.P4410175477287556198` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175608 has offset 1).

The definition of A175608 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175608.P4410175477287556198

`A008966((n+1)*(n+2)/2)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A175608

/-- `A008966((n+1)*(n+2)/2)` -/
def P4410175477287556198.Spec : Prop :=
  ∀ n, P4410175477287556198.a n = A175608 (n + 1)

theorem P4410175477287556198.correct : P4410175477287556198.Spec := by
  intro n
  simp only [A175608, Nat.add_sub_cancel]

end A175608

/-! ## A175608.P15294399456039594453

`C(2, A226734(n+1))`
-/

namespace A175608.P15294399456039594453
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A226734 (n + 1)).toNat

end

end A175608.P15294399456039594453

namespace A175608

/-- `C(2, A226734(n+1))` -/
def P15294399456039594453.Spec : Prop :=
  ∀ n, (P15294399456039594453.a n : ℤ) = A175608 (n + 1)

end A175608

/-! ## A175608.P2763826003852871478

`Δ[fp[A215726(n+1)]]`
-/

namespace A175608.P2763826003852871478
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215726 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A175608.P2763826003852871478

namespace A175608

/-- `Δ[fp[A215726(n+1)]]` -/
def P2763826003852871478.Spec : Prop :=
  ∀ n, P2763826003852871478.a n = A175608 (n + 1)

end A175608

/-! ## A175608.P10031661348572154866

`round(A190846(n+1)/(n+1))`
-/

namespace A175608.P10031661348572154866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A190846 (n + 1) : ℚ) / (n + 1 : ℚ))

end

end A175608.P10031661348572154866

namespace A175608

/-- `round(A190846(n+1)/(n+1))` -/
def P10031661348572154866.Spec : Prop :=
  ∀ n, P10031661348572154866.a n = A175608 (n + 1)

end A175608

/-! ## A175608.P7056599035992848620

`floor(A279513(A279513(n+1)+1)/(n+2))`
-/

namespace A175608.P7056599035992848620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A279513 (A279513 (n + 1) + 1).toNat : ℚ) / (n + 2 : ℚ)⌋

end

end A175608.P7056599035992848620

namespace A175608

/-- `floor(A279513(A279513(n+1)+1)/(n+2))` -/
def P7056599035992848620.Spec : Prop :=
  ∀ n, P7056599035992848620.a n = A175608 (n + 1)

end A175608

/-! ## A175608.P12089143808005009612

`round(acot(∏{e}[∑[n+1], #]))`
-/

namespace A175608.P12089143808005009612
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot ((∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℝ))

end

end A175608.P12089143808005009612

namespace A175608

/-- `round(acot(∏{e}[∑[n+1], #]))` -/
def P12089143808005009612.Spec : Prop :=
  ∀ n, P12089143808005009612.a n = A175608 (n + 1)

end A175608

/-! ## A175608.P1386666733399613006

`floor(1/∏{e}[∑[n+1], #])`
-/

namespace A175608.P1386666733399613006
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / ((∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℚ)⌋

end

end A175608.P1386666733399613006

namespace A175608

/-- `floor(1/∏{e}[∑[n+1], #])` -/
def P1386666733399613006.Spec : Prop :=
  ∀ n, P1386666733399613006.a n = A175608 (n + 1)

end A175608

/-! ## A175608.P14364902752896025660

`∏{e}[∑[n+1], #!%2]`
-/

namespace A175608.P14364902752896025660
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.factorial (Nat.factorization (f1 n) p) % 2

end

end A175608.P14364902752896025660

namespace A175608

/-- `∏{e}[∑[n+1], #!%2]` -/
def P14364902752896025660.Spec : Prop :=
  ∀ n, (P14364902752896025660.a n : ℤ) = A175608 (n + 1)

end A175608

/-! ## A175608.P2319389804459187792

`∏{e}[∑[n+1], C(#, #²)]`
-/

namespace A175608.P2319389804459187792
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.choose (Nat.factorization (f1 n) p) (Nat.factorization (f1 n) p ^ 2)

end

end A175608.P2319389804459187792

namespace A175608

/-- `∏{e}[∑[n+1], C(#, #²)]` -/
def P2319389804459187792.Spec : Prop :=
  ∀ n, (P2319389804459187792.a n : ℤ) = A175608 (n + 1)

end A175608

/-! ## A175608.P2057797582434503982

`C(2, ∏{e}[∑[n+1], #]+1)`
-/

namespace A175608.P2057797582434503982
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p + 1)

end

end A175608.P2057797582434503982

namespace A175608

/-- `C(2, ∏{e}[∑[n+1], #]+1)` -/
def P2057797582434503982.Spec : Prop :=
  ∀ n, (P2057797582434503982.a n : ℤ) = A175608 (n + 1)

end A175608

/-! ## A175608.P7573666544699255741

`round(1/∏{e}[∑[n+1], #²])`
-/

namespace A175608.P7573666544699255741
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / ((∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p ^ 2 : ℕ) : ℚ))

end

end A175608.P7573666544699255741

namespace A175608

/-- `round(1/∏{e}[∑[n+1], #²])` -/
def P7573666544699255741.Spec : Prop :=
  ∀ n, P7573666544699255741.a n = A175608 (n + 1)

end A175608

/-! ## A175608.P15306099395677028764

`C(∏{p}[∑[n+1], #], ∑[n+1])`
-/

namespace A175608.P15306099395677028764
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∏ p ∈ Nat.primeFactors (f1 n), p) (∑ j ∈ Finset.range (n + 1), f3 j)

end

end A175608.P15306099395677028764

namespace A175608

/-- `C(∏{p}[∑[n+1], #], ∑[n+1])` -/
def P15306099395677028764.Spec : Prop :=
  ∀ n, (P15306099395677028764.a n : ℤ) = A175608 (n + 1)

end A175608

/-! ## A175608.P10439132792670984750

`round(∏{p}[∑[n+1], #]/(n+1)²)`
-/

namespace A175608.P10439132792670984750
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) / ((n + 1) ^ 2 : ℚ))

end

end A175608.P10439132792670984750

namespace A175608

/-- `round(∏{p}[∑[n+1], #]/(n+1)²)` -/
def P10439132792670984750.Spec : Prop :=
  ∀ n, P10439132792670984750.a n = A175608 (n + 1)

end A175608

/-! ## A175608.P11235193727314184681

`floor(∏{p}[∑[n+1], #]/∑[n+1])`
-/

namespace A175608.P11235193727314184681
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℚ)⌋

end

end A175608.P11235193727314184681

namespace A175608

/-- `floor(∏{p}[∑[n+1], #]/∑[n+1])` -/
def P11235193727314184681.Spec : Prop :=
  ∀ n, P11235193727314184681.a n = A175608 (n + 1)

end A175608

/-! ## A175608.P16128884977005024343

`A008683(∏{e}[∑[n+1], #²])`
-/

namespace A175608.P16128884977005024343
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p ^ 2)

end

end A175608.P16128884977005024343

namespace A175608

/-- `A008683(∏{e}[∑[n+1], #²])` -/
def P16128884977005024343.Spec : Prop :=
  ∀ n, P16128884977005024343.a n = A175608 (n + 1)

end A175608

/-! ## A175608.P4553344186560526694

`C(2, A268045(n))`
-/

namespace A175608.P4553344186560526694
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A268045 n).toNat

end

end A175608.P4553344186560526694

namespace A175608

/-- `C(2, A268045(n))` -/
def P4553344186560526694.Spec : Prop :=
  ∀ n, (P4553344186560526694.a n : ℤ) = A175608 (n + 1)

end A175608

/-! ## A175608.P10842497405612471718

`A359377(A234041(n))`
-/

namespace A175608.P10842497405612471718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359377 (A234041 n).toNat

end

end A175608.P10842497405612471718

namespace A175608

/-- `A359377(A234041(n))` -/
def P10842497405612471718.Spec : Prop :=
  ∀ n, P10842497405612471718.a n = A175608 (n + 1)

end A175608

/-! ## A175608.P10347072387216884889

`abs(A008683(∑[n+1]))`
-/

namespace A175608.P10347072387216884889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008683 (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A175608.P10347072387216884889

namespace A175608

/-- `abs(A008683(∑[n+1]))` -/
def P10347072387216884889.Spec : Prop :=
  ∀ n, P10347072387216884889.a n = A175608 (n + 1)

end A175608

/-! ## A175608.P15785699630075094596

`abs(A359155(∑[n+1]))`
-/

namespace A175608.P15785699630075094596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A359155 (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A175608.P15785699630075094596

namespace A175608

/-- `abs(A359155(∑[n+1]))` -/
def P15785699630075094596.Spec : Prop :=
  ∀ n, P15785699630075094596.a n = A175608 (n + 1)

end A175608

/-! ## A175608.P3415739877877034474

`1-A355447(∑[n+1])`
-/

namespace A175608.P3415739877877034474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A355447 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A175608.P3415739877877034474

namespace A175608

/-- `1-A355447(∑[n+1])` -/
def P3415739877877034474.Spec : Prop :=
  ∀ n, P3415739877877034474.a n = A175608 (n + 1)

end A175608

/-!
# A175609: The difference between maximal run length and minimal run length in binary representation of n-th prime.

The programs for A175609, the canonical program `A175609.P9455649333651186063` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175609 has offset 1).

The definition of A175609 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A175599, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A175609.P9455649333651186063

`A175599(A000040(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A175609

/-- `A175599(A000040(n+1))` -/
def P9455649333651186063.Spec : Prop :=
  ∀ n, P9455649333651186063.a n = A175609 (n + 1)

theorem P9455649333651186063.correct : P9455649333651186063.Spec := by
  intro n
  simp only [A175609, Nat.add_sub_cancel]

end A175609

/-! ## A175609.P6313706850515713770

`A175599(p?[xor(1, n)])`
-/

namespace A175609.P6313706850515713770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175599 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A175609.P6313706850515713770

namespace A175609

/-- `A175599(p?[xor(1, n)])` -/
def P6313706850515713770.Spec : Prop :=
  ∀ n, P6313706850515713770.a n = A175609 (n + 1)

end A175609

/-! ## A175609.P8497919406936815372

`A358138(A143292(n+1))`
-/

namespace A175609.P8497919406936815372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358138 (A143292 (n + 1)).toNat

end

end A175609.P8497919406936815372

namespace A175609

/-- `A358138(A143292(n+1))` -/
def P8497919406936815372.Spec : Prop :=
  ∀ n, P8497919406936815372.a n = A175609 (n + 1)

end A175609

/-!
# A175611: Primes p such that A175599(p)=0.

The programs for A175611, there is no canonical definition to state claims against.
-/

/-! ## A175611.P14029124814776559493

`record[A332211(A074147(n+1))]`
-/

namespace A175611.P14029124814776559493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332211 (A074147 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175611.P14029124814776559493

/-! ## A175611.P14267298525832164478

`∩[A152449(n+1), A052955(n)]`
-/

namespace A175611.P14267298525832164478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152449 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175611.P14267298525832164478

/-! ## A175611.P4685861432960764334

`∩[A052955(n), A227880(n+1)]`
-/

namespace A175611.P4685861432960764334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227880 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175611.P4685861432960764334

/-! ## A175611.P13996719800955630843

`∩[A099627(n), A227880(n+1)]`
-/

namespace A175611.P13996719800955630843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099627 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227880 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175611.P13996719800955630843

/-! ## A175611.P13918074680580613751

`∩[A102363(n), A227880(n+1)]`
-/

namespace A175611.P13918074680580613751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227880 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175611.P13918074680580613751

/-!
# A175612: Pairs of cousin semiprimes (m, m+4).

The programs for A175612, there is no canonical definition to state claims against.
-/

/-! ## A175612.P17014596544027323471

`filter[A175767(n+1), A064911(#)]`
-/

namespace A175612.P17014596544027323471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175767 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A175612.P17014596544027323471

/-! ## A175612.P9880746065920688181

`filter[A175767(n+1), A359370(#)]`
-/

namespace A175612.P9880746065920688181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175767 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359370 (f1 j).toNat = 1) n)

end

end A175612.P9880746065920688181

/-! ## A175612.P2976745864213218359

`filter[A175767(n+1), A383575(#)]`
-/

namespace A175612.P2976745864213218359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175767 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A383575 (f1 j).toNat = 1) n)

end

end A175612.P2976745864213218359

/-! ## A175612.P1383759857972442292

`A337101(lcm(2, A175765(n+1)²))`
-/

namespace A175612.P1383759857972442292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337101 (Int.lcm 2 (A175765 (n + 1) ^ 2))

end

end A175612.P1383759857972442292

/-! ## A175612.P14838841681705289892

`A175765(n+1)/A000005(A072828(n+1))`
-/

namespace A175612.P14838841681705289892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175765 (n + 1) : ℚ) / (A000005 (A072828 (n + 1)).toNat : ℚ)

end

end A175612.P14838841681705289892

/-!
# A175613: Number of semiprimes <= 2^prime(n).

The programs for A175613, the canonical program `A175613.P1678289248507455054` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175613 has offset 1).

The definition of A175613 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A125527, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A175613.P1678289248507455054

`A125527(A000040(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A175613

/-- `A125527(A000040(n+1))` -/
def P1678289248507455054.Spec : Prop :=
  ∀ n, P1678289248507455054.a n = A175613 (n + 1)

theorem P1678289248507455054.correct : P1678289248507455054.Spec := by
  intro n
  simp only [A175613, Nat.add_sub_cancel]

end A175613

/-! ## A175613.P8320573529707924153

`A072000(A034785(n+1))`
-/

namespace A175613.P8320573529707924153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072000 (A034785 (n + 1)).toNat

end

end A175613.P8320573529707924153

namespace A175613

/-- `A072000(A034785(n+1))` -/
def P8320573529707924153.Spec : Prop :=
  ∀ n, P8320573529707924153.a n = A175613 (n + 1)

end A175613

/-! ## A175613.P13639743886513772957

`record[∏{p}[n, A125527(#)]]`
-/

namespace A175613.P13639743886513772957
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A125527 p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175613.P13639743886513772957

namespace A175613

/-- `record[∏{p}[n, A125527(#)]]` -/
def P13639743886513772957.Spec : Prop :=
  ∀ n, P13639743886513772957.a n = A175613 (n + 1)

end A175613

/-! ## A175613.P12877378349861601335

`A125527(p?[comp[n²]])`
-/

namespace A175613.P12877378349861601335
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125527 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A175613.P12877378349861601335

namespace A175613

/-- `A125527(p?[comp[n²]])` -/
def P12877378349861601335.Spec : Prop :=
  ∀ n, P12877378349861601335.a n = A175613 (n + 1)

end A175613

/-!
# A175614: a(1)=1, a(2)=5, then a(n)=a(n-2)+4, if n odd else a(n)=prime(primepi(a(n-2)+4)).

The programs for A175614, there is no canonical definition to state claims against.
-/

/-! ## A175614.P13680069326771580732

`A082500(gcd(2, n+1)+4*n)`
-/

namespace A175614.P13680069326771580732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082500 (Nat.gcd 2 (n + 1) + 4 * n)

end

end A175614.P13680069326771580732

/-!
# A175620: Triangle read by rows: T(n,k) = 2^(prime(n) - k - 1) mod n, 1 <= k <= n.

The programs for A175620, the canonical program `A175620.P5780153356574147946` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175620 has offset 1).

The definition of A175620 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^(A000040(row(n)+1)-(col(n)+1)-1))%(row(n)+1)` (program `A175620.P5780153356574147946`, by `A175620.P5780153356574147946.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175620.P5780153356574147946

`(2^(A000040(row(n)+1)-(col(n)+1)-1))%(row(n)+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A175620

/-- `(2^(A000040(row(n)+1)-(col(n)+1)-1))%(row(n)+1)` -/
def P5780153356574147946.Spec : Prop :=
  ∀ n, P5780153356574147946.a n = A175620 (n + 1)

theorem P5780153356574147946.correct : P5780153356574147946.Spec := by
  intro n
  simp only [A175620, Nat.add_sub_cancel]

end A175620

/-! ## A175620.P16411667455807896121

`Δ[A000578(A166444(n))]%A002024(n+1)`
-/

namespace A175620.P16411667455807896121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A166444 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A002024 (n + 1))

end

end A175620.P16411667455807896121

namespace A175620

/-- `Δ[A000578(A166444(n))]%A002024(n+1)` -/
def P16411667455807896121.Spec : Prop :=
  ∀ n, P16411667455807896121.a n = A175620 (n + 1)

end A175620

/-! ## A175620.P13989140129443575838

`record[A300838(A089633(n))]%A002024(n+1)`
-/

namespace A175620.P13989140129443575838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300838 (A089633 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A002024 (n + 1))

end

end A175620.P13989140129443575838

namespace A175620

/-- `record[A300838(A089633(n))]%A002024(n+1)` -/
def P13989140129443575838.Spec : Prop :=
  ∀ n, P13989140129443575838.a n = A175620 (n + 1)

end A175620

/-! ## A175620.P13405392785180125534

`A325490(A193147(n+1)*A227183(n+2)+2*n)`
-/

namespace A175620.P13405392785180125534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325490 (A193147 (n + 1) * A227183 (n + 2) + (2 * n : ℤ)).toNat

end

end A175620.P13405392785180125534

namespace A175620

/-- `A325490(A193147(n+1)*A227183(n+2)+2*n)` -/
def P13405392785180125534.Spec : Prop :=
  ∀ n, P13405392785180125534.a n = A175620 (n + 1)

end A175620

/-!
# A175621: a(n) = 2^(composite(n)-4) mod composite(n).

The programs for A175621, the canonical program `A175621.P9450483601849473088` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175621 has offset 1).

The definition of A175621 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^(A002808(n+1)-4))%A002808(n+1)` (program `A175621.P9450483601849473088`, by `A175621.P9450483601849473088.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175621.P9450483601849473088

`(2^(A002808(n+1)-4))%A002808(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A175621

/-- `(2^(A002808(n+1)-4))%A002808(n+1)` -/
def P9450483601849473088.Spec : Prop :=
  ∀ n, P9450483601849473088.a n = A175621 (n + 1)

theorem P9450483601849473088.correct : P9450483601849473088.Spec := by
  intro n
  simp only [A175621, Nat.add_sub_cancel]

end A175621

/-! ## A175621.P12008567735738258258

`A294390(Δ[A053767(n)])`
-/

namespace A175621.P12008567735738258258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294390 (f1 (n + 1) - f1 n).toNat

end

end A175621.P12008567735738258258

namespace A175621

/-- `A294390(Δ[A053767(n)])` -/
def P12008567735738258258.Spec : Prop :=
  ∀ n, P12008567735738258258.a n = A175621 (n + 1)

end A175621

/-! ## A175621.P11746962957837385803

`A153661(∑[n]+1)`
-/

namespace A175621.P11746962957837385803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153661 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A175621.P11746962957837385803

namespace A175621

/-- `A153661(∑[n]+1)` -/
def P11746962957837385803.Spec : Prop :=
  ∀ n, P11746962957837385803.a n = A175621 (n + 1)

end A175621

/-!
# A175622: a(n) = 2^(semiprime(n)-4) mod semiprime(n).

The programs for A175622, there is no canonical definition to state claims against.
-/

/-! ## A175622.P4866578678533273458

`A294390(A001358(n+1))`
-/

namespace A175622.P4866578678533273458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294390 (A001358 (n + 1)).toNat

end

end A175622.P4866578678533273458

/-! ## A175622.P5249097444136284474

`A175621(A176193(n+1))`
-/

namespace A175622.P5249097444136284474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175621 (A176193 (n + 1)).toNat

end

end A175622.P5249097444136284474

/-! ## A175622.P16935460378700395712

`A177266(∑[n]+1)`
-/

namespace A175622.P16935460378700395712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177266 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A175622.P16935460378700395712

/-!
# A175623: Triangle read by rows: T(n,k) = prime(k)^(n-1) mod n, 1<=k<=n.

The programs for A175623, the canonical program `A175623.P4190570880267550948` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175623 has offset 1).

The definition of A175623 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000040(col(n)+1)^row(n))%(row(n)+1)` (program `A175623.P4190570880267550948`, by `A175623.P4190570880267550948.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175623.P4190570880267550948

`(A000040(col(n)+1)^row(n))%(row(n)+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A175623

/-- `(A000040(col(n)+1)^row(n))%(row(n)+1)` -/
def P4190570880267550948.Spec : Prop :=
  ∀ n, P4190570880267550948.a n = A175623 (n + 1)

theorem P4190570880267550948.correct : P4190570880267550948.Spec := by
  intro n
  simp only [A175623, Nat.add_sub_cancel]

end A175623

/-! ## A175623.P17158264777956238439

`(A037126(n+1)^A003056(n))%∑[A010054(n)]`
-/

namespace A175623.P17158264777956238439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A037126 (n + 1) : ℚ) ^ (A003056 n : ℤ))) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A175623.P17158264777956238439

namespace A175623

/-- `(A037126(n+1)^A003056(n))%∑[A010054(n)]` -/
def P17158264777956238439.Spec : Prop :=
  ∀ n, P17158264777956238439.a n = A175623 (n + 1)

end A175623

/-! ## A175623.P10538856689394676244

`A319075(A245300(n))%round(sqrt(2*n+1))`
-/

namespace A175623.P10538856689394676244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A319075 (A245300 n).toNat) (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ)))

end

end A175623.P10538856689394676244

namespace A175623

/-- `A319075(A245300(n))%round(sqrt(2*n+1))` -/
def P10538856689394676244.Spec : Prop :=
  ∀ n, P10538856689394676244.a n = A175623 (n + 1)

end A175623

/-! ## A175623.P7603538676787387663

`A065645(A204221(2*(n+1)))%(n^(n%2)+1)`
-/

namespace A175623.P7603538676787387663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065645 (A204221 (2 * (n + 1))).toNat) (n ^ (n % 2) + 1 : ℤ)

end

end A175623.P7603538676787387663

namespace A175623

/-- `A065645(A204221(2*(n+1)))%(n^(n%2)+1)` -/
def P7603538676787387663.Spec : Prop :=
  ∀ n, P7603538676787387663.a n = A175623 (n + 1)

end A175623

/-! ## A175623.P5717389010637152640

`A086965(A120755(n+1))`
-/

namespace A175623.P5717389010637152640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086965 (A120755 (n + 1)).toNat

end

end A175623.P5717389010637152640

namespace A175623

/-- `A086965(A120755(n+1))` -/
def P5717389010637152640.Spec : Prop :=
  ∀ n, P5717389010637152640.a n = A175623 (n + 1)

end A175623

/-!
# A175624: a(n) = n! modulo n*(n+1)*(n+2)/3.

The programs for A175624, the canonical program `A175624.P8413159121887453732` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175624 has offset 1).

The definition of A175624 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175624.P8413159121887453732

`(n+1)!%(2*C(n+3, 3))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175624

/-- `(n+1)!%(2*C(n+3, 3))` -/
def P8413159121887453732.Spec : Prop :=
  ∀ n, (P8413159121887453732.a n : ℤ) = A175624 (n + 1)

theorem P8413159121887453732.correct : P8413159121887453732.Spec := by
  intro n
  simp only [A175624, Nat.add_sub_cancel]

end A175624

/-! ## A175624.P132475320850418060

`(n+1)!%((n+1)*(n+2)*(n+3)/3)`
-/

namespace A175624.P132475320850418060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.factorial (n + 1) : ℤ) (SequenceMachineLib.roundAway (((n + 1) * (n + 2) * (n + 3) : ℚ) / 3))

end

end A175624.P132475320850418060

namespace A175624

/-- `(n+1)!%((n+1)*(n+2)*(n+3)/3)` -/
def P132475320850418060.Spec : Prop :=
  ∀ n, P132475320850418060.a n = A175624 (n + 1)

end A175624

/-!
# A175625: Numbers k such that gcd(k, 6) = 1, 2^(k-1) == 1 (mod k), and 2^(k-3) == 1 (mod (k-1)/2).

The programs for A175625, the canonical program `A175625.P17769439164711257360` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175625 has offset 1).

The definition of A175625 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1221 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A175625.P17769439164711257360

`p?[A192109(n+3)+1]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A175625

/-- `p?[A192109(n+3)+1]` -/
def P17769439164711257360.Spec : Prop :=
  ∀ n, P17769439164711257360.a n = A175625 (n + 1)

theorem P17769439164711257360.correct : P17769439164711257360.Spec := by
  intro n
  simp only [A175625, Nat.add_sub_cancel]

end A175625

/-! ## A175625.P5394126360229580324

`p?[2*A179458(n+2)+1]`
-/

namespace A175625.P5394126360229580324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A179458 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A175625.P5394126360229580324

namespace A175625

/-- `p?[2*A179458(n+2)+1]` -/
def P5394126360229580324.Spec : Prop :=
  ∀ n, P5394126360229580324.a n = A175625 (n + 1)

end A175625

/-! ## A175625.P1079815295712609357

`p?[A175168(n+1)+1]`
-/

namespace A175625.P1079815295712609357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175168 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A175625.P1079815295712609357

namespace A175625

/-- `p?[A175168(n+1)+1]` -/
def P1079815295712609357.Spec : Prop :=
  ∀ n, P1079815295712609357.a n = A175625 (n + 1)

end A175625

/-! ## A175625.P15421324996006526281

`record[A006530(A192109(n+3)+1)]`
-/

namespace A175625.P15421324996006526281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A192109 (n + 3) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175625.P15421324996006526281

namespace A175625

/-- `record[A006530(A192109(n+3)+1)]` -/
def P15421324996006526281.Spec : Prop :=
  ∀ n, P15421324996006526281.a n = A175625 (n + 1)

end A175625

/-! ## A175625.P776436511899237303

`record[A006530(2*A179458(n+2)+1)]`
-/

namespace A175625.P776436511899237303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * A179458 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175625.P776436511899237303

namespace A175625

/-- `record[A006530(2*A179458(n+2)+1)]` -/
def P776436511899237303.Spec : Prop :=
  ∀ n, P776436511899237303.a n = A175625 (n + 1)

end A175625

/-! ## A175625.P12794062449119549054

`record[A020639(2*A179458(n+2)+1)]`
-/

namespace A175625.P12794062449119549054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (2 * A179458 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175625.P12794062449119549054

namespace A175625

/-- `record[A020639(2*A179458(n+2)+1)]` -/
def P12794062449119549054.Spec : Prop :=
  ∀ n, P12794062449119549054.a n = A175625 (n + 1)

end A175625

/-! ## A175625.P13649663331641335821

`p?[A267872(A179458(n+1))]`
-/

namespace A175625.P13649663331641335821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267872 (A179458 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A175625.P13649663331641335821

namespace A175625

/-- `p?[A267872(A179458(n+1))]` -/
def P13649663331641335821.Spec : Prop :=
  ∀ n, P13649663331641335821.a n = A175625 (n + 1)

end A175625

/-! ## A175625.P12662402351769513927

`p?[A005408(A179458(n+2))]`
-/

namespace A175625.P12662402351769513927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A179458 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A175625.P12662402351769513927

namespace A175625

/-- `p?[A005408(A179458(n+2))]` -/
def P12662402351769513927.Spec : Prop :=
  ∀ n, P12662402351769513927.a n = A175625 (n + 1)

end A175625

/-! ## A175625.P7584836209339910746

`record[A166333(A175168(n+1))]`
-/

namespace A175625.P7584836209339910746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166333 (A175168 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175625.P7584836209339910746

namespace A175625

/-- `record[A166333(A175168(n+1))]` -/
def P7584836209339910746.Spec : Prop :=
  ∀ n, P7584836209339910746.a n = A175625 (n + 1)

end A175625

/-! ## A175625.P5318549596552685164

`p?[A141310(A192109(n+3))]`
-/

namespace A175625.P5318549596552685164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (A192109 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A175625.P5318549596552685164

namespace A175625

/-- `p?[A141310(A192109(n+3))]` -/
def P5318549596552685164.Spec : Prop :=
  ∀ n, P5318549596552685164.a n = A175625 (n + 1)

end A175625

/-! ## A175625.P13353796988176770310

`record[A014963(A175168(n+1)+1)]`
-/

namespace A175625.P13353796988176770310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A175168 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175625.P13353796988176770310

namespace A175625

/-- `record[A014963(A175168(n+1)+1)]` -/
def P13353796988176770310.Spec : Prop :=
  ∀ n, P13353796988176770310.a n = A175625 (n + 1)

end A175625

/-! ## A175625.P14757041124596132981

`record[A014963(A192109(n+3)+1)]`
-/

namespace A175625.P14757041124596132981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A192109 (n + 3) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175625.P14757041124596132981

namespace A175625

/-- `record[A014963(A192109(n+3)+1)]` -/
def P14757041124596132981.Spec : Prop :=
  ∀ n, P14757041124596132981.a n = A175625 (n + 1)

end A175625

/-! ## A175625.P8935390800408155438

`record[A014963(2*A179458(n+2)+1)]`
-/

namespace A175625.P8935390800408155438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (2 * A179458 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175625.P8935390800408155438

namespace A175625

/-- `record[A014963(2*A179458(n+2)+1)]` -/
def P8935390800408155438.Spec : Prop :=
  ∀ n, P8935390800408155438.a n = A175625 (n + 1)

end A175625

/-!
# A175626: Semiprimes s such that 2^(s-1) mod s is also a semiprime.

The programs for A175626, there is no canonical definition to state claims against.
-/

/-! ## A175626.P7262117260425609093

`A046315(eq[A003982(n), A105516(n)])`
-/

namespace A175626.P7262117260425609093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105516 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046315 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A175626.P7262117260425609093

/-! ## A175626.P2087272390262087502

`filter[A046315(n+1), A104120(#)]`
-/

namespace A175626.P2087272390262087502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046315 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A104120 (f1 j).toNat = 1) n)

end

end A175626.P2087272390262087502

/-! ## A175626.P4690561372011834422

`filter[A359596(n+2), A104120(#)]`
-/

namespace A175626.P4690561372011834422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359596 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A104120 (f1 j).toNat = 1) n)

end

end A175626.P4690561372011834422

/-! ## A175626.P9739691794376357189

`filter[A384940(2*n+1), A104120(#)]`
-/

namespace A175626.P9739691794376357189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384940 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A104120 (f1 j).toNat = 1) n)

end

end A175626.P9739691794376357189

/-! ## A175626.P3379881233294225992

`eq[A055643(n), A326614(n+1)]`
-/

namespace A175626.P3379881233294225992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055643 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326614 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A175626.P3379881233294225992

/-!
# A175627: a(1) = 1; a(n) is the smallest square > 2*a(n-1).

The programs for A175627, the canonical program `A175627.P11999551513317453830` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175627 has offset 1).

The definition of A175627 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175627.P11999551513317453830

`ceil(sqrt(2*a(n-1)))²` with `a(0)=1`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175627

/-- `ceil(sqrt(2*a(n-1)))²` -/
def P11999551513317453830.Spec : Prop :=
  ∀ n, P11999551513317453830.a n = A175627 (n + 1)

theorem P11999551513317453830.correct : P11999551513317453830.Spec := by
  intro n
  simp only [A175627, Nat.add_sub_cancel]

end A175627

/-! ## A175627.P8239416017470558373

`ceil(sqrt(2*a(n-1)))^2` with `a(0)=1`
-/

namespace A175627.P8239416017470558373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈Real.sqrt (2 * a (n - 1) : ℝ)⌉ ^ 2

end

end A175627.P8239416017470558373

namespace A175627

/-- `ceil(sqrt(2*a(n-1)))^2` -/
def P8239416017470558373.Spec : Prop :=
  ∀ n, P8239416017470558373.a n = A175627 (n + 1)

/-- Found by the tactic `unfold`. -/
theorem P8239416017470558373.correct : P8239416017470558373.Spec := by
  intro n
  simp only [A175627, Nat.add_sub_cancel, A175627.P8239416017470558373.a, A175627.P11999551513317453830.a, SequenceMachineLib.memo_apply]

end A175627

/-! ## A175627.P15390457095952459477

`floor(-sqrt(2*a(n-1)))²` with `a(0)=1`
-/

namespace A175627.P15390457095952459477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊-Real.sqrt (2 * a (n - 1) : ℝ)⌋ ^ 2

end

end A175627.P15390457095952459477

namespace A175627

/-- `floor(-sqrt(2*a(n-1)))²` -/
def P15390457095952459477.Spec : Prop :=
  ∀ n, P15390457095952459477.a n = A175627 (n + 1)

end A175627

/-! ## A175627.P2487115641079215977

`(floor(sqrt(2*a(n-1)))+1)²` with `a(0)=1`
-/

namespace A175627.P2487115641079215977
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.sqrt (2 * a (n - 1)) + 1) ^ 2

end

end A175627.P2487115641079215977

namespace A175627

/-- `(floor(sqrt(2*a(n-1)))+1)²` -/
def P2487115641079215977.Spec : Prop :=
  ∀ n, (P2487115641079215977.a n : ℤ) = A175627 (n + 1)

end A175627

/-! ## A175627.P7802089054526548065

`ceil(sqrt(a(n-1)+a(n-1)))²` with `a(0)=1`
-/

namespace A175627.P7802089054526548065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈Real.sqrt (a (n - 1) + a (n - 1) : ℝ)⌉ ^ 2

end

end A175627.P7802089054526548065

namespace A175627

/-- `ceil(sqrt(a(n-1)+a(n-1)))²` -/
def P7802089054526548065.Spec : Prop :=
  ∀ n, P7802089054526548065.a n = A175627 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P7802089054526548065.correct : P7802089054526548065.Spec := by
  intro n
  simp only [A175627, Nat.add_sub_cancel, A175627.P7802089054526548065.a, A175627.P11999551513317453830.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A175627

/-! ## A175627.P17956905131034047059

`ceil(root(a(n-1)+a(n-1), 2))²` with `a(0)=1`
-/

namespace A175627.P17956905131034047059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(a (n - 1) + a (n - 1) : ℝ) ^ (1 / (2 : ℝ))⌉ ^ 2

end

end A175627.P17956905131034047059

namespace A175627

/-- `ceil(root(a(n-1)+a(n-1), 2))²` -/
def P17956905131034047059.Spec : Prop :=
  ∀ n, P17956905131034047059.a n = A175627 (n + 1)

end A175627

/-! ## A175627.P1122604702727996003

`ceil(sqrt(a(n-1)+a(n-1)))^2` with `a(0)=1`
-/

namespace A175627.P1122604702727996003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈Real.sqrt (a (n - 1) + a (n - 1) : ℝ)⌉ ^ 2

end

end A175627.P1122604702727996003

namespace A175627

/-- `ceil(sqrt(a(n-1)+a(n-1)))^2` -/
def P1122604702727996003.Spec : Prop :=
  ∀ n, P1122604702727996003.a n = A175627 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P1122604702727996003.correct : P1122604702727996003.Spec := by
  intro n
  simp only [A175627, Nat.add_sub_cancel, A175627.P1122604702727996003.a, A175627.P11999551513317453830.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A175627

/-! ## A175627.P17156806530646122108

`A175539(n+1)²`
-/

namespace A175627.P17156806530646122108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175539 (n + 1) ^ 2

end

end A175627.P17156806530646122108

namespace A175627

/-- `A175539(n+1)²` -/
def P17156806530646122108.Spec : Prop :=
  ∀ n, P17156806530646122108.a n = A175627 (n + 1)

end A175627

/-! ## A175627.P16757893071152782656

`A175539(n+1)^dr(A175549(3*n+2))`
-/

namespace A175627.P16757893071152782656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175539 (n + 1) ^ SequenceMachineLib.digitalRoot (A175549 (3 * n + 2))

end

end A175627.P16757893071152782656

namespace A175627

/-- `A175539(n+1)^dr(A175549(3*n+2))` -/
def P16757893071152782656.Spec : Prop :=
  ∀ n, P16757893071152782656.a n = A175627 (n + 1)

end A175627

/-!
# A175628: a(2*n+1) = A005563(n). a(2*n) = A061037(n+1).

The programs for A175628, there is no canonical definition to state claims against.
-/

/-! ## A175628.P10728786759600640286

`∑[A175717(A057428(n)+n)]`
-/

namespace A175628.P10728786759600640286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175717 (A057428 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175628.P10728786759600640286

/-! ## A175628.P18259414794814838830

`∑[A175717(A004273(n)-n)]`
-/

namespace A175628.P18259414794814838830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175717 (A004273 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175628.P18259414794814838830

/-! ## A175628.P6288342146881907229

`∑[A175717(n)]-A175717(n)`
-/

namespace A175628.P6288342146881907229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175717 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A175717 n

end

end A175628.P6288342146881907229

/-! ## A175628.P769349974855424310

`∑[A175717(A004524(A004273(n)))]`
-/

namespace A175628.P769349974855424310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175717 (A004524 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175628.P769349974855424310

/-! ## A175628.P1476350387619506402

`A061035(∑[gcd(n+1, ceil(n/2))])`
-/

namespace A175628.P1476350387619506402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) ⌈(n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061035 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A175628.P1476350387619506402

/-! ## A175628.P1022167197323307441

`A175779(∑[∑[n]%(n+1)+1])`
-/

namespace A175628.P1022167197323307441
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) % (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175779 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A175628.P1022167197323307441

/-!
# A175629: Legendre symbol (n,7).

The programs for A175629, the canonical program `A175629.P8247534657809829755` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175629 has offset 0).

The definition of A175629 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175629.P8247534657809829755

`ogf((x+2x^2+x^3+2x^4+x^5)/(1+x+x^2+x^3+x^4+x^5+x^6))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175629

/-- `ogf((x+2x^2+x^3+2x^4+x^5)/(1+x+x^2+x^3+x^4+x^5+x^6))` -/
def P8247534657809829755.Spec : Prop :=
  ∀ n, P8247534657809829755.a n = A175629 n

theorem P8247534657809829755.correct : P8247534657809829755.Spec := by
  intro n
  simp only [A175629]

end A175629

/-!
# A175630: a(n) = n-th pentagonal number mod (n+2).

The programs for A175630, the canonical program `A175630.P7619678408013541074` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175630 has offset 0).

The definition of A175630 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175630.P7619678408013541074

`(n*(3*n-1)/2)%(n+2)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175630

/-- `(n*(3*n-1)/2)%(n+2)` -/
def P7619678408013541074.Spec : Prop :=
  ∀ n, P7619678408013541074.a n = A175630 n

theorem P7619678408013541074.correct : P7619678408013541074.Spec := by
  intro n
  simp only [A175630]

end A175630

/-! ## A175630.P1581782953381318694

`ogf((x+x^2+2x^4-3x^5-4x^6+9x^7-7x^9+16x^14-14x^16)/(1-2x^2+x^4))`
-/

namespace A175630.P1581782953381318694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 0, 2, -3, -4, 9, 0, -7, 0, 0, 0, 0, 16, 0, -14] [1, 0, -2, 0, 1] n

end

end A175630.P1581782953381318694

namespace A175630

/-- `ogf((x+x^2+2x^4-3x^5-4x^6+9x^7-7x^9+16x^14-14x^16)/(1-2x^2+x^4))` -/
def P1581782953381318694.Spec : Prop :=
  ∀ n, P1581782953381318694.a n = A175630 n

end A175630

/-! ## A175630.P17568474197689851155

`(4+C(n, 2))%(n+2)`
-/

namespace A175630.P17568474197689851155
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (4 + Nat.choose n 2) % (n + 2)

end

end A175630.P17568474197689851155

namespace A175630

/-- `(4+C(n, 2))%(n+2)` -/
def P17568474197689851155.Spec : Prop :=
  ∀ n, (P17568474197689851155.a n : ℤ) = A175630 n

end A175630

/-! ## A175630.P3446406711719161383

`(∑[lcm(n, n)]+6)%(n+2)`
-/

namespace A175630.P3446406711719161383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 6) % (n + 2)

end

end A175630.P3446406711719161383

namespace A175630

/-- `(∑[lcm(n, n)]+6)%(n+2)` -/
def P3446406711719161383.Spec : Prop :=
  ∀ n, (P3446406711719161383.a n : ℤ) = A175630 n

end A175630

/-! ## A175630.P183712559919482340

`∑[n-2%(n+1)]%(n+2)`
-/

namespace A175630.P183712559919482340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((2 % (n + 1) : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (n + 2 : ℤ)

end

end A175630.P183712559919482340

namespace A175630

/-- `∑[n-2%(n+1)]%(n+2)` -/
def P183712559919482340.Spec : Prop :=
  ∀ n, P183712559919482340.a n = A175630 n

end A175630

/-! ## A175630.P7005049199274081670

`∑[(3*n)%(n+1)]%(n+2)`
-/

namespace A175630.P7005049199274081670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n % (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (n + 2)

end

end A175630.P7005049199274081670

namespace A175630

/-- `∑[(3*n)%(n+1)]%(n+2)` -/
def P7005049199274081670.Spec : Prop :=
  ∀ n, (P7005049199274081670.a n : ℤ) = A175630 n

end A175630

/-! ## A175630.P1495061888959334819

`-((n-A005449(n))%(n+2))`
-/

namespace A175630.P1495061888959334819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.tmod ((n : ℤ) - A005449 n) (n + 2 : ℤ)

end

end A175630.P1495061888959334819

namespace A175630

/-- `-((n-A005449(n))%(n+2))` -/
def P1495061888959334819.Spec : Prop :=
  ∀ n, P1495061888959334819.a n = A175630 n

end A175630

/-! ## A175630.P3867616862985173713

`A049450(n)%(2*(n+2))/2`
-/

namespace A175630.P3867616862985173713
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A049450 n) (2 * (n + 2) : ℤ) : ℚ) / 2

end

end A175630.P3867616862985173713

namespace A175630

/-- `A049450(n)%(2*(n+2))/2` -/
def P3867616862985173713.Spec : Prop :=
  ∀ n, P3867616862985173713.a n = (A175630 n : ℚ)

end A175630

/-! ## A175630.P3103907816055247487

`A004525((7*(n²+n))%(2*(n+2)))`
-/

namespace A175630.P3103907816055247487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (7 * (n ^ 2 + n) % (2 * (n + 2)))

end

end A175630.P3103907816055247487

namespace A175630

/-- `A004525((7*(n²+n))%(2*(n+2)))` -/
def P3103907816055247487.Spec : Prop :=
  ∀ n, P3103907816055247487.a n = A175630 n

end A175630

/-! ## A175630.P12369584638940412710

`∑[gcd(n, (n+3)!)]%(n+2)`
-/

namespace A175630.P12369584638940412710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (Nat.factorial (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (n + 2)

end

end A175630.P12369584638940412710

namespace A175630

/-- `∑[gcd(n, (n+3)!)]%(n+2)` -/
def P12369584638940412710.Spec : Prop :=
  ∀ n, (P12369584638940412710.a n : ℤ) = A175630 n

end A175630

/-!
# A175631: a(n) = (n-th pentagonal number) modulo (n-th triangular number).

The programs for A175631, the canonical program `A175631.P15477775147324310129` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175631 has offset 1).

The definition of A175631 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175631.P6468066471369132953

`ogf((2x-6x^2+8x^3-3x^4)/(1-3x+3x^2-x^3))`
-/

namespace A175631.P6468066471369132953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -6, 8, -3] [1, -3, 3, -1] n

end

end A175631.P6468066471369132953

namespace A175631

/-- `ogf((2x-6x^2+8x^3-3x^4)/(1-3x+3x^2-x^3))` -/
def P6468066471369132953.Spec : Prop :=
  ∀ n, P6468066471369132953.a n = A175631 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6468066471369132953.correct : P6468066471369132953.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A175631, Nat.add_sub_cancel, A175631.P6468066471369132953.a, A175631.P15477775147324310129.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A175631

/-! ## A175631.P15477775147324310129

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=2, a(2)=0, a(3)=2, a(4)=5`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175631

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P15477775147324310129.Spec : Prop :=
  ∀ n, P15477775147324310129.a n = A175631 (n + 1)

theorem P15477775147324310129.correct : P15477775147324310129.Spec := by
  intro n
  simp only [A175631, Nat.add_sub_cancel]

end A175631

/-! ## A175631.P9998157066499510409

`((n+1)*(3*(n+1)-1)/2)%((n+1)*(n+2)/2)`
-/

namespace A175631.P9998157066499510409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (((n + 1 : ℤ) * ((3 * (n + 1) : ℤ) - 1) : ℚ) / 2)) (SequenceMachineLib.roundAway (((n + 1) * (n + 2) : ℚ) / 2))

end

end A175631.P9998157066499510409

namespace A175631

/-- `((n+1)*(3*(n+1)-1)/2)%((n+1)*(n+2)/2)` -/
def P9998157066499510409.Spec : Prop :=
  ∀ n, P9998157066499510409.a n = A175631 (n + 1)

end A175631

/-! ## A175631.P15383565035033474114

`∑[n-1]+C(3, n²)`
-/

namespace A175631.P15383565035033474114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (Nat.choose 3 (n ^ 2) : ℤ)

end

end A175631.P15383565035033474114

namespace A175631

/-- `∑[n-1]+C(3, n²)` -/
def P15383565035033474114.Spec : Prop :=
  ∀ n, P15383565035033474114.a n = A175631 (n + 1)

end A175631

/-! ## A175631.P7927980527430057967

`C(3, n²)-∑[1-n]`
-/

namespace A175631.P7927980527430057967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 3 (n ^ 2) : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175631.P7927980527430057967

namespace A175631

/-- `C(3, n²)-∑[1-n]` -/
def P7927980527430057967.Spec : Prop :=
  ∀ n, P7927980527430057967.a n = A175631 (n + 1)

end A175631

/-! ## A175631.P12993571979251373507

`lcm(ceil(acot(n-1)), ∑[n-1])`
-/

namespace A175631.P12993571979251373507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ⌈SequenceMachineLib.acot ((n : ℤ) - 1 : ℝ)⌉ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A175631.P12993571979251373507

namespace A175631

/-- `lcm(ceil(acot(n-1)), ∑[n-1])` -/
def P12993571979251373507.Spec : Prop :=
  ∀ n, (P12993571979251373507.a n : ℤ) = A175631 (n + 1)

end A175631

/-! ## A175631.P14724331789625594644

`a(n-1)-1+n` with `a(0)=0, a(1)=2, a(2)=0`
-/

namespace A175631.P14724331789625594644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 0] fun n a =>
  a (n - 1) - 1 + (n : ℤ)

end

end A175631.P14724331789625594644

namespace A175631

/-- `a(n-1)-1+n` -/
def P14724331789625594644.Spec : Prop :=
  ∀ n, P14724331789625594644.a n = A175631 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14724331789625594644.correct : P14724331789625594644.Spec := by
  sequence_tactic Tactics.keepers_merged [A175631] [A175631.P14724331789625594644.a, A175631.P15477775147324310129.a] []

end A175631

/-! ## A175631.P76238531759310826

`n-(1-a(n-1))` with `a(0)=0, a(1)=2, a(2)=0`
-/

namespace A175631.P76238531759310826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 0] fun n a =>
  (n : ℤ) - (1 - a (n - 1))

end

end A175631.P76238531759310826

namespace A175631

/-- `n-(1-a(n-1))` -/
def P76238531759310826.Spec : Prop :=
  ∀ n, P76238531759310826.a n = A175631 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P76238531759310826.correct : P76238531759310826.Spec := by
  sequence_tactic Tactics.keepers_merged [A175631] [A175631.P76238531759310826.a, A175631.P15477775147324310129.a] []

end A175631

/-! ## A175631.P8926607147712210323

`(n+1)*(2*n)%(n+2)/2`
-/

namespace A175631.P8926607147712210323
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (((2 * n % (n + 2) : ℕ) : ℚ) / 2)

end

end A175631.P8926607147712210323

namespace A175631

/-- `(n+1)*(2*n)%(n+2)/2` -/
def P8926607147712210323.Spec : Prop :=
  ∀ n, P8926607147712210323.a n = (A175631 (n + 1) : ℚ)

end A175631

/-! ## A175631.P17605895011062689149

`gcd(C(n+2, 2*n), C(n, 2))-1`
-/

namespace A175631.P17605895011062689149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd (Nat.choose (n + 2) (2 * n)) (Nat.choose n 2) : ℤ) - 1

end

end A175631.P17605895011062689149

namespace A175631

/-- `gcd(C(n+2, 2*n), C(n, 2))-1` -/
def P17605895011062689149.Spec : Prop :=
  ∀ n, P17605895011062689149.a n = A175631 (n + 1)

end A175631

/-! ## A175631.P14654134538365385636

`abs((n+1-(n+1)²)%∑[n+1])`
-/

namespace A175631.P14654134538365385636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod ((n + 1 : ℤ) - ((n + 1) ^ 2 : ℤ)) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)|

end

end A175631.P14654134538365385636

namespace A175631

/-- `abs((n+1-(n+1)²)%∑[n+1])` -/
def P14654134538365385636.Spec : Prop :=
  ∀ n, P14654134538365385636.a n = A175631 (n + 1)

end A175631

/-! ## A175631.P17656471780254473521

`∑[n-1]-(2*n+1)*floor((n-2)/(n+2))`
-/

namespace A175631.P17656471780254473521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (2 * n + 1 : ℤ) * ⌊((n : ℤ) - 2 : ℚ) / (n + 2 : ℚ)⌋

end

end A175631.P17656471780254473521

namespace A175631

/-- `∑[n-1]-(2*n+1)*floor((n-2)/(n+2))` -/
def P17656471780254473521.Spec : Prop :=
  ∀ n, P17656471780254473521.a n = A175631 (n + 1)

end A175631

/-! ## A175631.P1632369368777568942

`(A169585(n)-1)*A080956(n)`
-/

namespace A175631.P1632369368777568942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A169585 n - 1) * A080956 n

end

end A175631.P1632369368777568942

namespace A175631

/-- `(A169585(n)-1)*A080956(n)` -/
def P1632369368777568942.Spec : Prop :=
  ∀ n, P1632369368777568942.a n = A175631 (n + 1)

end A175631

/-! ## A175631.P17401712937408164072

`A000096(n-2*A157928(n))`
-/

namespace A175631.P17401712937408164072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 ((n : ℤ) - 2 * A157928 n).toNat

end

end A175631.P17401712937408164072

namespace A175631

/-- `A000096(n-2*A157928(n))` -/
def P17401712937408164072.Spec : Prop :=
  ∀ n, P17401712937408164072.a n = A175631 (n + 1)

end A175631

/-! ## A175631.P16651042378101748675

`lcm(A020500(n+1), A080956(n))`
-/

namespace A175631.P16651042378101748675
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020500 (n + 1)) (A080956 n)

end

end A175631.P16651042378101748675

namespace A175631

/-- `lcm(A020500(n+1), A080956(n))` -/
def P16651042378101748675.Spec : Prop :=
  ∀ n, (P16651042378101748675.a n : ℤ) = A175631 (n + 1)

end A175631

/-! ## A175631.P2208844556155414940

`A285722(A347553(n+3))`
-/

namespace A175631.P2208844556155414940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285722 (A347553 (n + 3)).toNat

end

end A175631.P2208844556155414940

namespace A175631

/-- `A285722(A347553(n+3))` -/
def P2208844556155414940.Spec : Prop :=
  ∀ n, P2208844556155414940.a n = A175631 (n + 1)

end A175631

/-! ## A175631.P5099943866659477144

`A336861(A106230(n+1))`
-/

namespace A175631.P5099943866659477144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336861 (A106230 (n + 1)).toNat

end

end A175631.P5099943866659477144

namespace A175631

/-- `A336861(A106230(n+1))` -/
def P5099943866659477144.Spec : Prop :=
  ∀ n, P5099943866659477144.a n = A175631 (n + 1)

end A175631

/-!
# A175632: Maximal run length of primes of the form A025584(n), A025584(n)+2, A025584(n)+4, ...

The programs for A175632, the canonical program `A175632.P11248498985757191556` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175632 has offset 1).

The definition of A175632 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A175632.P11248498985757191556

`runs[A131733(n+1)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A175632

/-- `runs[A131733(n+1)]` -/
def P11248498985757191556.Spec : Prop :=
  ∀ n, (P11248498985757191556.a n : ℤ) = A175632 (n + 1)

theorem P11248498985757191556.correct : P11248498985757191556.Spec := by
  intro n
  simp only [A175632, Nat.add_sub_cancel]

end A175632

/-! ## A175632.P15570077590853105905

`runs[A173072(n+1)]`
-/

namespace A175632.P15570077590853105905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173072 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P15570077590853105905

namespace A175632

/-- `runs[A173072(n+1)]` -/
def P15570077590853105905.Spec : Prop :=
  ∀ n, (P15570077590853105905.a n : ℤ) = A175632 (n + 1)

end A175632

/-! ## A175632.P15797632868653278293

`Δ[record[A062302(1+n)]]`
-/

namespace A175632.P15797632868653278293
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062302 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175632.P15797632868653278293

namespace A175632

/-- `Δ[record[A062302(1+n)]]` -/
def P15797632868653278293.Spec : Prop :=
  ∀ n, P15797632868653278293.a n = A175632 (n + 1)

end A175632

/-! ## A175632.P16049622441228584077

`Δ[record[A224715(n+1)]]`
-/

namespace A175632.P16049622441228584077
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224715 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175632.P16049622441228584077

namespace A175632

/-- `Δ[record[A224715(n+1)]]` -/
def P16049622441228584077.Spec : Prop :=
  ∀ n, P16049622441228584077.a n = A175632 (n + 1)

end A175632

/-! ## A175632.P15684443280592098672

`Δ[comp[A029707(1+n)]]`
-/

namespace A175632.P15684443280592098672
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029707 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A175632.P15684443280592098672

namespace A175632

/-- `Δ[comp[A029707(1+n)]]` -/
def P15684443280592098672.Spec : Prop :=
  ∀ n, P15684443280592098672.a n = A175632 (n + 1)

end A175632

/-! ## A175632.P10857281071453752643

`runs[∑[2-A075526(n)]]`
-/

namespace A175632.P10857281071453752643
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A075526 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P10857281071453752643

namespace A175632

/-- `runs[∑[2-A075526(n)]]` -/
def P10857281071453752643.Spec : Prop :=
  ∀ n, (P10857281071453752643.a n : ℤ) = A175632 (n + 1)

end A175632

/-! ## A175632.P6895515730933283932

`runs[fp[A062302(n+1)]]`
-/

namespace A175632.P6895515730933283932
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062302 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P6895515730933283932

namespace A175632

/-- `runs[fp[A062302(n+1)]]` -/
def P6895515730933283932.Spec : Prop :=
  ∀ n, (P6895515730933283932.a n : ℤ) = A175632 (n + 1)

end A175632

/-! ## A175632.P17365673196827651042

`Δ[lt[A062301(n+1), 1]]`
-/

namespace A175632.P17365673196827651042
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062301 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A175632.P17365673196827651042

namespace A175632

/-- `Δ[lt[A062301(n+1), 1]]` -/
def P17365673196827651042.Spec : Prop :=
  ∀ n, P17365673196827651042.a n = A175632 (n + 1)

end A175632

/-! ## A175632.P6268106465954979613

`runs[A175191(n+1)+n]`
-/

namespace A175632.P6268106465954979613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175191 (n + 1) + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P6268106465954979613

namespace A175632

/-- `runs[A175191(n+1)+n]` -/
def P6268106465954979613.Spec : Prop :=
  ∀ n, (P6268106465954979613.a n : ℤ) = A175632 (n + 1)

end A175632

/-! ## A175632.P15184284779199323806

`runs[A065890(n+1)-n]`
-/

namespace A175632.P15184284779199323806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065890 (n + 1) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P15184284779199323806

namespace A175632

/-- `runs[A065890(n+1)-n]` -/
def P15184284779199323806.Spec : Prop :=
  ∀ n, (P15184284779199323806.a n : ℤ) = A175632 (n + 1)

end A175632

/-! ## A175632.P17293299147775666082

`runs[A130290(n+1)-n]`
-/

namespace A175632.P17293299147775666082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130290 (n + 1) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P17293299147775666082

namespace A175632

/-- `runs[A130290(n+1)-n]` -/
def P17293299147775666082.Spec : Prop :=
  ∀ n, (P17293299147775666082.a n : ℤ) = A175632 (n + 1)

end A175632

/-! ## A175632.P620888394077472325

`Δ[comp[A155752(n+1)+1]]`
-/

namespace A175632.P620888394077472325
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155752 (n + 1) + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A175632.P620888394077472325

namespace A175632

/-- `Δ[comp[A155752(n+1)+1]]` -/
def P620888394077472325.Spec : Prop :=
  ∀ n, P620888394077472325.a n = A175632 (n + 1)

end A175632

/-! ## A175632.P1517080360811718565

`runs[round(A000040(n+1)/6)]`
-/

namespace A175632.P1517080360811718565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000040 (n + 1) : ℚ) / 6)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P1517080360811718565

namespace A175632

/-- `runs[round(A000040(n+1)/6)]` -/
def P1517080360811718565.Spec : Prop :=
  ∀ n, (P1517080360811718565.a n : ℤ) = A175632 (n + 1)

end A175632

/-! ## A175632.P3996607049406333634

`runs[∑[2-A054541(n+1)]]`
-/

namespace A175632.P3996607049406333634
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A054541 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P3996607049406333634

namespace A175632

/-- `runs[∑[2-A054541(n+1)]]` -/
def P3996607049406333634.Spec : Prop :=
  ∀ n, (P3996607049406333634.a n : ℤ) = A175632 (n + 1)

end A175632

/-! ## A175632.P8344866000193300641

`runs[∑[A125266(n+1)-2]]`
-/

namespace A175632.P8344866000193300641
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (n + 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P8344866000193300641

namespace A175632

/-- `runs[∑[A125266(n+1)-2]]` -/
def P8344866000193300641.Spec : Prop :=
  ∀ n, (P8344866000193300641.a n : ℤ) = A175632 (n + 1)

end A175632

/-! ## A175632.P16171763756617325073

`runs[A006093(n+1)-2*n]`
-/

namespace A175632.P16171763756617325073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - (2 * n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P16171763756617325073

namespace A175632

/-- `runs[A006093(n+1)-2*n]` -/
def P16171763756617325073.Spec : Prop :=
  ∀ n, (P16171763756617325073.a n : ℤ) = A175632 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16171763756617325073.correct : P16171763756617325073.Spec := by
  intro n
  simp only [A175632, Nat.add_sub_cancel, A175632.P16171763756617325073.f1, A175632.P16171763756617325073.a, A175632.P11248498985757191556.f1, A175632.P11248498985757191556.a, A006093, A006093.P2906174024863549003.a, A131733, A131733.P2209471722626615476.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175632

/-! ## A175632.P4406883155564615731

`runs[2*n-A040976(n+1)]`
-/

namespace A175632.P4406883155564615731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A040976 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P4406883155564615731

namespace A175632

/-- `runs[2*n-A040976(n+1)]` -/
def P4406883155564615731.Spec : Prop :=
  ∀ n, (P4406883155564615731.a n : ℤ) = A175632 (n + 1)

end A175632

/-! ## A175632.P1906832409980136154

`runs[record[A000010(n+1)]-2*n]`
-/

namespace A175632.P1906832409980136154
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - (2 * n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P1906832409980136154

namespace A175632

/-- `runs[record[A000010(n+1)]-2*n]` -/
def P1906832409980136154.Spec : Prop :=
  ∀ n, (P1906832409980136154.a n : ℤ) = A175632 (n + 1)

end A175632

/-! ## A175632.P17218916802732450238

`runs[record[A006530(n+2)]-2*n]`
-/

namespace A175632.P17218916802732450238
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - (2 * n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P17218916802732450238

namespace A175632

/-- `runs[record[A006530(n+2)]-2*n]` -/
def P17218916802732450238.Spec : Prop :=
  ∀ n, (P17218916802732450238.a n : ℤ) = A175632 (n + 1)

end A175632

/-! ## A175632.P18206171322919652730

`runs[record[A020639(n+2)]-2*n]`
-/

namespace A175632.P18206171322919652730
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - (2 * n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A175632.P18206171322919652730

namespace A175632

/-- `runs[record[A020639(n+2)]-2*n]` -/
def P18206171322919652730.Spec : Prop :=
  ∀ n, (P18206171322919652730.a n : ℤ) = A175632 (n + 1)

end A175632

/-!
# A175633: Numbers x such that x^2 - 28*y^2 = 1 for some integer y.

The programs for A175633, the canonical program `A175633.P7908441483648814202` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175633 has offset 1).

The definition of A175633 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175633.P8611963325388887620

`ogf((1-127x)/(1-254x+x^2))`
-/

namespace A175633.P8611963325388887620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -127] [1, -254, 1] n

end

end A175633.P8611963325388887620

namespace A175633

/-- `ogf((1-127x)/(1-254x+x^2))` -/
def P8611963325388887620.Spec : Prop :=
  ∀ n, P8611963325388887620.a n = A175633 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8611963325388887620.correct : P8611963325388887620.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A175633, Nat.add_sub_cancel, A175633.P8611963325388887620.a, A175633.P7908441483648814202.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A175633

/-! ## A175633.P7908441483648814202

`254*a(n-1)-a(n-2)` with `a(0)=1, a(1)=127`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175633

/-- `254*a(n-1)-a(n-2)` -/
def P7908441483648814202.Spec : Prop :=
  ∀ n, P7908441483648814202.a n = A175633 (n + 1)

theorem P7908441483648814202.correct : P7908441483648814202.Spec := by
  intro n
  simp only [A175633, Nat.add_sub_cancel]

end A175633

/-! ## A175633.P6505571599209804431

`1/2*((127+24*sqrt(28))^n+(127-24*sqrt(28))^n)`
-/

namespace A175633.P6505571599209804431
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 2 : ℝ) * ((127 + 24 * Real.sqrt (28 : ℝ)) ^ n + (127 - 24 * Real.sqrt (28 : ℝ)) ^ n)

end

end A175633.P6505571599209804431

namespace A175633

/-- `1/2*((127+24*sqrt(28))^n+(127-24*sqrt(28))^n)` -/
def P6505571599209804431.Spec : Prop :=
  ∀ n, P6505571599209804431.a n = (A175633 (n + 1) : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P6505571599209804431.correct : P6505571599209804431.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A175633, Nat.add_sub_cancel, A175633.P6505571599209804431.a, A175633.P7908441483648814202.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A175633, Nat.add_sub_cancel, A175633.P6505571599209804431.a, A175633.P7908441483648814202.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A175633

/-! ## A175633.P50565521110414845

`A001081(2*n)`
-/

namespace A175633.P50565521110414845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001081 (2 * n)

end

end A175633.P50565521110414845

namespace A175633

/-- `A001081(2*n)` -/
def P50565521110414845.Spec : Prop :=
  ∀ n, P50565521110414845.a n = A175633 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P50565521110414845.correct : P50565521110414845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175633] [A175633.P50565521110414845.a, A175633.P7908441483648814202.a] [A001081, A001081.P10681149803492547199.a]

end A175633

/-! ## A175633.P2727222900597782217

`2*A132594(n)+1`
-/

namespace A175633.P2727222900597782217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A132594 n + 1

end

end A175633.P2727222900597782217

namespace A175633

/-- `2*A132594(n)+1` -/
def P2727222900597782217.Spec : Prop :=
  ∀ n, P2727222900597782217.a n = A175633 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2727222900597782217.correct : P2727222900597782217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175633] [A175633.P2727222900597782217.a, A175633.P7908441483648814202.a] [A132594, A132594.P1993061017304293742.a]

end A175633

/-!
# A175634: Chen semiprimes: semiprimes m such that m+4 is either a prime or a semiprime.

The programs for A175634, the canonical program `A175634.P10918917663715960839` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175634 has offset 1).

The definition of A175634 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A175634.P10594657840011597313

`lt[A054576(n+4), A105700(n)]`
-/

namespace A175634.P10594657840011597313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054576 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A175634.P10594657840011597313

namespace A175634

/-- `lt[A054576(n+4), A105700(n)]` -/
def P10594657840011597313.Spec : Prop :=
  ∀ n, (P10594657840011597313.a n : ℤ) = A175634 (n + 1)

end A175634

/-! ## A175634.P12867478312527621420

`lt[A077565(n+4), A105700(n)]`
-/

namespace A175634.P12867478312527621420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077565 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A175634.P12867478312527621420

namespace A175634

/-- `lt[A077565(n+4), A105700(n)]` -/
def P12867478312527621420.Spec : Prop :=
  ∀ n, (P12867478312527621420.a n : ℤ) = A175634 (n + 1)

end A175634

/-! ## A175634.P5918650444128545362

`lt[A002033(n+3), A105700(n)²]`
-/

namespace A175634.P5918650444128545362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A175634.P5918650444128545362

namespace A175634

/-- `lt[A002033(n+3), A105700(n)²]` -/
def P5918650444128545362.Spec : Prop :=
  ∀ n, (P5918650444128545362.a n : ℤ) = A175634 (n + 1)

end A175634

/-! ## A175634.P10918917663715960839

`lt[A105560(n+4), A105700(n)²]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A175634

/-- `lt[A105560(n+4), A105700(n)²]` -/
def P10918917663715960839.Spec : Prop :=
  ∀ n, (P10918917663715960839.a n : ℤ) = A175634 (n + 1)

theorem P10918917663715960839.correct : P10918917663715960839.Spec := by
  intro n
  simp only [A175634, Nat.add_sub_cancel]

end A175634

/-! ## A175634.P2521121286457382062

`lt[A284289(n+4), A105700(n)²]`
-/

namespace A175634.P2521121286457382062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284289 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A175634.P2521121286457382062

namespace A175634

/-- `lt[A284289(n+4), A105700(n)²]` -/
def P2521121286457382062.Spec : Prop :=
  ∀ n, (P2521121286457382062.a n : ℤ) = A175634 (n + 1)

end A175634

/-! ## A175634.P9181855812993344233

`lt[exp(A101606(n+4)), A105700(n)]`
-/

namespace A175634.P9181855812993344233
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (A101606 (n + 4) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A175634.P9181855812993344233

namespace A175634

/-- `lt[exp(A101606(n+4)), A105700(n)]` -/
def P9181855812993344233.Spec : Prop :=
  ∀ n, (P9181855812993344233.a n : ℤ) = A175634 (n + 1)

end A175634

/-! ## A175634.P13883115586664836760

`eq[log2(A226378(n)), A054576(n+4)]`
-/

namespace A175634.P13883115586664836760
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A226378 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054576 (n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n

end

end A175634.P13883115586664836760

namespace A175634

/-- `eq[log2(A226378(n)), A054576(n+4)]` -/
def P13883115586664836760.Spec : Prop :=
  ∀ n, (P13883115586664836760.a n : ℤ) = A175634 (n + 1)

end A175634

/-! ## A175634.P13239741663732150070

`eq[A000005(A117818(n+4)), A105700(n)]`
-/

namespace A175634.P13239741663732150070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A117818 (n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A175634.P13239741663732150070

namespace A175634

/-- `eq[A000005(A117818(n+4)), A105700(n)]` -/
def P13239741663732150070.Spec : Prop :=
  ∀ n, (P13239741663732150070.a n : ℤ) = A175634 (n + 1)

end A175634

/-! ## A175634.P10469581840613968773

`lt[A000010(A008481(n+4)), A105700(n)]`
-/

namespace A175634.P10469581840613968773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A008481 (n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A175634.P10469581840613968773

namespace A175634

/-- `lt[A000010(A008481(n+4)), A105700(n)]` -/
def P10469581840613968773.Spec : Prop :=
  ∀ n, (P10469581840613968773.a n : ℤ) = A175634 (n + 1)

end A175634

/-! ## A175634.P7938894880262156498

`A175680(n+1)-A175735(n+1)`
-/

namespace A175634.P7938894880262156498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175680 (n + 1) - A175735 (n + 1)

end

end A175634.P7938894880262156498

namespace A175634

/-- `A175680(n+1)-A175735(n+1)` -/
def P7938894880262156498.Spec : Prop :=
  ∀ n, P7938894880262156498.a n = A175634 (n + 1)

end A175634

/-!
# A175636: Maximal (nonzeros) run length of semiprimes of the form k+4, k+8, k+12,.., where k is a non-semiprime.

The programs for A175636, there is no canonical definition to state claims against.
-/

/-! ## A175636.P17649783663791003998

`A262891(record[A038137(A059851(n))])`
-/

namespace A175636.P17649783663791003998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038137 (A059851 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262891 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A175636.P17649783663791003998

/-! ## A175636.P1207151294957238702

`A084642(A000045(n)*A077610(n+1))`
-/

namespace A175636.P1207151294957238702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084642 (A000045 n * A077610 (n + 1)).toNat

end

end A175636.P1207151294957238702

/-! ## A175636.P5522071828035313979

`gcd(A010816(n), A107393(A124343(n+1)))`
-/

namespace A175636.P5522071828035313979
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010816 n) (A107393 (A124343 (n + 1)).toNat)

end

end A175636.P5522071828035313979

/-! ## A175636.P8273720855918522819

`A269976(A001581(n+1))`
-/

namespace A175636.P8273720855918522819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269976 (A001581 (n + 1)).toNat

end

end A175636.P8273720855918522819

/-! ## A175636.P9244833776398000493

`A084642(A358824(n))`
-/

namespace A175636.P9244833776398000493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084642 (A358824 n).toNat

end

end A175636.P9244833776398000493

/-!
# A175637: Numbers n such that the decimal digits of n are not present in k*n, k=2..9.

The programs for A175637, there is no canonical definition to state claims against.
-/

/-! ## A175637.P858488889365879545

`record[A110787(∑[(n+1)/∏{p}[n+1, #]])]`
-/

namespace A175637.P858488889365879545
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110787 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175637.P858488889365879545

/-! ## A175637.P2545269925617511940

`A338712(∑[A309800(n)!])`
-/

namespace A175637.P2545269925617511940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A309800 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338712 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A175637.P2545269925617511940

/-! ## A175637.P667443912094833553

`filter[A129747(n+1), A202022(#)]`
-/

namespace A175637.P667443912094833553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129747 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202022 (f1 j).toNat = 1) n)

end

end A175637.P667443912094833553

/-!
# A175648: Semiprimes m such that m+4 is also semiprime.

The programs for A175648, the canonical program `A175648.P2620209135010887620` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175648 has offset 1).

The definition of A175648 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5963 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A175648.P10033635830982712668

`A105571(1+n)-2`
-/

namespace A175648.P10033635830982712668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105571 (1 + n) - 2

end

end A175648.P10033635830982712668

namespace A175648

/-- `A105571(1+n)-2` -/
def P10033635830982712668.Spec : Prop :=
  ∀ n, P10033635830982712668.a n = A175648 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10033635830982712668.correct : P10033635830982712668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175648] [A175648.P10033635830982712668.a, A175648.P2620209135010887620.f1, A175648.P2620209135010887620.f2, A175648.P2620209135010887620.a] [A001358, A001358.P632087320844056370.a, A105571, A105571.P16111528285224742405.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a]

end A175648

/-! ## A175648.P2620209135010887620

`∩[A001358(n+1)-4, A001358(n+1)]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A175648

/-- `∩[A001358(n+1)-4, A001358(n+1)]` -/
def P2620209135010887620.Spec : Prop :=
  ∀ n, (P2620209135010887620.a n : ℤ) = A175648 (n + 1)

theorem P2620209135010887620.correct : P2620209135010887620.Spec := by
  intro n
  simp only [A175648, Nat.add_sub_cancel]

end A175648

/-! ## A175648.P1198268019744821404

`filter[A175766(n+1), A064911(#)]-4`
-/

namespace A175648.P1198268019744821404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175766 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n) - 4

end

end A175648.P1198268019744821404

namespace A175648

/-- `filter[A175766(n+1), A064911(#)]-4` -/
def P1198268019744821404.Spec : Prop :=
  ∀ n, P1198268019744821404.a n = A175648 (n + 1)

end A175648

/-! ## A175648.P3394989443347679277

`∩[A175708(n+1)+1+n, A065516(n)+a(n-1)]` with `a(0)=0`
-/

namespace A175648.P3394989443347679277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175708 (n + 1) + 1 + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A065516 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175648.P3394989443347679277

namespace A175648

/-- `∩[A175708(n+1)+1+n, A065516(n)+a(n-1)]` -/
def P3394989443347679277.Spec : Prop :=
  ∀ n, (P3394989443347679277.a n : ℤ) = A175648 (n + 1)

end A175648

/-! ## A175648.P2821734520992917152

`∩[A100493(n+1)-(n+1), A065516(n)+a(n-1)]` with `a(0)=0`
-/

namespace A175648.P2821734520992917152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100493 (n + 1) - (n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A065516 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175648.P2821734520992917152

namespace A175648

/-- `∩[A100493(n+1)-(n+1), A065516(n)+a(n-1)]` -/
def P2821734520992917152.Spec : Prop :=
  ∀ n, (P2821734520992917152.a n : ℤ) = A175648 (n + 1)

end A175648

/-! ## A175648.P14721349869426955592

`∩[A186621(n+1)-3, A001358(n+1)]`
-/

namespace A175648.P14721349869426955592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186621 (n + 1) - 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175648.P14721349869426955592

namespace A175648

/-- `∩[A186621(n+1)-3, A001358(n+1)]` -/
def P14721349869426955592.Spec : Prop :=
  ∀ n, (P14721349869426955592.a n : ℤ) = A175648 (n + 1)

end A175648

/-! ## A175648.P14160166034273166885

`A175664(1+n)-4`
-/

namespace A175648.P14160166034273166885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175664 (1 + n) - 4

end

end A175648.P14160166034273166885

namespace A175648

/-- `A175664(1+n)-4` -/
def P14160166034273166885.Spec : Prop :=
  ∀ n, P14160166034273166885.a n = A175648 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14160166034273166885.correct : P14160166034273166885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175648] [A175648.P14160166034273166885.a, A175648.P2620209135010887620.f1, A175648.P2620209135010887620.f2, A175648.P2620209135010887620.a] [A001358, A001358.P632087320844056370.a, A175664, A175664.P16197100699760102453.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a]

end A175648

/-! ## A175648.P14952041688537605532

`A023444(A105571(n+1))`
-/

namespace A175648.P14952041688537605532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A105571 (n + 1)).toNat

end

end A175648.P14952041688537605532

namespace A175648

/-- `A023444(A105571(n+1))` -/
def P14952041688537605532.Spec : Prop :=
  ∀ n, P14952041688537605532.a n = A175648 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14952041688537605532.correct : P14952041688537605532.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175648] [A175648.P14952041688537605532.a, A175648.P2620209135010887620.f1, A175648.P2620209135010887620.f2, A175648.P2620209135010887620.a] [A001358, A001358.P632087320844056370.a, A023444, A023444.P8712163668128210297.a, A105571, A105571.P16111528285224742405.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a]

end A175648

/-! ## A175648.P2119639611681798958

`A023446(A175664(1+n))`
-/

namespace A175648.P2119639611681798958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023446 (A175664 (1 + n)).toNat

end

end A175648.P2119639611681798958

namespace A175648

/-- `A023446(A175664(1+n))` -/
def P2119639611681798958.Spec : Prop :=
  ∀ n, P2119639611681798958.a n = A175648 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2119639611681798958.correct : P2119639611681798958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175648] [A175648.P2119639611681798958.a, A175648.P2620209135010887620.f1, A175648.P2620209135010887620.f2, A175648.P2620209135010887620.a] [A001358, A001358.P632087320844056370.a, A023446, A023446.P16124919383851026186.a, A175664, A175664.P16197100699760102453.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a]

end A175648

/-! ## A175648.P17290623277668599787

`eq[A001222(n+1), A323193(A200927(n+5)+1)]+1`
-/

namespace A175648.P17290623277668599787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323193 (A200927 (n + 5) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A175648.P17290623277668599787

namespace A175648

/-- `eq[A001222(n+1), A323193(A200927(n+5)+1)]+1` -/
def P17290623277668599787.Spec : Prop :=
  ∀ n, (P17290623277668599787.a n : ℤ) = A175648 (n + 1)

end A175648

/-!
# A175649: a(n) = sopf(n) + sopf(n+1).

The programs for A175649, the canonical program `A175649.P11283515364805416560` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175649 has offset 1).

The definition of A175649 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A008472(n+1)+A008472(n+2)` (program `A175649.P11283515364805416560`, by `A175649.P11283515364805416560.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175649.P11283515364805416560

`A008472(n+1)+A008472(n+2)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A175649

/-- `A008472(n+1)+A008472(n+2)` -/
def P11283515364805416560.Spec : Prop :=
  ∀ n, P11283515364805416560.a n = A175649 (n + 1)

theorem P11283515364805416560.correct : P11283515364805416560.Spec := by
  intro n
  simp only [A175649, Nat.add_sub_cancel]

end A175649

/-! ## A175649.P17311691641978437606

`∑[∑{p}[n+2, #]-∑{p}[n, #]]`
-/

namespace A175649.P17311691641978437606
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℤ) - ((∑ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175649.P17311691641978437606

namespace A175649

/-- `∑[∑{p}[n+2, #]-∑{p}[n, #]]` -/
def P17311691641978437606.Spec : Prop :=
  ∀ n, P17311691641978437606.a n = A175649 (n + 1)

end A175649

/-! ## A175649.P7409054491807050517

`∑{p}[n+1, #]+∑{p}[n+2, #]`
-/

namespace A175649.P7409054491807050517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), p + ∑ p ∈ Nat.primeFactors (f2 n), p

end

end A175649.P7409054491807050517

namespace A175649

/-- `∑{p}[n+1, #]+∑{p}[n+2, #]` -/
def P7409054491807050517.Spec : Prop :=
  ∀ n, (P7409054491807050517.a n : ℤ) = A175649 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7409054491807050517.correct : P7409054491807050517.Spec := by
  intro n
  simp only [A175649, Nat.add_sub_cancel, A175649.P7409054491807050517.f1, A175649.P7409054491807050517.f2, A175649.P7409054491807050517.a, A175649.P11283515364805416560.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175649

/-! ## A175649.P14319793477101801147

`A024924(n+2)-A024924(n)`
-/

namespace A175649.P14319793477101801147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024924 (n + 2) - A024924 n

end

end A175649.P14319793477101801147

namespace A175649

/-- `A024924(n+2)-A024924(n)` -/
def P14319793477101801147.Spec : Prop :=
  ∀ n, P14319793477101801147.a n = A175649 (n + 1)

end A175649

/-! ## A175649.P6492320992833201211

`Δ[A024924(n+1)+A024924(n)]`
-/

namespace A175649.P6492320992833201211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024924 (n + 1) + A024924 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175649.P6492320992833201211

namespace A175649

/-- `Δ[A024924(n+1)+A024924(n)]` -/
def P6492320992833201211.Spec : Prop :=
  ∀ n, P6492320992833201211.a n = A175649 (n + 1)

end A175649

/-! ## A175649.P17879584723756636086

`A254340(n+1)-A076694(n+2)`
-/

namespace A175649.P17879584723756636086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254340 (n + 1) - A076694 (n + 2)

end

end A175649.P17879584723756636086

namespace A175649

/-- `A254340(n+1)-A076694(n+2)` -/
def P17879584723756636086.Spec : Prop :=
  ∀ n, P17879584723756636086.a n = A175649 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17879584723756636086.correct : P17879584723756636086.Spec := by
  intro n
  simp only [A175649, Nat.add_sub_cancel, A175649.P17879584723756636086.a, A175649.P11283515364805416560.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A076694, A076694.P8693598391704263352.a, A254340, A254340.P17394909543363864002.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175649

/-! ## A175649.P78149806120040216

`A005069(n+1)+A005069(n+2)+2`
-/

namespace A175649.P78149806120040216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005069 (n + 1) + (A005069 (n + 2) + 2)

end

end A175649.P78149806120040216

namespace A175649

/-- `A005069(n+1)+A005069(n+2)+2` -/
def P78149806120040216.Spec : Prop :=
  ∀ n, P78149806120040216.a n = A175649 (n + 1)

end A175649

/-! ## A175649.P2381414438373001912

`A100030(n+1)+A100030(n+2)-2`
-/

namespace A175649.P2381414438373001912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100030 (n + 1) + (A100030 (n + 2) - 2)

end

end A175649.P2381414438373001912

namespace A175649

/-- `A100030(n+1)+A100030(n+2)-2` -/
def P2381414438373001912.Spec : Prop :=
  ∀ n, P2381414438373001912.a n = A175649 (n + 1)

end A175649

/-! ## A175649.P5828025391237431163

`A100030(n+2)+A091921(2*(n+1))`
-/

namespace A175649.P5828025391237431163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100030 (n + 2) + A091921 (2 * (n + 1))

end

end A175649.P5828025391237431163

namespace A175649

/-- `A100030(n+2)+A091921(2*(n+1))` -/
def P5828025391237431163.Spec : Prop :=
  ∀ n, P5828025391237431163.a n = A175649 (n + 1)

end A175649

/-! ## A175649.P697802519212322784

`A075653(2*(n+1))-A076694(2*(n+2))`
-/

namespace A175649.P697802519212322784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075653 (2 * (n + 1)) - A076694 (2 * (n + 2))

end

end A175649.P697802519212322784

namespace A175649

/-- `A075653(2*(n+1))-A076694(2*(n+2))` -/
def P697802519212322784.Spec : Prop :=
  ∀ n, P697802519212322784.a n = A175649 (n + 1)

end A175649

/-! ## A175649.P4213469949421170988

`∑{p}[A078636(n+1), #]`
-/

namespace A175649.P4213469949421170988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078636 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A175649.P4213469949421170988

namespace A175649

/-- `∑{p}[A078636(n+1), #]` -/
def P4213469949421170988.Spec : Prop :=
  ∀ n, (P4213469949421170988.a n : ℤ) = A175649 (n + 1)

end A175649

/-! ## A175649.P76497671457936687

`∑{p}[A083482(n+1), #]`
-/

namespace A175649.P76497671457936687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083482 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A175649.P76497671457936687

namespace A175649

/-- `∑{p}[A083482(n+1), #]` -/
def P76497671457936687.Spec : Prop :=
  ∀ n, (P76497671457936687.a n : ℤ) = A175649 (n + 1)

end A175649

/-! ## A175649.P4929668327599633915

`∑{p}[∑[(1+n)*2], #]`
-/

namespace A175649.P4929668327599633915
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), p

end

end A175649.P4929668327599633915

namespace A175649

/-- `∑{p}[∑[(1+n)*2], #]` -/
def P4929668327599633915.Spec : Prop :=
  ∀ n, (P4929668327599633915.a n : ℤ) = A175649 (n + 1)

end A175649

/-! ## A175649.P4606240988913098190

`A001414(A078636(n+1)/2)+2`
-/

namespace A175649.P4606240988913098190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (SequenceMachineLib.roundAway ((A078636 (n + 1) : ℚ) / 2)).toNat + 2

end

end A175649.P4606240988913098190

namespace A175649

/-- `A001414(A078636(n+1)/2)+2` -/
def P4606240988913098190.Spec : Prop :=
  ∀ n, P4606240988913098190.a n = A175649 (n + 1)

end A175649

/-! ## A175649.P5690502732766118049

`∑{p}[A000265(∑[n+1]), #]+2`
-/

namespace A175649.P5690502732766118049
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p + 2

end

end A175649.P5690502732766118049

namespace A175649

/-- `∑{p}[A000265(∑[n+1]), #]+2` -/
def P5690502732766118049.Spec : Prop :=
  ∀ n, (P5690502732766118049.a n : ℤ) = A175649 (n + 1)

end A175649

/-! ## A175649.P4595838992301407451

`A008475(∏{p}[(n+1)²+n+1, #])`
-/

namespace A175649.P4595838992301407451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A175649.P4595838992301407451

namespace A175649

/-- `A008475(∏{p}[(n+1)²+n+1, #])` -/
def P4595838992301407451.Spec : Prop :=
  ∀ n, P4595838992301407451.a n = A175649 (n + 1)

end A175649

/-! ## A175649.P15281769718400217701

`A001414(A078636(n+1))`
-/

namespace A175649.P15281769718400217701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A078636 (n + 1)).toNat

end

end A175649.P15281769718400217701

namespace A175649

/-- `A001414(A078636(n+1))` -/
def P15281769718400217701.Spec : Prop :=
  ∀ n, P15281769718400217701.a n = A175649 (n + 1)

end A175649

/-! ## A175649.P10011874610222701317

`A008472(A083482(n+1))`
-/

namespace A175649.P10011874610222701317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A083482 (n + 1)).toNat

end

end A175649.P10011874610222701317

namespace A175649

/-- `A008472(A083482(n+1))` -/
def P10011874610222701317.Spec : Prop :=
  ∀ n, P10011874610222701317.a n = A175649 (n + 1)

end A175649

/-! ## A175649.P4748291737770118319

`A008472(∑[2*(1+n)])`
-/

namespace A175649.P4748291737770118319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A175649.P4748291737770118319

namespace A175649

/-- `A008472(∑[2*(1+n)])` -/
def P4748291737770118319.Spec : Prop :=
  ∀ n, P4748291737770118319.a n = A175649 (n + 1)

end A175649

/-! ## A175649.P18129740928163294220

`A100030(∑[n+1])`
-/

namespace A175649.P18129740928163294220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100030 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A175649.P18129740928163294220

namespace A175649

/-- `A100030(∑[n+1])` -/
def P18129740928163294220.Spec : Prop :=
  ∀ n, P18129740928163294220.a n = A175649 (n + 1)

end A175649

/-!
# A175650: a(n)=A066031(n)/sopf(A066031(n)).

The programs for A175650, the canonical program `A175650.P8405905715889508886` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175650 has offset 1).

The definition of A175650 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A066031, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A175650.P8405905715889508886

`A066031(n+1)/A008472(A066031(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A175650

/-- `A066031(n+1)/A008472(A066031(n+1))` -/
def P8405905715889508886.Spec : Prop :=
  ∀ n, P8405905715889508886.a n = (A175650 (n + 1) : ℚ)

end A175650

/-! ## A175650.P7736815292803794927

`A164879(A066031(1+n))`
-/

namespace A175650.P7736815292803794927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164879 (A066031 (1 + n)).toNat

end

end A175650.P7736815292803794927

namespace A175650

/-- `A164879(A066031(1+n))` -/
def P7736815292803794927.Spec : Prop :=
  ∀ n, P7736815292803794927.a n = A175650 (n + 1)

end A175650

/-!
# A175651: Numbers n with property that sopf(n)+sopf(n+1) is a square.

The programs for A175651, there is no canonical definition to state claims against.
-/

/-! ## A175651.P15406548948588417721

`eq[1, A010052(A008472((n+2)*(n+1)))]+1`
-/

namespace A175651.P15406548948588417721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (A008472 ((n + 2) * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A175651.P15406548948588417721

/-! ## A175651.P4928697784731622616

`A344154(A014574(n+1))+A068212(n+3)`
-/

namespace A175651.P4928697784731622616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344154 (A014574 (n + 1)).toNat + A068212 (n + 3)

end

end A175651.P4928697784731622616

/-! ## A175651.P7158165380423097217

`A112055(A014574(n+1))-A359377(n+4)`
-/

namespace A175651.P7158165380423097217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112055 (A014574 (n + 1)).toNat - A359377 (n + 4)

end

end A175651.P7158165380423097217

/-!
# A175652: Squares in A175649.

The programs for A175652, there is no canonical definition to state claims against.
-/

/-! ## A175652.P7925747120016173100

`A175649(A175651(n+1))`
-/

namespace A175652.P7925747120016173100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175649 (A175651 (n + 1)).toNat

end

end A175652.P7925747120016173100

/-! ## A175652.P13954833443084343471

`A175653(1+n)²`
-/

namespace A175652.P13954833443084343471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175653 (1 + n) ^ 2

end

end A175652.P13954833443084343471

/-! ## A175652.P9620129708221796298

`A175653(n+1)^2`
-/

namespace A175652.P9620129708221796298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175653 (n + 1) ^ 2

end

end A175652.P9620129708221796298

/-! ## A175652.P7645220350905819178

`A000290(A175653(n+1))`
-/

namespace A175652.P7645220350905819178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A175653 (n + 1)).toNat

end

end A175652.P7645220350905819178

/-! ## A175652.P18429225693887959475

`A175653(A000027(n+1))*A175653(n+1)`
-/

namespace A175652.P18429225693887959475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175653 (A000027 (n + 1)).toNat * A175653 (n + 1)

end

end A175652.P18429225693887959475

/-! ## A175652.P15506623814336578339

`A175653(n+1)*A175653((n+1)%A001043(n+1))`
-/

namespace A175652.P15506623814336578339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175653 (n + 1) * A175653 (Int.tmod (n + 1 : ℤ) (A001043 (n + 1))).toNat

end

end A175652.P15506623814336578339

/-! ## A175652.P14817105887369094470

`A175653(n+1)%A175651(n+1)*A175653(n+1)`
-/

namespace A175652.P14817105887369094470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175653 (n + 1)) (A175651 (n + 1)) * A175653 (n + 1)

end

end A175652.P14817105887369094470

/-! ## A175652.P14685546469861329604

`filter[A175649(n+1), A010052(#)]`
-/

namespace A175652.P14685546469861329604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175649 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010052 (f1 j).toNat = 1) n)

end

end A175652.P14685546469861329604

/-!
# A175653: a(n) = sqrt(A175652(n)).

The programs for A175653, there is no canonical definition to state claims against.
-/

/-! ## A175653.P12082362379531229918

`sqrt(A175652(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A175653.P12082362379531229918
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A175652 (n + 1) : ℝ)

end

end A175653.P12082362379531229918

/-! ## A175653.P16469786847575926862

`A056926(A175652(1+n))`
-/

namespace A175653.P16469786847575926862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A175652 (1 + n)).toNat

end

end A175653.P16469786847575926862

/-! ## A175653.P11641825342187034461

`A329888(A175652(n+1)%A147573(n+1))`
-/

namespace A175653.P11641825342187034461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329888 (Int.tmod (A175652 (n + 1)) (A147573 (n + 1))).toNat

end

end A175653.P11641825342187034461

/-! ## A175653.P9801072537370795224

`A000196(A175652(n+1)+1)`
-/

namespace A175653.P9801072537370795224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A175652 (n + 1) + 1).toNat

end

end A175653.P9801072537370795224

/-! ## A175653.P5641352038916446837

`A004739(A175652(n+1)+1)`
-/

namespace A175653.P5641352038916446837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004739 (A175652 (n + 1) + 1).toNat

end

end A175653.P5641352038916446837

/-! ## A175653.P13844023978639919126

`A137735(A175652(n+1)+1)`
-/

namespace A175653.P13844023978639919126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 (A175652 (n + 1) + 1).toNat

end

end A175653.P13844023978639919126

/-! ## A175653.P7674856075260646781

`A209302(A175652(n+1)+1)-1`
-/

namespace A175653.P7674856075260646781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209302 (A175652 (n + 1) + 1).toNat - 1

end

end A175653.P7674856075260646781

/-! ## A175653.P395774114281337732

`A019554(2*A175652(n+1)-A175652(n+1))`
-/

namespace A175653.P395774114281337732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (2 * A175652 (n + 1) - A175652 (n + 1)).toNat

end

end A175653.P395774114281337732

/-! ## A175653.P17806430014836144612

`A331958(2*A175652(n+1)-A175652(n+1))`
-/

namespace A175653.P17806430014836144612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331958 (2 * A175652 (n + 1) - A175652 (n + 1)).toNat

end

end A175653.P17806430014836144612

/-! ## A175653.P9024680812157246151

`A329888(2*A175652(n+1))`
-/

namespace A175653.P9024680812157246151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329888 (2 * A175652 (n + 1)).toNat

end

end A175653.P9024680812157246151

/-! ## A175653.P12185656427617619781

`A331958(2*A175652(n+1))`
-/

namespace A175653.P12185656427617619781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331958 (2 * A175652 (n + 1)).toNat

end

end A175653.P12185656427617619781

/-! ## A175653.P14996168821939504933

`A019554(2*A175652(n+1))/2`
-/

namespace A175653.P14996168821939504933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019554 (2 * A175652 (n + 1)).toNat : ℚ) / 2

end

end A175653.P14996168821939504933

/-!
# A175654: Eight bishops and one elephant on a 3 X 3 chessboard. G.f.: (1 - x - x^2)/(1 - 3*x - x^2 + 6*x^3).

The programs for A175654, the canonical program `A175654.P10714757702589374977` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175654 has offset 0).

The definition of A175654 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175654.P1073878325381345905

`ogf((1-x-x^2)/(1-3x-x^2+6x^3))`
-/

namespace A175654.P1073878325381345905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -3, -1, 6] n

end

end A175654.P1073878325381345905

namespace A175654

/-- `ogf((1-x-x^2)/(1-3x-x^2+6x^3))` -/
def P1073878325381345905.Spec : Prop :=
  ∀ n, P1073878325381345905.a n = A175654 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1073878325381345905.correct : P1073878325381345905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175654] [A175654.P1073878325381345905.a, A175654.P10714757702589374977.a] [A006138, A006138.P15860689588633707279.a]

end A175654

/-! ## A175654.P10714757702589374977

`2*A006138(n)-2^n`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A175654

/-- `2*A006138(n)-2^n` -/
def P10714757702589374977.Spec : Prop :=
  ∀ n, P10714757702589374977.a n = A175654 n

theorem P10714757702589374977.correct : P10714757702589374977.Spec := by
  intro n
  simp only [A175654]

end A175654

/-! ## A175654.P13465785199355763341

`3*a(n-1)+a(n-2)-6*a(n-3)` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A175654.P13465785199355763341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  3 * a (n - 1) + a (n - 2) - 6 * a (n - 3)

end

end A175654.P13465785199355763341

namespace A175654

/-- `3*a(n-1)+a(n-2)-6*a(n-3)` -/
def P13465785199355763341.Spec : Prop :=
  ∀ n, P13465785199355763341.a n = A175654 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13465785199355763341.correct : P13465785199355763341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175654] [A175654.P13465785199355763341.a, A175654.P10714757702589374977.a] [A006138, A006138.P15860689588633707279.a]

end A175654

/-! ## A175654.P149448346810737075

`A175655(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A175654.P149448346810737075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A175655 (n - 1) + a (n - 1)

end

end A175654.P149448346810737075

namespace A175654

/-- `A175655(n-1)+a(n-1)` -/
def P149448346810737075.Spec : Prop :=
  ∀ n, P149448346810737075.a n = A175654 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P149448346810737075.correct : P149448346810737075.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175654] [A175654.P149448346810737075.a, A175654.P10714757702589374977.a] [A006138, A006138.P15860689588633707279.a, A175655, A175655.P16718092136169777808.a]

end A175654

/-! ## A175654.P7745206163058218716

`∑[A175655(A004273(n)-n)]`
-/

namespace A175654.P7745206163058218716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175655 (A004273 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175654.P7745206163058218716

namespace A175654

/-- `∑[A175655(A004273(n)-n)]` -/
def P7745206163058218716.Spec : Prop :=
  ∀ n, P7745206163058218716.a n = A175654 n

end A175654

/-! ## A175654.P10589451017471939129

`∑[2*A105476(n)]-A000079(n)`
-/

namespace A175654.P10589451017471939129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A105476 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000079 n

end

end A175654.P10589451017471939129

namespace A175654

/-- `∑[2*A105476(n)]-A000079(n)` -/
def P10589451017471939129.Spec : Prop :=
  ∀ n, P10589451017471939129.a n = A175654 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10589451017471939129.correct : P10589451017471939129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175654] [A175654.P10589451017471939129.f1, A175654.P10589451017471939129.a, A175654.P10714757702589374977.a] [A000079, A000079.P10855139691139572931.a, A006138, A006138.P15860689588633707279.a, A105476, A105476.P5613325516819084270.a]

end A175654

/-! ## A175654.P133292725481243793

`∑[A175655(A004526(A004273(n)))]`
-/

namespace A175654.P133292725481243793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175655 (A004526 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175654.P133292725481243793

namespace A175654

/-- `∑[A175655(A004526(A004273(n)))]` -/
def P133292725481243793.Spec : Prop :=
  ∀ n, P133292725481243793.a n = A175654 n

end A175654

/-! ## A175654.P16192816538852338508

`A006138(n)+A006138(n)-A000079(n)`
-/

namespace A175654.P16192816538852338508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006138 n + (A006138 n - A000079 n)

end

end A175654.P16192816538852338508

namespace A175654

/-- `A006138(n)+A006138(n)-A000079(n)` -/
def P16192816538852338508.Spec : Prop :=
  ∀ n, P16192816538852338508.a n = A175654 n

/-- Found by the tactic `unfold_references`. -/
theorem P16192816538852338508.correct : P16192816538852338508.Spec := by
  intro n
  simp only [A175654, Nat.add_sub_cancel, A175654.P16192816538852338508.a, A175654.P10714757702589374977.a, A000079, A000079.P10855139691139572931.a, A006138, A006138.P15860689588633707279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175654

/-! ## A175654.P5321637949202877493

`A006130(n+1)+A052533(n)-A000079(n)`
-/

namespace A175654.P5321637949202877493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006130 (n + 1) + (A052533 n - A000079 n)

end

end A175654.P5321637949202877493

namespace A175654

/-- `A006130(n+1)+A052533(n)-A000079(n)` -/
def P5321637949202877493.Spec : Prop :=
  ∀ n, P5321637949202877493.a n = A175654 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5321637949202877493.correct : P5321637949202877493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175654] [A175654.P5321637949202877493.a, A175654.P10714757702589374977.a] [A000079, A000079.P10855139691139572931.a, A006130, A006130.P11919030218141454006.a, A006138, A006138.P15860689588633707279.a, A052533, A052533.P16869979869100875161.a]

end A175654

/-! ## A175654.P3614556404816030869

`(A175655(n+1)-2^n)/3`
-/

namespace A175654.P3614556404816030869
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175655 (n + 1) - (2 ^ n : ℤ) : ℚ) / 3

end

end A175654.P3614556404816030869

namespace A175654

/-- `(A175655(n+1)-2^n)/3` -/
def P3614556404816030869.Spec : Prop :=
  ∀ n, P3614556404816030869.a n = (A175654 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3614556404816030869.correct : P3614556404816030869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175654] [A175654.P3614556404816030869.a, A175654.P10714757702589374977.a] [A006138, A006138.P15860689588633707279.a, A175655, A175655.P16718092136169777808.a]

end A175654

/-! ## A175654.P11517366131299409823

`∑[A175655(n)]+1-A175655(n)`
-/

namespace A175654.P11517366131299409823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175655 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A175655 n)

end

end A175654.P11517366131299409823

namespace A175654

/-- `∑[A175655(n)]+1-A175655(n)` -/
def P11517366131299409823.Spec : Prop :=
  ∀ n, P11517366131299409823.a n = A175654 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11517366131299409823.correct : P11517366131299409823.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175654] [A175654.P11517366131299409823.f1, A175654.P11517366131299409823.a, A175654.P10714757702589374977.a] [A006138, A006138.P15860689588633707279.a, A175655, A175655.P16718092136169777808.a]

end A175654

/-! ## A175654.P14528341013282500990

`A175655(n+1)-(A228661(n+1)+A175655(n))`
-/

namespace A175654.P14528341013282500990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175655 (n + 1) - (A228661 (n + 1) + A175655 n)

end

end A175654.P14528341013282500990

namespace A175654

/-- `A175655(n+1)-(A228661(n+1)+A175655(n))` -/
def P14528341013282500990.Spec : Prop :=
  ∀ n, P14528341013282500990.a n = A175654 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14528341013282500990.correct : P14528341013282500990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175654] [A175654.P14528341013282500990.a, A175654.P10714757702589374977.a] [A006138, A006138.P15860689588633707279.a, A175655, A175655.P16718092136169777808.a, A228661, A228661.P9753053547265802163.a]

end A175654

/-!
# A175655: Eight bishops and one elephant on a 3 X 3 chessboard. G.f.: (1+x-5*x^2)/(1-3*x-x^2+6*x^3).

The programs for A175655, the canonical program `A175655.P16718092136169777808` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175655 has offset 0).

The definition of A175655 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175655.P1830873672230773652

`ogf((1+x-5x^2)/(1-3x-x^2+6x^3))`
-/

namespace A175655.P1830873672230773652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -5] [1, -3, -1, 6] n

end

end A175655.P1830873672230773652

namespace A175655

/-- `ogf((1+x-5x^2)/(1-3x-x^2+6x^3))` -/
def P1830873672230773652.Spec : Prop :=
  ∀ n, P1830873672230773652.a n = A175655 n

/-- Found by the tactic `generating_function`. -/
theorem P1830873672230773652.correct : P1830873672230773652.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A175655, Nat.add_sub_cancel, A175655.P1830873672230773652.a, A175655.P16718092136169777808.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A175655

/-! ## A175655.P16718092136169777808

`3*a(n-1)+a(n-2)-6*a(n-3)` with `a(0)=1, a(1)=4, a(2)=8`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175655

/-- `3*a(n-1)+a(n-2)-6*a(n-3)` -/
def P16718092136169777808.Spec : Prop :=
  ∀ n, P16718092136169777808.a n = A175655 n

theorem P16718092136169777808.correct : P16718092136169777808.Spec := by
  intro n
  simp only [A175655]

end A175655

/-! ## A175655.P14198919330341230914

`A384614(n+1)-2^n`
-/

namespace A175655.P14198919330341230914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384614 (n + 1) - (2 ^ n : ℤ)

end

end A175655.P14198919330341230914

namespace A175655

/-- `A384614(n+1)-2^n` -/
def P14198919330341230914.Spec : Prop :=
  ∀ n, P14198919330341230914.a n = A175655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14198919330341230914.correct : P14198919330341230914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175655] [A175655.P14198919330341230914.a, A175655.P16718092136169777808.a] [A384614, A384614.P1186288960258121026.a]

end A175655

/-! ## A175655.P981616004967540093

`A052533(n)+A274977(n)-A000079(n)`
-/

namespace A175655.P981616004967540093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052533 n + (A274977 n - A000079 n)

end

end A175655.P981616004967540093

namespace A175655

/-- `A052533(n)+A274977(n)-A000079(n)` -/
def P981616004967540093.Spec : Prop :=
  ∀ n, P981616004967540093.a n = A175655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P981616004967540093.correct : P981616004967540093.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175655] [A175655.P981616004967540093.a, A175655.P16718092136169777808.a] [A000079, A000079.P10855139691139572931.a, A052533, A052533.P16869979869100875161.a, A274977, A274977.P4109414490029570491.a]

end A175655

/-! ## A175655.P7612933007040836251

`A006130(n+1)+A175654(n)-A006138(n)`
-/

namespace A175655.P7612933007040836251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006130 (n + 1) + (A175654 n - A006138 n)

end

end A175655.P7612933007040836251

namespace A175655

/-- `A006130(n+1)+A175654(n)-A006138(n)` -/
def P7612933007040836251.Spec : Prop :=
  ∀ n, P7612933007040836251.a n = A175655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7612933007040836251.correct : P7612933007040836251.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175655] [A175655.P7612933007040836251.a, A175655.P16718092136169777808.a] [A006130, A006130.P11919030218141454006.a, A006138, A006138.P15860689588633707279.a, A175654, A175654.P10714757702589374977.a]

end A175655

/-! ## A175655.P9618833695837006280

`A175654(n)+A274977(n)-A006130(n+1)`
-/

namespace A175655.P9618833695837006280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175654 n + (A274977 n - A006130 (n + 1))

end

end A175655.P9618833695837006280

namespace A175655

/-- `A175654(n)+A274977(n)-A006130(n+1)` -/
def P9618833695837006280.Spec : Prop :=
  ∀ n, P9618833695837006280.a n = A175655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9618833695837006280.correct : P9618833695837006280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175655] [A175655.P9618833695837006280.a, A175655.P16718092136169777808.a] [A006130, A006130.P11919030218141454006.a, A175654, A175654.P10714757702589374977.a, A274977, A274977.P4109414490029570491.a, A006138, A006138.P15860689588633707279.a]

end A175655

/-! ## A175655.P12516572291409710629

`A105476(n+1)+A105476(n+1)-A000079(n)`
-/

namespace A175655.P12516572291409710629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105476 (n + 1) + (A105476 (n + 1) - A000079 n)

end

end A175655.P12516572291409710629

namespace A175655

/-- `A105476(n+1)+A105476(n+1)-A000079(n)` -/
def P12516572291409710629.Spec : Prop :=
  ∀ n, P12516572291409710629.a n = A175655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12516572291409710629.correct : P12516572291409710629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175655] [A175655.P12516572291409710629.a, A175655.P16718092136169777808.a] [A000079, A000079.P10855139691139572931.a, A105476, A105476.P5613325516819084270.a]

end A175655

/-! ## A175655.P4481384641476681888

`Δ[A175654(n)]`
-/

namespace A175655.P4481384641476681888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175654 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175655.P4481384641476681888

namespace A175655

/-- `Δ[A175654(n)]` -/
def P4481384641476681888.Spec : Prop :=
  ∀ n, P4481384641476681888.a n = A175655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4481384641476681888.correct : P4481384641476681888.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175655] [A175655.P4481384641476681888.f1, A175655.P4481384641476681888.a, A175655.P16718092136169777808.a] [A175654, A175654.P10714757702589374977.a, A006138, A006138.P15860689588633707279.a]

end A175655

/-! ## A175655.P13956520278009735151

`A175654(n+1)-A175654(n)`
-/

namespace A175655.P13956520278009735151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175654 (n + 1) - A175654 n

end

end A175655.P13956520278009735151

namespace A175655

/-- `A175654(n+1)-A175654(n)` -/
def P13956520278009735151.Spec : Prop :=
  ∀ n, P13956520278009735151.a n = A175655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13956520278009735151.correct : P13956520278009735151.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175655] [A175655.P13956520278009735151.a, A175655.P16718092136169777808.a] [A175654, A175654.P10714757702589374977.a, A006138, A006138.P15860689588633707279.a]

end A175655

/-! ## A175655.P16154359629015771434

`Δ[2*A006138(n)-A000079(n)]`
-/

namespace A175655.P16154359629015771434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006138 n - A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175655.P16154359629015771434

namespace A175655

/-- `Δ[2*A006138(n)-A000079(n)]` -/
def P16154359629015771434.Spec : Prop :=
  ∀ n, P16154359629015771434.a n = A175655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16154359629015771434.correct : P16154359629015771434.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175655] [A175655.P16154359629015771434.f1, A175655.P16154359629015771434.a, A175655.P16718092136169777808.a] [A000079, A000079.P10855139691139572931.a, A006138, A006138.P15860689588633707279.a]

end A175655

/-! ## A175655.P14528070574223381883

`Δ[∑[2*A105476(n)]-A000079(n)]`
-/

namespace A175655.P14528070574223381883
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A105476 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175655.P14528070574223381883

namespace A175655

/-- `Δ[∑[2*A105476(n)]-A000079(n)]` -/
def P14528070574223381883.Spec : Prop :=
  ∀ n, P14528070574223381883.a n = A175655 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14528070574223381883.correct : P14528070574223381883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175655] [A175655.P14528070574223381883.f2, A175655.P14528070574223381883.f1, A175655.P14528070574223381883.a, A175655.P16718092136169777808.a] [A000079, A000079.P10855139691139572931.a, A105476, A105476.P5613325516819084270.a]

end A175655

/-!
# A175656: Eight bishops and one elephant on a 3 X 3 chessboard. G.f.: (1-3*x^2)/(1-3*x+4*x^3).

The programs for A175656, the canonical program `A175656.P11648246623619363338` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175656 has offset 0).

The definition of A175656 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175656.P11134392899657012681

`ogf((1-3x^2)/(1-3x+4x^3))`
-/

namespace A175656.P11134392899657012681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3] [1, -3, 0, 4] n

end

end A175656.P11134392899657012681

namespace A175656

/-- `ogf((1-3x^2)/(1-3x+4x^3))` -/
def P11134392899657012681.Spec : Prop :=
  ∀ n, P11134392899657012681.a n = A175656 n

/-- Found by the tactic `generating_function`. -/
theorem P11134392899657012681.correct : P11134392899657012681.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A175656, Nat.add_sub_cancel, A175656.P11134392899657012681.a, A175656.P11648246623619363338.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A175656

/-! ## A175656.P11648246623619363338

`3*a(n-1)-4*a(n-3)` with `a(0)=1, a(1)=3, a(2)=6`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175656

/-- `3*a(n-1)-4*a(n-3)` -/
def P11648246623619363338.Spec : Prop :=
  ∀ n, P11648246623619363338.a n = A175656 n

theorem P11648246623619363338.correct : P11648246623619363338.Spec := by
  intro n
  simp only [A175656]

end A175656

/-! ## A175656.P9763015346571801702

`((3*n+22)*2^n-4*(-1)^n)/18`
-/

namespace A175656.P9763015346571801702
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((3 * n + 22) * 2 ^ n : ℤ) - 4 * (-1) ^ n : ℚ) / 18

end

end A175656.P9763015346571801702

namespace A175656

/-- `((3*n+22)*2^n-4*(-1)^n)/18` -/
def P9763015346571801702.Spec : Prop :=
  ∀ n, P9763015346571801702.a n = (A175656 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9763015346571801702.correct : P9763015346571801702.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A175656, Nat.add_sub_cancel, A175656.P9763015346571801702.a, A175656.P11648246623619363338.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h3 := ih m (by omega)
      simp only [A175656, Nat.add_sub_cancel, A175656.P9763015346571801702.a, A175656.P11648246623619363338.a, SequenceMachineLib.memo_apply] at h1 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h3 ⊢
      rw [← h1, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A175656

/-! ## A175656.P1373707489517509403

`∑[A219751(n+3)]+1`
-/

namespace A175656.P1373707489517509403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219751 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A175656.P1373707489517509403

namespace A175656

/-- `∑[A219751(n+3)]+1` -/
def P1373707489517509403.Spec : Prop :=
  ∀ n, P1373707489517509403.a n = A175656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1373707489517509403.correct : P1373707489517509403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175656] [A175656.P1373707489517509403.f1, A175656.P1373707489517509403.a, A175656.P11648246623619363338.a] [A219751, A219751.P17769990712458853301.a]

end A175656

/-! ## A175656.P12079243169573553597

`A172481(n)+A001045(n)`
-/

namespace A175656.P12079243169573553597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 n + A001045 n

end

end A175656.P12079243169573553597

namespace A175656

/-- `A172481(n)+A001045(n)` -/
def P12079243169573553597.Spec : Prop :=
  ∀ n, P12079243169573553597.a n = A175656 n

end A175656

/-! ## A175656.P16622089402860148447

`A291023(n)+A078008(n)`
-/

namespace A175656.P16622089402860148447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291023 n + A078008 n

end

end A175656.P16622089402860148447

namespace A175656

/-- `A291023(n)+A078008(n)` -/
def P16622089402860148447.Spec : Prop :=
  ∀ n, P16622089402860148447.a n = A175656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16622089402860148447.correct : P16622089402860148447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175656] [A175656.P16622089402860148447.a, A175656.P11648246623619363338.a] [A078008, A078008.P1209086084566211837.a, A291023, A291023.P16630015558338509483.a]

end A175656

/-! ## A175656.P14889928308972163255

`A062092(n)-A139790(n)`
-/

namespace A175656.P14889928308972163255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062092 n - A139790 n

end

end A175656.P14889928308972163255

namespace A175656

/-- `A062092(n)-A139790(n)` -/
def P14889928308972163255.Spec : Prop :=
  ∀ n, P14889928308972163255.a n = A175656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14889928308972163255.correct : P14889928308972163255.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175656] [A175656.P14889928308972163255.a, A175656.P11648246623619363338.a] [A062092, A062092.P5590046047606823603.a, A139790, A139790.P14669236720214145597.a]

end A175656

/-! ## A175656.P16822775470689039517

`A136298(n+1)-A001045(n+1)`
-/

namespace A175656.P16822775470689039517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136298 (n + 1) - A001045 (n + 1)

end

end A175656.P16822775470689039517

namespace A175656

/-- `A136298(n+1)-A001045(n+1)` -/
def P16822775470689039517.Spec : Prop :=
  ∀ n, P16822775470689039517.a n = A175656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16822775470689039517.correct : P16822775470689039517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175656] [A175656.P16822775470689039517.a, A175656.P11648246623619363338.a] [A001045, A001045.P7867134490160464591.a, A136298, A136298.P9408471787013603673.a]

end A175656

/-! ## A175656.P14476772171272248061

`A131666(n+1)+A172481(n)+A113405(n)`
-/

namespace A175656.P14476772171272248061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131666 (n + 1) + (A172481 n + A113405 n)

end

end A175656.P14476772171272248061

namespace A175656

/-- `A131666(n+1)+A172481(n)+A113405(n)` -/
def P14476772171272248061.Spec : Prop :=
  ∀ n, P14476772171272248061.a n = A175656 n

end A175656

/-! ## A175656.P1402761548413367846

`A005578(n+1)+A172481(n)-A005578(n)`
-/

namespace A175656.P1402761548413367846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005578 (n + 1) + (A172481 n - A005578 n)

end

end A175656.P1402761548413367846

namespace A175656

/-- `A005578(n+1)+A172481(n)-A005578(n)` -/
def P1402761548413367846.Spec : Prop :=
  ∀ n, P1402761548413367846.a n = A175656 n

end A175656

/-! ## A175656.P6122793225770092696

`A136298(n+1)-(A113954(n+1)+A113954(n))`
-/

namespace A175656.P6122793225770092696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136298 (n + 1) - (A113954 (n + 1) + A113954 n)

end

end A175656.P6122793225770092696

namespace A175656

/-- `A136298(n+1)-(A113954(n+1)+A113954(n))` -/
def P6122793225770092696.Spec : Prop :=
  ∀ n, P6122793225770092696.a n = A175656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6122793225770092696.correct : P6122793225770092696.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175656] [A175656.P6122793225770092696.a, A175656.P11648246623619363338.a] [A113954, A113954.P4316137840645589250.a, A136298, A136298.P9408471787013603673.a]

end A175656

/-! ## A175656.P18019949097110055294

`Δ[A172481(n)]`
-/

namespace A175656.P18019949097110055294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175656.P18019949097110055294

namespace A175656

/-- `Δ[A172481(n)]` -/
def P18019949097110055294.Spec : Prop :=
  ∀ n, P18019949097110055294.a n = A175656 n

end A175656

/-! ## A175656.P7920690592697209111

`A109975(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A175656.P7920690592697209111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A109975 (n + 1) - a (n - 1)

end

end A175656.P7920690592697209111

namespace A175656

/-- `A109975(n+1)-a(n-1)` -/
def P7920690592697209111.Spec : Prop :=
  ∀ n, P7920690592697209111.a n = A175656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7920690592697209111.correct : P7920690592697209111.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175656] [A175656.P7920690592697209111.a, A175656.P11648246623619363338.a] [A109975, A109975.P7256895854397243308.a]

end A175656

/-! ## A175656.P14270677367187502300

`A034007(n+2)-a(n-1)` with `a(0)=1`
-/

namespace A175656.P14270677367187502300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A034007 (n + 2) - a (n - 1)

end

end A175656.P14270677367187502300

namespace A175656

/-- `A034007(n+2)-a(n-1)` -/
def P14270677367187502300.Spec : Prop :=
  ∀ n, P14270677367187502300.a n = A175656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14270677367187502300.correct : P14270677367187502300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175656] [A175656.P14270677367187502300.a, A175656.P11648246623619363338.a] [A034007, A034007.P5421001101609535541.a]

end A175656

/-! ## A175656.P6257321428188666085

`A045623(n)+2^n-a(n-1)` with `a(0)=1`
-/

namespace A175656.P6257321428188666085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A045623 n + (2 ^ n : ℤ) - a (n - 1)

end

end A175656.P6257321428188666085

namespace A175656

/-- `A045623(n)+2^n-a(n-1)` -/
def P6257321428188666085.Spec : Prop :=
  ∀ n, P6257321428188666085.a n = A175656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6257321428188666085.correct : P6257321428188666085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175656] [A175656.P6257321428188666085.a, A175656.P11648246623619363338.a] [A045623, A045623.P6583215818188714141.a]

end A175656

/-! ## A175656.P8518790176270974691

`A139790(n)+A045883(n)`
-/

namespace A175656.P8518790176270974691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139790 n + A045883 n

end

end A175656.P8518790176270974691

namespace A175656

/-- `A139790(n)+A045883(n)` -/
def P8518790176270974691.Spec : Prop :=
  ∀ n, P8518790176270974691.a n = A175656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8518790176270974691.correct : P8518790176270974691.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175656] [A175656.P8518790176270974691.a, A175656.P11648246623619363338.a] [A045883, A045883.P18250751842134863464.a, A139790, A139790.P14669236720214145597.a]

end A175656

/-! ## A175656.P431673163087892354

`A172481(n+1)-A172481(n)`
-/

namespace A175656.P431673163087892354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 (n + 1) - A172481 n

end

end A175656.P431673163087892354

namespace A175656

/-- `A172481(n+1)-A172481(n)` -/
def P431673163087892354.Spec : Prop :=
  ∀ n, P431673163087892354.a n = A175656 n

end A175656

/-! ## A175656.P3310668871627396515

`A283642(n)+A140960(n)/2`
-/

namespace A175656.P3310668871627396515
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A283642 n : ℚ) + (A140960 n : ℚ) / 2

end

end A175656.P3310668871627396515

namespace A175656

/-- `A283642(n)+A140960(n)/2` -/
def P3310668871627396515.Spec : Prop :=
  ∀ n, P3310668871627396515.a n = (A175656 n : ℚ)

end A175656

/-! ## A175656.P9874803491286659043

`Δ[A136298(n+1)-A000225(n)]`
-/

namespace A175656.P9874803491286659043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136298 (n + 1) - A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175656.P9874803491286659043

namespace A175656

/-- `Δ[A136298(n+1)-A000225(n)]` -/
def P9874803491286659043.Spec : Prop :=
  ∀ n, P9874803491286659043.a n = A175656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9874803491286659043.correct : P9874803491286659043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175656] [A175656.P9874803491286659043.f1, A175656.P9874803491286659043.a, A175656.P11648246623619363338.a] [A000225, A000225.P6535533121115206393.a, A136298, A136298.P9408471787013603673.a]

end A175656

/-! ## A175656.P13619016604239511212

`A045883(n)-(A140960(n)-A172481(n))`
-/

namespace A175656.P13619016604239511212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045883 n - (A140960 n - A172481 n)

end

end A175656.P13619016604239511212

namespace A175656

/-- `A045883(n)-(A140960(n)-A172481(n))` -/
def P13619016604239511212.Spec : Prop :=
  ∀ n, P13619016604239511212.a n = A175656 n

end A175656

/-!
# A175657: Eight bishops and one elephant on a 3 X 3 chessboard: a(n) = 3*2^n - 2*F(n+1), with F(n) = A000045(n).

The programs for A175657, the canonical program `A175657.P3585163308065695257` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175657 has offset 0).

The definition of A175657 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*2^n-2*A000045(n+1)` (program `A175657.P3585163308065695257`, by `A175657.P3585163308065695257.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175657.P6698372961241775476

`ogf((1+x-3x^2)/(1-3x+x^2+2x^3))`
-/

namespace A175657.P6698372961241775476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -3] [1, -3, 1, 2] n

end

end A175657.P6698372961241775476

namespace A175657

/-- `ogf((1+x-3x^2)/(1-3x+x^2+2x^3))` -/
def P6698372961241775476.Spec : Prop :=
  ∀ n, P6698372961241775476.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6698372961241775476.correct : P6698372961241775476.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P6698372961241775476.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a]

end A175657

/-! ## A175657.P205576946187073461

`3*a(n-1)-a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=4, a(2)=8`
-/

namespace A175657.P205576946187073461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 8] fun n a =>
  3 * a (n - 1) - a (n - 2) - 2 * a (n - 3)

end

end A175657.P205576946187073461

namespace A175657

/-- `3*a(n-1)-a(n-2)-2*a(n-3)` -/
def P205576946187073461.Spec : Prop :=
  ∀ n, P205576946187073461.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P205576946187073461.correct : P205576946187073461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P205576946187073461.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a]

end A175657

/-! ## A175657.P3585163308065695257

`3*2^n-2*A000045(n+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A175657

/-- `3*2^n-2*A000045(n+1)` -/
def P3585163308065695257.Spec : Prop :=
  ∀ n, P3585163308065695257.a n = A175657 n

theorem P3585163308065695257.correct : P3585163308065695257.Spec := by
  intro n
  simp only [A175657]

end A175657

/-! ## A175657.P8689538784019533588

`Δ[A167821(n+1)]+2^n`
-/

namespace A175657.P8689538784019533588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (2 ^ n : ℤ)

end

end A175657.P8689538784019533588

namespace A175657

/-- `Δ[A167821(n+1)]+2^n` -/
def P8689538784019533588.Spec : Prop :=
  ∀ n, P8689538784019533588.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8689538784019533588.correct : P8689538784019533588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P8689538784019533588.f1, A175657.P8689538784019533588.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A167821, A167821.P7964156617973824438.a, A008466, A008466.P13225017953189168160.a]

end A175657

/-! ## A175657.P7560316003573942835

`2*(A000045(n-2)+a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A175657.P7560316003573942835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 * (A000045 (n - 2) + a (n - 1))

end

end A175657.P7560316003573942835

namespace A175657

/-- `2*(A000045(n-2)+a(n-1))` -/
def P7560316003573942835.Spec : Prop :=
  ∀ n, P7560316003573942835.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7560316003573942835.correct : P7560316003573942835.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P7560316003573942835.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a]

end A175657

/-! ## A175657.P6854695136487288848

`A104004(n)+A000045(n)`
-/

namespace A175657.P6854695136487288848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104004 n + A000045 n

end

end A175657.P6854695136487288848

namespace A175657

/-- `A104004(n)+A000045(n)` -/
def P6854695136487288848.Spec : Prop :=
  ∀ n, P6854695136487288848.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6854695136487288848.correct : P6854695136487288848.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P6854695136487288848.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A104004, A104004.P7340394545924989123.a]

end A175657

/-! ## A175657.P17501136104453192485

`A221719(n)+A001611(n)`
-/

namespace A175657.P17501136104453192485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221719 n + A001611 n

end

end A175657.P17501136104453192485

namespace A175657

/-- `A221719(n)+A001611(n)` -/
def P17501136104453192485.Spec : Prop :=
  ∀ n, P17501136104453192485.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17501136104453192485.correct : P17501136104453192485.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P17501136104453192485.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, A221719, A221719.P12211535061211735157.a]

end A175657

/-! ## A175657.P9035371127709473475

`A126646(n)+A119587(n)`
-/

namespace A175657.P9035371127709473475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n + A119587 n

end

end A175657.P9035371127709473475

namespace A175657

/-- `A126646(n)+A119587(n)` -/
def P9035371127709473475.Spec : Prop :=
  ∀ n, P9035371127709473475.a n = A175657 n

/-- Found by the tactic `unfold_references`. -/
theorem P9035371127709473475.correct : P9035371127709473475.Spec := by
  intro n
  simp only [A175657, Nat.add_sub_cancel, A175657.P9035371127709473475.a, A175657.P3585163308065695257.a, A000045, A000045.P11838749114346432762.a, A119587, A119587.P10188096917335011002.a, A126646, A126646.P3746310572697910447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A175657

/-! ## A175657.P10085517597504438302

`A027973(n)-A008466(n)`
-/

namespace A175657.P10085517597504438302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027973 n - A008466 n

end

end A175657.P10085517597504438302

namespace A175657

/-- `A027973(n)-A008466(n)` -/
def P10085517597504438302.Spec : Prop :=
  ∀ n, P10085517597504438302.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10085517597504438302.correct : P10085517597504438302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P10085517597504438302.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A008466, A008466.P13225017953189168160.a, A027973, A027973.P9190684312944023140.a, A000032, A000032.P8352177345629330861.a]

end A175657

/-! ## A175657.P3333360168153634563

`A153893(n)-A001595(n)`
-/

namespace A175657.P3333360168153634563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153893 n - A001595 n

end

end A175657.P3333360168153634563

namespace A175657

/-- `A153893(n)-A001595(n)` -/
def P3333360168153634563.Spec : Prop :=
  ∀ n, P3333360168153634563.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3333360168153634563.correct : P3333360168153634563.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P3333360168153634563.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A001595, A001595.P7415644279485961533.a, A153893, A153893.P14487975062432883580.a]

end A175657

/-! ## A175657.P11038423024963186547

`A175661(n)-A027934(n)`
-/

namespace A175657.P11038423024963186547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175661 n - A027934 n

end

end A175657.P11038423024963186547

namespace A175657

/-- `A175661(n)-A027934(n)` -/
def P11038423024963186547.Spec : Prop :=
  ∀ n, P11038423024963186547.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11038423024963186547.correct : P11038423024963186547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P11038423024963186547.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A027934, A027934.P16798785412658734534.a, A175661, A175661.P8072801347838773586.a]

end A175657

/-! ## A175657.P772643683981412590

`A007283(n)-∑[A118658(n)]`
-/

namespace A175657.P772643683981412590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175657.P772643683981412590

namespace A175657

/-- `A007283(n)-∑[A118658(n)]` -/
def P772643683981412590.Spec : Prop :=
  ∀ n, P772643683981412590.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P772643683981412590.correct : P772643683981412590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P772643683981412590.f1, A175657.P772643683981412590.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A007283, A007283.P7218590649391847614.a, A118658, A118658.P8652943087803871292.a]

end A175657

/-! ## A175657.P10230006998900838708

`A119587(n)+A000225(n+1)`
-/

namespace A175657.P10230006998900838708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119587 n + A000225 (n + 1)

end

end A175657.P10230006998900838708

namespace A175657

/-- `A119587(n)+A000225(n+1)` -/
def P10230006998900838708.Spec : Prop :=
  ∀ n, P10230006998900838708.a n = A175657 n

/-- Found by the tactic `unfold_references`. -/
theorem P10230006998900838708.correct : P10230006998900838708.Spec := by
  intro n
  simp only [A175657, Nat.add_sub_cancel, A175657.P10230006998900838708.a, A175657.P3585163308065695257.a, A000045, A000045.P11838749114346432762.a, A000225, A000225.P6535533121115206393.a, A119587, A119587.P10188096917335011002.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175657

/-! ## A175657.P17370945413141049674

`A099036(n+1)+A027934(n)`
-/

namespace A175657.P17370945413141049674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099036 (n + 1) + A027934 n

end

end A175657.P17370945413141049674

namespace A175657

/-- `A099036(n+1)+A027934(n)` -/
def P17370945413141049674.Spec : Prop :=
  ∀ n, P17370945413141049674.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17370945413141049674.correct : P17370945413141049674.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P17370945413141049674.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A027934, A027934.P16798785412658734534.a, A099036, A099036.P3170140726151309437.a]

end A175657

/-! ## A175657.P16425989023218229897

`A033484(n)+1-A001595(n)`
-/

namespace A175657.P16425989023218229897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033484 n + (1 - A001595 n)

end

end A175657.P16425989023218229897

namespace A175657

/-- `A033484(n)+1-A001595(n)` -/
def P16425989023218229897.Spec : Prop :=
  ∀ n, P16425989023218229897.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16425989023218229897.correct : P16425989023218229897.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P16425989023218229897.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A001595, A001595.P7415644279485961533.a, A033484, A033484.P10856640375789116383.a]

end A175657

/-! ## A175657.P13729976137614224934

`A033484(n)-A019274(n+1)`
-/

namespace A175657.P13729976137614224934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033484 n - A019274 (n + 1)

end

end A175657.P13729976137614224934

namespace A175657

/-- `A033484(n)-A019274(n+1)` -/
def P13729976137614224934.Spec : Prop :=
  ∀ n, P13729976137614224934.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13729976137614224934.correct : P13729976137614224934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P13729976137614224934.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A019274, A019274.P14139806031149399444.a, A033484, A033484.P10856640375789116383.a]

end A175657

/-! ## A175657.P9545408705019650329

`A007283(n)-A006355(n+2)`
-/

namespace A175657.P9545408705019650329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n - A006355 (n + 2)

end

end A175657.P9545408705019650329

namespace A175657

/-- `A007283(n)-A006355(n+2)` -/
def P9545408705019650329.Spec : Prop :=
  ∀ n, P9545408705019650329.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9545408705019650329.correct : P9545408705019650329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P9545408705019650329.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A006355, A006355.P1385237304681338080.a, A007283, A007283.P7218590649391847614.a]

end A175657

/-! ## A175657.P15920302274046304862

`A007283(n)-A118658(n+2)`
-/

namespace A175657.P15920302274046304862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n - A118658 (n + 2)

end

end A175657.P15920302274046304862

namespace A175657

/-- `A007283(n)-A118658(n+2)` -/
def P15920302274046304862.Spec : Prop :=
  ∀ n, P15920302274046304862.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15920302274046304862.correct : P15920302274046304862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P15920302274046304862.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A007283, A007283.P7218590649391847614.a, A118658, A118658.P8652943087803871292.a]

end A175657

/-! ## A175657.P18061803664914581604

`A000079(n)+2*A027934(n)`
-/

namespace A175657.P18061803664914581604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + 2 * A027934 n

end

end A175657.P18061803664914581604

namespace A175657

/-- `A000079(n)+2*A027934(n)` -/
def P18061803664914581604.Spec : Prop :=
  ∀ n, P18061803664914581604.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18061803664914581604.correct : P18061803664914581604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P18061803664914581604.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A000079, A000079.P10855139691139572931.a, A027934, A027934.P16798785412658734534.a]

end A175657

/-! ## A175657.P5994821210494842814

`A007283(n)-A163733(n+3)`
-/

namespace A175657.P5994821210494842814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n - A163733 (n + 3)

end

end A175657.P5994821210494842814

namespace A175657

/-- `A007283(n)-A163733(n+3)` -/
def P5994821210494842814.Spec : Prop :=
  ∀ n, P5994821210494842814.a n = A175657 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5994821210494842814.correct : P5994821210494842814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175657] [A175657.P5994821210494842814.a, A175657.P3585163308065695257.a] [A000045, A000045.P11838749114346432762.a, A007283, A007283.P7218590649391847614.a, A163733, A163733.P10566443872996321996.a]

end A175657

/-!
# A175658: Eight bishops and one elephant on a 3 X 3 chessboard: a(n) = 2*Pell(n+1)+2*Pell(n)-2^n, with Pell = A000129.

The programs for A175658, the canonical program `A175658.P17172643571797688786` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175658 has offset 0).

The definition of A175658 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A000129(n+1)+2*A000129(n)-2^n` (program `A175658.P17172643571797688786`, by `A175658.P17172643571797688786.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175658.P7224431917562105748

`ogf((1-3x^2)/(1-4x+3x^2+2x^3))`
-/

namespace A175658.P7224431917562105748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3] [1, -4, 3, 2] n

end

end A175658.P7224431917562105748

namespace A175658

/-- `ogf((1-3x^2)/(1-4x+3x^2+2x^3))` -/
def P7224431917562105748.Spec : Prop :=
  ∀ n, P7224431917562105748.a n = A175658 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7224431917562105748.correct : P7224431917562105748.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175658] [A175658.P7224431917562105748.a, A175658.P17172643571797688786.a] [A000129, A000129.P3563729298025900801.a]

end A175658

/-! ## A175658.P17172643571797688786

`2*A000129(n+1)+2*A000129(n)-2^n`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A175658

/-- `2*A000129(n+1)+2*A000129(n)-2^n` -/
def P17172643571797688786.Spec : Prop :=
  ∀ n, P17172643571797688786.a n = A175658 n

theorem P17172643571797688786.correct : P17172643571797688786.Spec := by
  intro n
  simp only [A175658]

end A175658

/-! ## A175658.P12772594694377596966

`4*a(n-1)-3*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=4, a(2)=10`
-/

namespace A175658.P12772594694377596966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 10] fun n a =>
  4 * a (n - 1) - 3 * a (n - 2) - 2 * a (n - 3)

end

end A175658.P12772594694377596966

namespace A175658

/-- `4*a(n-1)-3*a(n-2)-2*a(n-3)` -/
def P12772594694377596966.Spec : Prop :=
  ∀ n, P12772594694377596966.a n = A175658 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12772594694377596966.correct : P12772594694377596966.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175658] [A175658.P12772594694377596966.a, A175658.P17172643571797688786.a] [A000129, A000129.P3563729298025900801.a]

end A175658

/-! ## A175658.P4735270848188985430

`(1-sqrt(2))^(1+n)+(1+sqrt(2))^(1+n)-2^n`
-/

namespace A175658.P4735270848188985430
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (1 - Real.sqrt (2 : ℝ)) ^ (1 + n) + (1 + Real.sqrt (2 : ℝ)) ^ (1 + n) - (2 ^ n : ℝ)

end

end A175658.P4735270848188985430

namespace A175658

/-- `(1-sqrt(2))^(1+n)+(1+sqrt(2))^(1+n)-2^n` -/
def P4735270848188985430.Spec : Prop :=
  ∀ n, P4735270848188985430.a n = (A175658 n : ℝ)

end A175658

/-! ## A175658.P5304398657117662997

`∑{#}[n+1, C(n+1, #)*A077896(#)]`
-/

namespace A175658.P5304398657117662997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A077896 k

end

end A175658.P5304398657117662997

namespace A175658

/-- `∑{#}[n+1, C(n+1, #)*A077896(#)]` -/
def P5304398657117662997.Spec : Prop :=
  ∀ n, P5304398657117662997.a n = A175658 n

end A175658

/-! ## A175658.P15541285717565430887

`Δ[A156664(n)]`
-/

namespace A175658.P15541285717565430887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175658.P15541285717565430887

namespace A175658

/-- `Δ[A156664(n)]` -/
def P15541285717565430887.Spec : Prop :=
  ∀ n, P15541285717565430887.a n = A175658 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15541285717565430887.correct : P15541285717565430887.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175658] [A175658.P15541285717565430887.f1, A175658.P15541285717565430887.a, A175658.P17172643571797688786.a] [A000129, A000129.P3563729298025900801.a, A156664, A156664.P8435972975703296166.a]

end A175658

/-! ## A175658.P14725950036149476658

`Δ[A052542(n+1)-2^n]`
-/

namespace A175658.P14725950036149476658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 (n + 1) - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175658.P14725950036149476658

namespace A175658

/-- `Δ[A052542(n+1)-2^n]` -/
def P14725950036149476658.Spec : Prop :=
  ∀ n, P14725950036149476658.a n = A175658 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14725950036149476658.correct : P14725950036149476658.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175658] [A175658.P14725950036149476658.f1, A175658.P14725950036149476658.a, A175658.P17172643571797688786.a] [A000129, A000129.P3563729298025900801.a, A052542, A052542.P15719751164566101536.a]

end A175658

/-! ## A175658.P15865988864791719454

`Δ[A133654(n+1)-2^n]`
-/

namespace A175658.P15865988864791719454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133654 (n + 1) - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175658.P15865988864791719454

namespace A175658

/-- `Δ[A133654(n+1)-2^n]` -/
def P15865988864791719454.Spec : Prop :=
  ∀ n, P15865988864791719454.a n = A175658 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15865988864791719454.correct : P15865988864791719454.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175658] [A175658.P15865988864791719454.f1, A175658.P15865988864791719454.a, A175658.P17172643571797688786.a] [A000129, A000129.P3563729298025900801.a, A133654, A133654.P8228889830282211406.a]

end A175658

/-! ## A175658.P17094481388040144854

`Δ[∑[2*A001333(n)]-2^n]`
-/

namespace A175658.P17094481388040144854
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001333 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175658.P17094481388040144854

namespace A175658

/-- `Δ[∑[2*A001333(n)]-2^n]` -/
def P17094481388040144854.Spec : Prop :=
  ∀ n, P17094481388040144854.a n = A175658 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17094481388040144854.correct : P17094481388040144854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175658] [A175658.P17094481388040144854.f2, A175658.P17094481388040144854.f1, A175658.P17094481388040144854.a, A175658.P17172643571797688786.a] [A000129, A000129.P3563729298025900801.a, A001333, A001333.P7655660048620087713.a]

end A175658

/-! ## A175658.P17528635774948988234

`Δ[2*A000129(n+1)-2^n]`
-/

namespace A175658.P17528635774948988234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000129 (n + 1) - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175658.P17528635774948988234

namespace A175658

/-- `Δ[2*A000129(n+1)-2^n]` -/
def P17528635774948988234.Spec : Prop :=
  ∀ n, P17528635774948988234.a n = A175658 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17528635774948988234.correct : P17528635774948988234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175658] [A175658.P17528635774948988234.f1, A175658.P17528635774948988234.a, A175658.P17172643571797688786.a] [A000129, A000129.P3563729298025900801.a]

end A175658

/-! ## A175658.P1716388563142189056

`Δ[A163271(n+2)-A000079(n)]`
-/

namespace A175658.P1716388563142189056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163271 (n + 2) - A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175658.P1716388563142189056

namespace A175658

/-- `Δ[A163271(n+2)-A000079(n)]` -/
def P1716388563142189056.Spec : Prop :=
  ∀ n, P1716388563142189056.a n = A175658 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1716388563142189056.correct : P1716388563142189056.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175658] [A175658.P1716388563142189056.f1, A175658.P1716388563142189056.a, A175658.P17172643571797688786.a] [A000079, A000079.P10855139691139572931.a, A000129, A000129.P3563729298025900801.a, A163271, A163271.P2867311970684229473.a]

end A175658

/-! ## A175658.P14960274306733448980

`Δ[Δ[2*A024537(n)-A000079(n)]]`
-/

namespace A175658.P14960274306733448980
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A024537 n - A000079 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175658.P14960274306733448980

namespace A175658

/-- `Δ[Δ[2*A024537(n)-A000079(n)]]` -/
def P14960274306733448980.Spec : Prop :=
  ∀ n, P14960274306733448980.a n = A175658 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14960274306733448980.correct : P14960274306733448980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175658] [A175658.P14960274306733448980.f2, A175658.P14960274306733448980.f1, A175658.P14960274306733448980.a, A175658.P17172643571797688786.a] [A000079, A000079.P10855139691139572931.a, A000129, A000129.P3563729298025900801.a, A024537, A024537.P13996438915032775300.a]

end A175658

/-! ## A175658.P17464007690137077661

`Δ[Δ[A001333(n+1)-A011782(n+1)]]`
-/

namespace A175658.P17464007690137077661
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 1) - A011782 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175658.P17464007690137077661

namespace A175658

/-- `Δ[Δ[A001333(n+1)-A011782(n+1)]]` -/
def P17464007690137077661.Spec : Prop :=
  ∀ n, P17464007690137077661.a n = A175658 n

end A175658

/-! ## A175658.P1865632340047281775

`Δ[Δ[A001333(n+1)-A016116(2*n)]]`
-/

namespace A175658.P1865632340047281775
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 1) - A016116 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175658.P1865632340047281775

namespace A175658

/-- `Δ[Δ[A001333(n+1)-A016116(2*n)]]` -/
def P1865632340047281775.Spec : Prop :=
  ∀ n, P1865632340047281775.a n = A175658 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P1865632340047281775.correct : P1865632340047281775.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A175658] [A175658.P1865632340047281775.f2, A175658.P1865632340047281775.f1, A175658.P1865632340047281775.a, A175658.P17172643571797688786.a] [A000129, A000129.P3563729298025900801.a, A001333, A001333.P7655660048620087713.a, A016116, A016116.P661627231399665482.a]

end A175658

/-!
# A175659: Eight bishops and one elephant on a 3 X 3 chessboard: a(n)= (3^(n+1)-Jacobsthal(n+1))-(3^n-Jacobsthal(n)), with Jacobsthal=A001045.

The programs for A175659, the canonical program `A175659.P8721435184498672637` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175659 has offset 0).

The definition of A175659 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175659.P11165641843959035634

`ogf((1+2x-7x^2)/(1-4x+x^2+6x^3))`
-/

namespace A175659.P11165641843959035634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -7] [1, -4, 1, 6] n

end

end A175659.P11165641843959035634

namespace A175659

/-- `ogf((1+2x-7x^2)/(1-4x+x^2+6x^3))` -/
def P11165641843959035634.Spec : Prop :=
  ∀ n, P11165641843959035634.a n = A175659 n

/-- Found by the tactic `generating_function`. -/
theorem P11165641843959035634.correct : P11165641843959035634.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A175659, Nat.add_sub_cancel, A175659.P11165641843959035634.a, A175659.P8721435184498672637.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A175659

/-! ## A175659.P8721435184498672637

`4*a(n-1)-a(n-2)-6*a(n-3)` with `a(0)=1, a(1)=6, a(2)=16`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175659

/-- `4*a(n-1)-a(n-2)-6*a(n-3)` -/
def P8721435184498672637.Spec : Prop :=
  ∀ n, P8721435184498672637.a n = A175659 n

theorem P8721435184498672637.correct : P8721435184498672637.Spec := by
  intro n
  simp only [A175659]

end A175659

/-! ## A175659.P14968453427727700741

`Δ[3^n-round(2^n/3)]`
-/

namespace A175659.P14968453427727700741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - SequenceMachineLib.roundAway ((2 ^ n : ℚ) / 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175659.P14968453427727700741

namespace A175659

/-- `Δ[3^n-round(2^n/3)]` -/
def P14968453427727700741.Spec : Prop :=
  ∀ n, P14968453427727700741.a n = A175659 n

end A175659

/-! ## A175659.P18273330544584498428

`Δ[3^n]-A078008(n)`
-/

namespace A175659.P18273330544584498428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A078008 n

end

end A175659.P18273330544584498428

namespace A175659

/-- `Δ[3^n]-A078008(n)` -/
def P18273330544584498428.Spec : Prop :=
  ∀ n, P18273330544584498428.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18273330544584498428.correct : P18273330544584498428.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P18273330544584498428.f1, A175659.P18273330544584498428.a, A175659.P8721435184498672637.a] [A078008, A078008.P1209086084566211837.a]

end A175659

/-! ## A175659.P1979204556482707944

`A291012(n)-a(n-1)` with `a(0)=1`
-/

namespace A175659.P1979204556482707944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A291012 n - a (n - 1)

end

end A175659.P1979204556482707944

namespace A175659

/-- `A291012(n)-a(n-1)` -/
def P1979204556482707944.Spec : Prop :=
  ∀ n, P1979204556482707944.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1979204556482707944.correct : P1979204556482707944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P1979204556482707944.a, A175659.P8721435184498672637.a] [A291012, A291012.P14983984473265972182.a]

end A175659

/-! ## A175659.P3703625742032005585

`Δ[3^n]-Δ[A001045(n)]`
-/

namespace A175659.P3703625742032005585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (f2 (n + 1) - f2 n)

end

end A175659.P3703625742032005585

namespace A175659

/-- `Δ[3^n]-Δ[A001045(n)]` -/
def P3703625742032005585.Spec : Prop :=
  ∀ n, P3703625742032005585.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3703625742032005585.correct : P3703625742032005585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P3703625742032005585.f1, A175659.P3703625742032005585.f2, A175659.P3703625742032005585.a, A175659.P8721435184498672637.a] [A001045, A001045.P7867134490160464591.a]

end A175659

/-! ## A175659.P985234389043234051

`Δ[3^n]-Δ[A128209(n)]`
-/

namespace A175659.P985234389043234051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128209 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (f2 (n + 1) - f2 n)

end

end A175659.P985234389043234051

namespace A175659

/-- `Δ[3^n]-Δ[A128209(n)]` -/
def P985234389043234051.Spec : Prop :=
  ∀ n, P985234389043234051.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P985234389043234051.correct : P985234389043234051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P985234389043234051.f1, A175659.P985234389043234051.f2, A175659.P985234389043234051.a, A175659.P8721435184498672637.a] [A128209, A128209.P17254602738778112197.a]

end A175659

/-! ## A175659.P12731156525772919653

`Δ[3^n]-Δ[A153643(n)]`
-/

namespace A175659.P12731156525772919653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153643 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (f2 (n + 1) - f2 n)

end

end A175659.P12731156525772919653

namespace A175659

/-- `Δ[3^n]-Δ[A153643(n)]` -/
def P12731156525772919653.Spec : Prop :=
  ∀ n, P12731156525772919653.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12731156525772919653.correct : P12731156525772919653.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P12731156525772919653.f1, A175659.P12731156525772919653.f2, A175659.P12731156525772919653.a, A175659.P8721435184498672637.a] [A153643, A153643.P14203287351863856257.a]

end A175659

/-! ## A175659.P15289000111662617248

`Δ[3^n]-abs(2-A084247(n))`
-/

namespace A175659.P15289000111662617248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - |2 - A084247 n|

end

end A175659.P15289000111662617248

namespace A175659

/-- `Δ[3^n]-abs(2-A084247(n))` -/
def P15289000111662617248.Spec : Prop :=
  ∀ n, P15289000111662617248.a n = A175659 n

end A175659

/-! ## A175659.P11046728388942813515

`∑{#}[n+1, C(n+1, #)*A279030(#)]`
-/

namespace A175659.P11046728388942813515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A279030 k

end

end A175659.P11046728388942813515

namespace A175659

/-- `∑{#}[n+1, C(n+1, #)*A279030(#)]` -/
def P11046728388942813515.Spec : Prop :=
  ∀ n, P11046728388942813515.a n = A175659 n

end A175659

/-! ## A175659.P15417000191044691214

`A027649(n)+A014113(n)`
-/

namespace A175659.P15417000191044691214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027649 n + A014113 n

end

end A175659.P15417000191044691214

namespace A175659

/-- `A027649(n)+A014113(n)` -/
def P15417000191044691214.Spec : Prop :=
  ∀ n, P15417000191044691214.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15417000191044691214.correct : P15417000191044691214.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P15417000191044691214.a, A175659.P8721435184498672637.a] [A014113, A014113.P15218329138423502317.a, A027649, A027649.P2434933350896167885.a]

end A175659

/-! ## A175659.P3514000405510126890

`A083943(n)+A048473(n)`
-/

namespace A175659.P3514000405510126890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083943 n + A048473 n

end

end A175659.P3514000405510126890

namespace A175659

/-- `A083943(n)+A048473(n)` -/
def P3514000405510126890.Spec : Prop :=
  ∀ n, P3514000405510126890.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3514000405510126890.correct : P3514000405510126890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P3514000405510126890.a, A175659.P8721435184498672637.a] [A048473, A048473.P18137977496735268190.a, A083943, A083943.P8663718937523010052.a]

end A175659

/-! ## A175659.P15256315941369040860

`A105723(n)+A093833(n)`
-/

namespace A175659.P15256315941369040860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105723 n + A093833 n

end

end A175659.P15256315941369040860

namespace A175659

/-- `A105723(n)+A093833(n)` -/
def P15256315941369040860.Spec : Prop :=
  ∀ n, P15256315941369040860.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15256315941369040860.correct : P15256315941369040860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P15256315941369040860.a, A175659.P8721435184498672637.a] [A093833, A093833.P10897547034452739328.a, A105723, A105723.P18140863241470504792.a]

end A175659

/-! ## A175659.P7030124292479690769

`A081632(n)-A001045(n)`
-/

namespace A175659.P7030124292479690769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081632 n - A001045 n

end

end A175659.P7030124292479690769

namespace A175659

/-- `A081632(n)-A001045(n)` -/
def P7030124292479690769.Spec : Prop :=
  ∀ n, P7030124292479690769.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7030124292479690769.correct : P7030124292479690769.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P7030124292479690769.a, A175659.P8721435184498672637.a] [A001045, A001045.P7867134490160464591.a, A081632, A081632.P10890117824861279305.a]

end A175659

/-! ## A175659.P2167595380568044750

`A100774(n)-A153772(n)`
-/

namespace A175659.P2167595380568044750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100774 n - A153772 n

end

end A175659.P2167595380568044750

namespace A175659

/-- `A100774(n)-A153772(n)` -/
def P2167595380568044750.Spec : Prop :=
  ∀ n, P2167595380568044750.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2167595380568044750.correct : P2167595380568044750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P2167595380568044750.a, A175659.P8721435184498672637.a] [A100774, A100774.P2437826719099000407.a, A153772, A153772.P16564766298699754137.a]

end A175659

/-! ## A175659.P8934595607000065497

`A014113(n)+∑[A053581(n)]`
-/

namespace A175659.P8934595607000065497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014113 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175659.P8934595607000065497

namespace A175659

/-- `A014113(n)+∑[A053581(n)]` -/
def P8934595607000065497.Spec : Prop :=
  ∀ n, P8934595607000065497.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8934595607000065497.correct : P8934595607000065497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P8934595607000065497.f1, A175659.P8934595607000065497.a, A175659.P8721435184498672637.a] [A014113, A014113.P15218329138423502317.a, A053581, A053581.P10137873116503943167.a]

end A175659

/-! ## A175659.P17098641871609937566

`Δ[A052929(n)]-A001045(n)`
-/

namespace A175659.P17098641871609937566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052929 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A001045 n

end

end A175659.P17098641871609937566

namespace A175659

/-- `Δ[A052929(n)]-A001045(n)` -/
def P17098641871609937566.Spec : Prop :=
  ∀ n, P17098641871609937566.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17098641871609937566.correct : P17098641871609937566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P17098641871609937566.f1, A175659.P17098641871609937566.a, A175659.P8721435184498672637.a] [A001045, A001045.P7867134490160464591.a, A052929, A052929.P17328362810636214537.a]

end A175659

/-! ## A175659.P18226989697452298917

`A081632(n)-Δ[A005578(n)]`
-/

namespace A175659.P18226989697452298917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081632 n - (f1 (n + 1) - f1 n)

end

end A175659.P18226989697452298917

namespace A175659

/-- `A081632(n)-Δ[A005578(n)]` -/
def P18226989697452298917.Spec : Prop :=
  ∀ n, P18226989697452298917.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18226989697452298917.correct : P18226989697452298917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P18226989697452298917.f1, A175659.P18226989697452298917.a, A175659.P8721435184498672637.a] [A005578, A005578.P2291364383458398663.a, A081632, A081632.P10890117824861279305.a]

end A175659

/-! ## A175659.P1044237031907580443

`A093833(n+1)-A093833(n)`
-/

namespace A175659.P1044237031907580443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093833 (n + 1) - A093833 n

end

end A175659.P1044237031907580443

namespace A175659

/-- `A093833(n+1)-A093833(n)` -/
def P1044237031907580443.Spec : Prop :=
  ∀ n, P1044237031907580443.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1044237031907580443.correct : P1044237031907580443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P1044237031907580443.a, A175659.P8721435184498672637.a] [A093833, A093833.P10897547034452739328.a]

end A175659

/-! ## A175659.P5096817925568866324

`A008776(n)+A001045(n)-A001045(n+1)`
-/

namespace A175659.P5096817925568866324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008776 n + A001045 n - A001045 (n + 1)

end

end A175659.P5096817925568866324

namespace A175659

/-- `A008776(n)+A001045(n)-A001045(n+1)` -/
def P5096817925568866324.Spec : Prop :=
  ∀ n, P5096817925568866324.a n = A175659 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5096817925568866324.correct : P5096817925568866324.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175659] [A175659.P5096817925568866324.a, A175659.P8721435184498672637.a] [A001045, A001045.P7867134490160464591.a, A008776, A008776.P11088121667404015999.a]

end A175659

/-!
# A175660: Eight bishops and one elephant on a 3 X 3 chessboard. a(n) = 2^(n+2) - 3*F(n+2).

The programs for A175660, the canonical program `A175660.P12416501163198751155` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175660 has offset 0).

The definition of A175660 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n+2)-3*A000045(n+2)` (program `A175660.P12416501163198751155`, by `A175660.P12416501163198751155.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175660.P2442928871047768337

`ogf((1-x+2x^2)/(1-3x+x^2+2x^3))`
-/

namespace A175660.P2442928871047768337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 2] [1, -3, 1, 2] n

end

end A175660.P2442928871047768337

namespace A175660

/-- `ogf((1-x+2x^2)/(1-3x+x^2+2x^3))` -/
def P2442928871047768337.Spec : Prop :=
  ∀ n, P2442928871047768337.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2442928871047768337.correct : P2442928871047768337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P2442928871047768337.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a]

end A175660

/-! ## A175660.P12416501163198751155

`2^(n+2)-3*A000045(n+2)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A175660

/-- `2^(n+2)-3*A000045(n+2)` -/
def P12416501163198751155.Spec : Prop :=
  ∀ n, P12416501163198751155.a n = A175660 n

theorem P12416501163198751155.correct : P12416501163198751155.Spec := by
  intro n
  simp only [A175660]

end A175660

/-! ## A175660.P13807091793288846827

`3*a(n-1)-a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=7`
-/

namespace A175660.P13807091793288846827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 7] fun n a =>
  3 * a (n - 1) - a (n - 2) - 2 * a (n - 3)

end

end A175660.P13807091793288846827

namespace A175660

/-- `3*a(n-1)-a(n-2)-2*a(n-3)` -/
def P13807091793288846827.Spec : Prop :=
  ∀ n, P13807091793288846827.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13807091793288846827.correct : P13807091793288846827.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P13807091793288846827.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a]

end A175660

/-! ## A175660.P3857546755727636804

`2^n+a(n-1)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A175660.P3857546755727636804
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 ^ n + (a (n - 1) + a (n - 2))

end

end A175660.P3857546755727636804

namespace A175660

/-- `2^n+a(n-1)+a(n-2)` -/
def P3857546755727636804.Spec : Prop :=
  ∀ n, (P3857546755727636804.a n : ℤ) = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3857546755727636804.correct : P3857546755727636804.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P3857546755727636804.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a]

end A175660

/-! ## A175660.P7191297835076736393

`2^(n+2)-A022086(n+2)`
-/

namespace A175660.P7191297835076736393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) - A022086 (n + 2)

end

end A175660.P7191297835076736393

namespace A175660

/-- `2^(n+2)-A022086(n+2)` -/
def P7191297835076736393.Spec : Prop :=
  ∀ n, P7191297835076736393.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7191297835076736393.correct : P7191297835076736393.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P7191297835076736393.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A175660

/-! ## A175660.P3090577601950943582

`2^(n+2)-A097135(n+2)`
-/

namespace A175660.P3090577601950943582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) - A097135 (n + 2)

end

end A175660.P3090577601950943582

namespace A175660

/-- `2^(n+2)-A097135(n+2)` -/
def P3090577601950943582.Spec : Prop :=
  ∀ n, P3090577601950943582.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3090577601950943582.correct : P3090577601950943582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P3090577601950943582.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A097135, A097135.P5878186799918296249.a]

end A175660

/-! ## A175660.P10383339791597614873

`A175661(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A175660.P10383339791597614873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A175661 (n - 1) + a (n - 1)

end

end A175660.P10383339791597614873

namespace A175660

/-- `A175661(n-1)+a(n-1)` -/
def P10383339791597614873.Spec : Prop :=
  ∀ n, P10383339791597614873.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10383339791597614873.correct : P10383339791597614873.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P10383339791597614873.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A175661, A175661.P8072801347838773586.a]

end A175660

/-! ## A175660.P206217118618344067

`A048492(n)-A192968(n)`
-/

namespace A175660.P206217118618344067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048492 n - A192968 n

end

end A175660.P206217118618344067

namespace A175660

/-- `A048492(n)-A192968(n)` -/
def P206217118618344067.Spec : Prop :=
  ∀ n, P206217118618344067.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P206217118618344067.correct : P206217118618344067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P206217118618344067.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A048492, A048492.P6116617801645238228.a, A192968, A192968.P10843956129552738578.a]

end A175660

/-! ## A175660.P15734630288489202492

`A104004(n)-A227200(n)`
-/

namespace A175660.P15734630288489202492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104004 n - A227200 n

end

end A175660.P15734630288489202492

namespace A175660

/-- `A104004(n)-A227200(n)` -/
def P15734630288489202492.Spec : Prop :=
  ∀ n, P15734630288489202492.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15734630288489202492.correct : P15734630288489202492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P15734630288489202492.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A104004, A104004.P7340394545924989123.a, A227200, A227200.P9264526407839763535.a, A000032, A000032.P8352177345629330861.a]

end A175660

/-! ## A175660.P11037707627045229214

`record[A000079(n)-A022086(n)]`
-/

namespace A175660.P11037707627045229214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - A022086 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175660.P11037707627045229214

namespace A175660

/-- `record[A000079(n)-A022086(n)]` -/
def P11037707627045229214.Spec : Prop :=
  ∀ n, P11037707627045229214.a n = A175660 n

end A175660

/-! ## A175660.P14519698791260101196

`record[A000051(n)-A187893(n)]`
-/

namespace A175660.P14519698791260101196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - A187893 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175660.P14519698791260101196

namespace A175660

/-- `record[A000051(n)-A187893(n)]` -/
def P14519698791260101196.Spec : Prop :=
  ∀ n, P14519698791260101196.a n = A175660 n

end A175660

/-! ## A175660.P12065220043059508615

`A074878(n+1)+A008466(n)`
-/

namespace A175660.P12065220043059508615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074878 (n + 1) + A008466 n

end

end A175660.P12065220043059508615

namespace A175660

/-- `A074878(n+1)+A008466(n)` -/
def P12065220043059508615.Spec : Prop :=
  ∀ n, P12065220043059508615.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12065220043059508615.correct : P12065220043059508615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P12065220043059508615.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A008466, A008466.P13225017953189168160.a, A074878, A074878.P3728918960059039724.a]

end A175660

/-! ## A175660.P12436680309393938623

`A232580(n+2)+A001595(n)`
-/

namespace A175660.P12436680309393938623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232580 (n + 2) + A001595 n

end

end A175660.P12436680309393938623

namespace A175660

/-- `A232580(n+2)+A001595(n)` -/
def P12436680309393938623.Spec : Prop :=
  ∀ n, P12436680309393938623.a n = A175660 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12436680309393938623.correct : P12436680309393938623.Spec := by
  sequence_tactic Tactics.window7_closers_references [A175660] [A175660.P12436680309393938623.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A001595, A001595.P7415644279485961533.a, A232580, A232580.P9618455496264222135.a]

end A175660

/-! ## A175660.P14834554089999503451

`A008466(n+2)-A000045(n)`
-/

namespace A175660.P14834554089999503451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008466 (n + 2) - A000045 n

end

end A175660.P14834554089999503451

namespace A175660

/-- `A008466(n+2)-A000045(n)` -/
def P14834554089999503451.Spec : Prop :=
  ∀ n, P14834554089999503451.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14834554089999503451.correct : P14834554089999503451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P14834554089999503451.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A008466, A008466.P13225017953189168160.a]

end A175660

/-! ## A175660.P6566840656921839357

`A389886(n+3)+A099036(n)`
-/

namespace A175660.P6566840656921839357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389886 (n + 3) + A099036 n

end

end A175660.P6566840656921839357

namespace A175660

/-- `A389886(n+3)+A099036(n)` -/
def P6566840656921839357.Spec : Prop :=
  ∀ n, P6566840656921839357.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6566840656921839357.correct : P6566840656921839357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P6566840656921839357.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A099036, A099036.P3170140726151309437.a, A389886, A389886.P15009672084438795900.a]

end A175660

/-! ## A175660.P12554197261904044992

`A167821(n+1)+A027934(n+1)`
-/

namespace A175660.P12554197261904044992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167821 (n + 1) + A027934 (n + 1)

end

end A175660.P12554197261904044992

namespace A175660

/-- `A167821(n+1)+A027934(n+1)` -/
def P12554197261904044992.Spec : Prop :=
  ∀ n, P12554197261904044992.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12554197261904044992.correct : P12554197261904044992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P12554197261904044992.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A027934, A027934.P16798785412658734534.a, A167821, A167821.P7964156617973824438.a, A008466, A008466.P13225017953189168160.a]

end A175660

/-! ## A175660.P17439666697542999797

`A027934(n+2)-A000032(n+1)`
-/

namespace A175660.P17439666697542999797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027934 (n + 2) - A000032 (n + 1)

end

end A175660.P17439666697542999797

namespace A175660

/-- `A027934(n+2)-A000032(n+1)` -/
def P17439666697542999797.Spec : Prop :=
  ∀ n, P17439666697542999797.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17439666697542999797.correct : P17439666697542999797.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P17439666697542999797.a, A175660.P12416501163198751155.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A027934, A027934.P16798785412658734534.a]

end A175660

/-! ## A175660.P8013733091687463582

`A000045(n+1)-A227200(n+2)`
-/

namespace A175660.P8013733091687463582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) - A227200 (n + 2)

end

end A175660.P8013733091687463582

namespace A175660

/-- `A000045(n+1)-A227200(n+2)` -/
def P8013733091687463582.Spec : Prop :=
  ∀ n, P8013733091687463582.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8013733091687463582.correct : P8013733091687463582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P8013733091687463582.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A227200, A227200.P9264526407839763535.a, A000032, A000032.P8352177345629330861.a]

end A175660

/-! ## A175660.P7764755830521786315

`A027934(n+1)+2*A008466(n)`
-/

namespace A175660.P7764755830521786315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027934 (n + 1) + 2 * A008466 n

end

end A175660.P7764755830521786315

namespace A175660

/-- `A027934(n+1)+2*A008466(n)` -/
def P7764755830521786315.Spec : Prop :=
  ∀ n, P7764755830521786315.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7764755830521786315.correct : P7764755830521786315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P7764755830521786315.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A008466, A008466.P13225017953189168160.a, A027934, A027934.P16798785412658734534.a]

end A175660

/-! ## A175660.P16691875018193408707

`A000051(n+2)-A187893(n+2)`
-/

namespace A175660.P16691875018193408707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (n + 2) - A187893 (n + 2)

end

end A175660.P16691875018193408707

namespace A175660

/-- `A000051(n+2)-A187893(n+2)` -/
def P16691875018193408707.Spec : Prop :=
  ∀ n, P16691875018193408707.a n = A175660 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16691875018193408707.correct : P16691875018193408707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175660] [A175660.P16691875018193408707.a, A175660.P12416501163198751155.a] [A000045, A000045.P11838749114346432762.a, A000051, A000051.P14067217022188782580.a, A187893, A187893.P11336405958645449488.a]

end A175660

/-!
# A175661: Eight bishops and one elephant on a 3 X 3 chessboard: a(n) = 2^(n+2)-3*F(n+1), with F(n) = A000045(n).

The programs for A175661, the canonical program `A175661.P8072801347838773586` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175661 has offset 0).

The definition of A175661 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n+2)-3*A000045(n+1)` (program `A175661.P8072801347838773586`, by `A175661.P8072801347838773586.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175661.P286282424808703575

`ogf((1+2x-4x^2)/(1-3x+x^2+2x^3))`
-/

namespace A175661.P286282424808703575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -4] [1, -3, 1, 2] n

end

end A175661.P286282424808703575

namespace A175661

/-- `ogf((1+2x-4x^2)/(1-3x+x^2+2x^3))` -/
def P286282424808703575.Spec : Prop :=
  ∀ n, P286282424808703575.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P286282424808703575.correct : P286282424808703575.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P286282424808703575.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a]

end A175661

/-! ## A175661.P8072801347838773586

`2^(n+2)-3*A000045(n+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A175661

/-- `2^(n+2)-3*A000045(n+1)` -/
def P8072801347838773586.Spec : Prop :=
  ∀ n, P8072801347838773586.a n = A175661 n

theorem P8072801347838773586.correct : P8072801347838773586.Spec := by
  intro n
  simp only [A175661]

end A175661

/-! ## A175661.P4759741790068237637

`3*a(n-1)-a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=5, a(2)=10`
-/

namespace A175661.P4759741790068237637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 10] fun n a =>
  3 * a (n - 1) - a (n - 2) - 2 * a (n - 3)

end

end A175661.P4759741790068237637

namespace A175661

/-- `3*a(n-1)-a(n-2)-2*a(n-3)` -/
def P4759741790068237637.Spec : Prop :=
  ∀ n, P4759741790068237637.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4759741790068237637.correct : P4759741790068237637.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P4759741790068237637.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a]

end A175661

/-! ## A175661.P3973986901271200969

`2^n+a(n-1)+a(n-2)` with `a(0)=1, a(1)=5`
-/

namespace A175661.P3973986901271200969
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 ^ n + (a (n - 1) + a (n - 2))

end

end A175661.P3973986901271200969

namespace A175661

/-- `2^n+a(n-1)+a(n-2)` -/
def P3973986901271200969.Spec : Prop :=
  ∀ n, (P3973986901271200969.a n : ℤ) = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3973986901271200969.correct : P3973986901271200969.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P3973986901271200969.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a]

end A175661

/-! ## A175661.P631570143311239465

`2^(n+2)-A022086(n+1)`
-/

namespace A175661.P631570143311239465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) - A022086 (n + 1)

end

end A175661.P631570143311239465

namespace A175661

/-- `2^(n+2)-A022086(n+1)` -/
def P631570143311239465.Spec : Prop :=
  ∀ n, P631570143311239465.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P631570143311239465.correct : P631570143311239465.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P631570143311239465.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a, A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A175661

/-! ## A175661.P15327811021749717705

`2^(n+2)-A097135(n+1)`
-/

namespace A175661.P15327811021749717705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) - A097135 (n + 1)

end

end A175661.P15327811021749717705

namespace A175661

/-- `2^(n+2)-A097135(n+1)` -/
def P15327811021749717705.Spec : Prop :=
  ∀ n, P15327811021749717705.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15327811021749717705.correct : P15327811021749717705.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P15327811021749717705.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a, A097135, A097135.P5878186799918296249.a]

end A175661

/-! ## A175661.P14486517792960313587

`A027973(n)+A000045(n)`
-/

namespace A175661.P14486517792960313587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027973 n + A000045 n

end

end A175661.P14486517792960313587

namespace A175661

/-- `A027973(n)+A000045(n)` -/
def P14486517792960313587.Spec : Prop :=
  ∀ n, P14486517792960313587.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14486517792960313587.correct : P14486517792960313587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P14486517792960313587.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a, A027973, A027973.P9190684312944023140.a, A000032, A000032.P8352177345629330861.a]

end A175661

/-! ## A175661.P10327477200259982043

`A175657(n)+A027934(n)`
-/

namespace A175661.P10327477200259982043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175657 n + A027934 n

end

end A175661.P10327477200259982043

namespace A175661

/-- `A175657(n)+A027934(n)` -/
def P10327477200259982043.Spec : Prop :=
  ∀ n, P10327477200259982043.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10327477200259982043.correct : P10327477200259982043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P10327477200259982043.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a, A027934, A027934.P16798785412658734534.a, A175657, A175657.P3585163308065695257.a]

end A175661

/-! ## A175661.P10930161369032290151

`A107659(n)-A295735(n)`
-/

namespace A175661.P10930161369032290151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107659 n - A295735 n

end

end A175661.P10930161369032290151

namespace A175661

/-- `A107659(n)-A295735(n)` -/
def P10930161369032290151.Spec : Prop :=
  ∀ n, P10930161369032290151.a n = A175661 n

end A175661

/-! ## A175661.P17690400036520058863

`A250554(n+1)-A131326(n)`
-/

namespace A175661.P17690400036520058863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250554 (n + 1) - A131326 n

end

end A175661.P17690400036520058863

namespace A175661

/-- `A250554(n+1)-A131326(n)` -/
def P17690400036520058863.Spec : Prop :=
  ∀ n, P17690400036520058863.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17690400036520058863.correct : P17690400036520058863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P17690400036520058863.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a, A131326, A131326.P16360698779778793450.a, A250554, A250554.P11660294058464506872.f1, A250554.P11660294058464506872.a]

end A175661

/-! ## A175661.P5560901356928446249

`A099036(n+2)-A000032(n)`
-/

namespace A175661.P5560901356928446249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099036 (n + 2) - A000032 n

end

end A175661.P5560901356928446249

namespace A175661

/-- `A099036(n+2)-A000032(n)` -/
def P5560901356928446249.Spec : Prop :=
  ∀ n, P5560901356928446249.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5560901356928446249.correct : P5560901356928446249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P5560901356928446249.a, A175661.P8072801347838773586.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A099036, A099036.P3170140726151309437.a]

end A175661

/-! ## A175661.P1161817667231345201

`A000285(n)-A227200(n+2)`
-/

namespace A175661.P1161817667231345201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n - A227200 (n + 2)

end

end A175661.P1161817667231345201

namespace A175661

/-- `A000285(n)-A227200(n+2)` -/
def P1161817667231345201.Spec : Prop :=
  ∀ n, P1161817667231345201.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1161817667231345201.correct : P1161817667231345201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P1161817667231345201.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a, A000285, A000285.P4375140302630972773.a, A227200, A227200.P9264526407839763535.a, A000032, A000032.P8352177345629330861.a]

end A175661

/-! ## A175661.P3484004570960986441

`A027934(n+2)-A212804(n)`
-/

namespace A175661.P3484004570960986441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027934 (n + 2) - A212804 n

end

end A175661.P3484004570960986441

namespace A175661

/-- `A027934(n+2)-A212804(n)` -/
def P3484004570960986441.Spec : Prop :=
  ∀ n, P3484004570960986441.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3484004570960986441.correct : P3484004570960986441.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P3484004570960986441.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a, A027934, A027934.P16798785412658734534.a, A212804, A212804.P11720252403142705008.a]

end A175661

/-! ## A175661.P14712761569616889147

`A228038(n+2)-A111314(n)`
-/

namespace A175661.P14712761569616889147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228038 (n + 2) - A111314 n

end

end A175661.P14712761569616889147

namespace A175661

/-- `A228038(n+2)-A111314(n)` -/
def P14712761569616889147.Spec : Prop :=
  ∀ n, P14712761569616889147.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14712761569616889147.correct : P14712761569616889147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P14712761569616889147.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a, A111314, A111314.P12517068158908780936.a, A228038, A228038.P7226811291591007691.a]

end A175661

/-! ## A175661.P388207689607609726

`A008466(n+2)+A006355(n+1)`
-/

namespace A175661.P388207689607609726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008466 (n + 2) + A006355 (n + 1)

end

end A175661.P388207689607609726

namespace A175661

/-- `A008466(n+2)+A006355(n+1)` -/
def P388207689607609726.Spec : Prop :=
  ∀ n, P388207689607609726.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P388207689607609726.correct : P388207689607609726.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P388207689607609726.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a, A006355, A006355.P1385237304681338080.a, A008466, A008466.P13225017953189168160.a]

end A175661

/-! ## A175661.P16122860398380389397

`A167821(n+2)+A000032(n+1)`
-/

namespace A175661.P16122860398380389397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167821 (n + 2) + A000032 (n + 1)

end

end A175661.P16122860398380389397

namespace A175661

/-- `A167821(n+2)+A000032(n+1)` -/
def P16122860398380389397.Spec : Prop :=
  ∀ n, P16122860398380389397.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16122860398380389397.correct : P16122860398380389397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P16122860398380389397.a, A175661.P8072801347838773586.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A167821, A167821.P7964156617973824438.a, A008466, A008466.P13225017953189168160.a]

end A175661

/-! ## A175661.P12967749880729465403

`A000051(n+2)-A187893(n+1)`
-/

namespace A175661.P12967749880729465403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (n + 2) - A187893 (n + 1)

end

end A175661.P12967749880729465403

namespace A175661

/-- `A000051(n+2)-A187893(n+1)` -/
def P12967749880729465403.Spec : Prop :=
  ∀ n, P12967749880729465403.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12967749880729465403.correct : P12967749880729465403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P12967749880729465403.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a, A000051, A000051.P14067217022188782580.a, A187893, A187893.P11336405958645449488.a]

end A175661

/-! ## A175661.P14678527126730865825

`A099036(n+1)+2*A027934(n)`
-/

namespace A175661.P14678527126730865825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099036 (n + 1) + 2 * A027934 n

end

end A175661.P14678527126730865825

namespace A175661

/-- `A099036(n+1)+2*A027934(n)` -/
def P14678527126730865825.Spec : Prop :=
  ∀ n, P14678527126730865825.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14678527126730865825.correct : P14678527126730865825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P14678527126730865825.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a, A027934, A027934.P16798785412658734534.a, A099036, A099036.P3170140726151309437.a]

end A175661

/-! ## A175661.P3111410063550166906

`A027383(2*n+1)-A111314(n)`
-/

namespace A175661.P3111410063550166906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 (2 * n + 1) - A111314 n

end

end A175661.P3111410063550166906

namespace A175661

/-- `A027383(2*n+1)-A111314(n)` -/
def P3111410063550166906.Spec : Prop :=
  ∀ n, P3111410063550166906.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3111410063550166906.correct : P3111410063550166906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P3111410063550166906.a, A175661.P8072801347838773586.a] [A000045, A000045.P11838749114346432762.a, A027383, A027383.P10469167402787846246.a, A111314, A111314.P12517068158908780936.a]

end A175661

/-! ## A175661.P5259800186960723222

`A000032(n+1)+2*A008466(n+1)`
-/

namespace A175661.P5259800186960723222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) + 2 * A008466 (n + 1)

end

end A175661.P5259800186960723222

namespace A175661

/-- `A000032(n+1)+2*A008466(n+1)` -/
def P5259800186960723222.Spec : Prop :=
  ∀ n, P5259800186960723222.a n = A175661 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5259800186960723222.correct : P5259800186960723222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175661] [A175661.P5259800186960723222.a, A175661.P8072801347838773586.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A008466, A008466.P13225017953189168160.a]

end A175661

/-!
# A175662: Sum of primes between successive cubes of primes.

The programs for A175662, there is no canonical definition to state claims against.
-/

/-! ## A175662.P5154837224217093771

`Δ[A007504(A086688(n+1))]`
-/

namespace A175662.P5154837224217093771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A086688 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175662.P5154837224217093771

/-! ## A175662.P15637581871010705310

`Δ[A034387(A030078(n+1))]`
-/

namespace A175662.P15637581871010705310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (A030078 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175662.P15637581871010705310

/-! ## A175662.P3048255148365396498

`Δ[A034387(A051751(n+1))]`
-/

namespace A175662.P3048255148365396498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (A051751 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175662.P3048255148365396498

/-!
# A175663: Maximal run length of primes of the form n, n+2, n+2*3, n+2*3*5,..

The programs for A175663, there is no canonical definition to state claims against.
-/

/-! ## A175663.P2082411533978323646

`A302721(A302706(2*n+3))+A078442(n+1)`
-/

namespace A175663.P2082411533978323646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302721 (A302706 (2 * n + 3)).toNat + A078442 (n + 1)

end

end A175663.P2082411533978323646

/-! ## A175663.P17774260008086067694

`A074039(A007955(n+1))+A010051(n+1)`
-/

namespace A175663.P17774260008086067694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074039 (A007955 (n + 1)).toNat + A010051 (n + 1)

end

end A175663.P17774260008086067694

/-! ## A175663.P3061819328592050638

`A074039(n+1)+A010051(A283995(n+1))`
-/

namespace A175663.P3061819328592050638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074039 (n + 1) + A010051 (A283995 (n + 1)).toNat

end

end A175663.P3061819328592050638

/-! ## A175663.P9947466974218332914

`A074039(n+1)+A010051(A293216(n+1))`
-/

namespace A175663.P9947466974218332914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074039 (n + 1) + A010051 (A293216 (n + 1)).toNat

end

end A175663.P9947466974218332914

/-! ## A175663.P16948739247858778459

`A010051(n+1)*A356227(A078778(n+1))`
-/

namespace A175663.P16948739247858778459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1) * A356227 (A078778 (n + 1)).toNat

end

end A175663.P16948739247858778459

/-!
# A175664: Greater of twin semiprimes.

The programs for A175664, the canonical program `A175664.P16197100699760102453` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175664 has offset 1).

The definition of A175664 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A175648, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A175664.P16197100699760102453

`4+A175648(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A175664

/-- `4+A175648(n+1)` -/
def P16197100699760102453.Spec : Prop :=
  ∀ n, P16197100699760102453.a n = A175664 (n + 1)

theorem P16197100699760102453.correct : P16197100699760102453.Spec := by
  intro n
  simp only [A175664, Nat.add_sub_cancel]

end A175664

/-! ## A175664.P5941046198535329554

`A105571(1+n)+2`
-/

namespace A175664.P5941046198535329554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105571 (1 + n) + 2

end

end A175664.P5941046198535329554

namespace A175664

/-- `A105571(1+n)+2` -/
def P5941046198535329554.Spec : Prop :=
  ∀ n, P5941046198535329554.a n = A175664 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5941046198535329554.correct : P5941046198535329554.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175664] [A175664.P5941046198535329554.a, A175664.P16197100699760102453.a] [A105571, A105571.P16111528285224742405.a, A175648, A175648.P2620209135010887620.f1, A175648.P2620209135010887620.f2, A175648.P2620209135010887620.a, A001358, A001358.P632087320844056370.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a]

end A175664

/-! ## A175664.P8729889621837972478

`filter[A175766(1+n), A064911(#)]`
-/

namespace A175664.P8729889621837972478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175766 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A175664.P8729889621837972478

namespace A175664

/-- `filter[A175766(1+n), A064911(#)]` -/
def P8729889621837972478.Spec : Prop :=
  ∀ n, P8729889621837972478.a n = A175664 (n + 1)

end A175664

/-! ## A175664.P5681891768722759462

`∩[A001358(n+1), A175766(n+1)]`
-/

namespace A175664.P5681891768722759462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175766 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175664.P5681891768722759462

namespace A175664

/-- `∩[A001358(n+1), A175766(n+1)]` -/
def P5681891768722759462.Spec : Prop :=
  ∀ n, (P5681891768722759462.a n : ℤ) = A175664 (n + 1)

end A175664

/-! ## A175664.P8146759989712884742

`∩[A175766(n+1), A176540(n+1)]`
-/

namespace A175664.P8146759989712884742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175766 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175664.P8146759989712884742

namespace A175664

/-- `∩[A175766(n+1), A176540(n+1)]` -/
def P8146759989712884742.Spec : Prop :=
  ∀ n, (P8146759989712884742.a n : ℤ) = A175664 (n + 1)

end A175664

/-! ## A175664.P15911626754341187604

`A009056(A105571(n+1))`
-/

namespace A175664.P15911626754341187604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (A105571 (n + 1)).toNat

end

end A175664.P15911626754341187604

namespace A175664

/-- `A009056(A105571(n+1))` -/
def P15911626754341187604.Spec : Prop :=
  ∀ n, P15911626754341187604.a n = A175664 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15911626754341187604.correct : P15911626754341187604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175664] [A175664.P15911626754341187604.a, A175664.P16197100699760102453.a] [A009056, A009056.P17290872681499510919.a, A105571, A105571.P16111528285224742405.a, A175648, A175648.P2620209135010887620.f1, A175648.P2620209135010887620.f2, A175648.P2620209135010887620.a, A001358, A001358.P632087320844056370.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a]

end A175664

/-! ## A175664.P18092844802175605984

`A020705(A175648(n+1))`
-/

namespace A175664.P18092844802175605984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020705 (A175648 (n + 1)).toNat

end

end A175664.P18092844802175605984

namespace A175664

/-- `A020705(A175648(n+1))` -/
def P18092844802175605984.Spec : Prop :=
  ∀ n, P18092844802175605984.a n = A175664 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18092844802175605984.correct : P18092844802175605984.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175664] [A175664.P18092844802175605984.a, A175664.P16197100699760102453.a] [A020705, A020705.P1213730512334166827.a, A175648, A175648.P2620209135010887620.f1, A175648.P2620209135010887620.f2, A175648.P2620209135010887620.a, A001358, A001358.P632087320844056370.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a]

end A175664

/-!
# A175665: The product of maximal run and minimal run lengths in the binary representation of n.

The programs for A175665, the canonical program `A175665.P4607596782560675310` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175665 has offset 1).

The definition of A175665 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A043276, A175597, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A175665.P4607596782560675310

`A043276(n+1)*A175597(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A175665

/-- `A043276(n+1)*A175597(n+1)` -/
def P4607596782560675310.Spec : Prop :=
  ∀ n, P4607596782560675310.a n = A175665 (n + 1)

theorem P4607596782560675310.correct : P4607596782560675310.Spec := by
  intro n
  simp only [A175665, Nat.add_sub_cancel]

end A175665

/-! ## A175665.P13566788348278859094

`A333352(A382255(1+n))`
-/

namespace A175665.P13566788348278859094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333352 (A382255 (1 + n)).toNat

end

end A175665.P13566788348278859094

namespace A175665

/-- `A333352(A382255(1+n))` -/
def P13566788348278859094.Spec : Prop :=
  ∀ n, P13566788348278859094.a n = A175665 (n + 1)

end A175665

/-! ## A175665.P3845577795852792659

`A043278(A000695(n+1))*A175597(n+1)`
-/

namespace A175665.P3845577795852792659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043278 (A000695 (n + 1)).toNat * A175597 (n + 1)

end

end A175665.P3845577795852792659

namespace A175665

/-- `A043278(A000695(n+1))*A175597(n+1)` -/
def P3845577795852792659.Spec : Prop :=
  ∀ n, P3845577795852792659.a n = A175665 (n + 1)

end A175665

/-! ## A175665.P7779025749565093604

`A043276(n+1)*A144790(A035928(n+1))`
-/

namespace A175665.P7779025749565093604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043276 (n + 1) * A144790 (A035928 (n + 1)).toNat

end

end A175665.P7779025749565093604

namespace A175665

/-- `A043276(n+1)*A144790(A035928(n+1))` -/
def P7779025749565093604.Spec : Prop :=
  ∀ n, P7779025749565093604.a n = A175665 (n + 1)

end A175665

/-! ## A175665.P4596748923969809236

`A043277(A055661(n+1))*A175597(n+1)`
-/

namespace A175665.P4596748923969809236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043277 (A055661 (n + 1)).toNat * A175597 (n + 1)

end

end A175665.P4596748923969809236

namespace A175665

/-- `A043277(A055661(n+1))*A175597(n+1)` -/
def P4596748923969809236.Spec : Prop :=
  ∀ n, P4596748923969809236.a n = A175665 (n + 1)

end A175665

/-! ## A175665.P14502087779009318275

`A043276(n+1)*A144790(A253608(n+1))`
-/

namespace A175665.P14502087779009318275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043276 (n + 1) * A144790 (A253608 (n + 1)).toNat

end

end A175665.P14502087779009318275

namespace A175665

/-- `A043276(n+1)*A144790(A253608(n+1))` -/
def P14502087779009318275.Spec : Prop :=
  ∀ n, P14502087779009318275.a n = A175665 (n + 1)

end A175665

/-! ## A175665.P15940851302254355919

`A043276(n+1)*A090996(A335834(n+1))`
-/

namespace A175665.P15940851302254355919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043276 (n + 1) * A090996 (A335834 (n + 1)).toNat

end

end A175665.P15940851302254355919

namespace A175665

/-- `A043276(n+1)*A090996(A335834(n+1))` -/
def P15940851302254355919.Spec : Prop :=
  ∀ n, P15940851302254355919.a n = A175665 (n + 1)

end A175665

/-! ## A175665.P15511508941318513659

`A043276(n+1)*A136480(A335835(n+1))`
-/

namespace A175665.P15511508941318513659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043276 (n + 1) * A136480 (A335835 (n + 1)).toNat

end

end A175665.P15511508941318513659

namespace A175665

/-- `A043276(n+1)*A136480(A335835(n+1))` -/
def P15511508941318513659.Spec : Prop :=
  ∀ n, P15511508941318513659.a n = A175665 (n + 1)

end A175665

/-! ## A175665.P12650044645184579619

`A067132(A286468(n+1))*A175597(n+1)`
-/

namespace A175665.P12650044645184579619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067132 (A286468 (n + 1)).toNat * A175597 (n + 1)

end

end A175665.P12650044645184579619

namespace A175665

/-- `A067132(A286468(n+1))*A175597(n+1)` -/
def P12650044645184579619.Spec : Prop :=
  ∀ n, P12650044645184579619.a n = A175665 (n + 1)

end A175665

/-! ## A175665.P9460589350440968985

`A038374(A335835(n+1))*A175597(n+1)`
-/

namespace A175665.P9460589350440968985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038374 (A335835 (n + 1)).toNat * A175597 (n + 1)

end

end A175665.P9460589350440968985

namespace A175665

/-- `A038374(A335835(n+1))*A175597(n+1)` -/
def P9460589350440968985.Spec : Prop :=
  ∀ n, P9460589350440968985.a n = A175665 (n + 1)

end A175665

/-! ## A175665.P12215827180032042728

`A043277(A005836(n+2))*A175597(n+1)`
-/

namespace A175665.P12215827180032042728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043277 (A005836 (n + 2)).toNat * A175597 (n + 1)

end

end A175665.P12215827180032042728

namespace A175665

/-- `A043277(A005836(n+2))*A175597(n+1)` -/
def P12215827180032042728.Spec : Prop :=
  ∀ n, P12215827180032042728.a n = A175665 (n + 1)

end A175665

/-! ## A175665.P2415273760659891188

`A038374(A290254(n+2))*A175597(n+1)`
-/

namespace A175665.P2415273760659891188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038374 (A290254 (n + 2)).toNat * A175597 (n + 1)

end

end A175665.P2415273760659891188

namespace A175665

/-- `A038374(A290254(n+2))*A175597(n+1)` -/
def P2415273760659891188.Spec : Prop :=
  ∀ n, P2415273760659891188.a n = A175665 (n + 1)

end A175665

/-! ## A175665.P1539212897892429503

`(A175599(n+1)+A175597(n+1))*A175597(n+1)`
-/

namespace A175665.P1539212897892429503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A175599 (n + 1) + A175597 (n + 1)) * A175597 (n + 1)

end

end A175665.P1539212897892429503

namespace A175665

/-- `(A175599(n+1)+A175597(n+1))*A175597(n+1)` -/
def P1539212897892429503.Spec : Prop :=
  ∀ n, P1539212897892429503.a n = A175665 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1539212897892429503.correct : P1539212897892429503.Spec := by
  intro n
  simp only [A175665, Nat.add_sub_cancel, A175665.P1539212897892429503.a, A175665.P4607596782560675310.a, A043276, A043276.P1642899858786712398.a, A175597, A175597.P15187906800499114256.a, A175599, A175599.P15103203248488645960.a, A035928, A035928.P1929867611185398910.a, A087117, A087117.P16590069521577039516.a, A144790, A144790.P15607644562133245083.a, A341915, A341915.P17925517424698579369.a, A007814, A007814.P13537437864234730737.a, A025480, A025480.P15873863116418380882.a, A036044, A036044.P16648927426293672306.a, A051904, A051904.P3503880915053639126.f1, A051904.P3503880915053639126.a, A062383, A062383.P4595411753464333460.a, A080542, A080542.P9634742044237708567.a, A278222, A278222.P17984582888025768899.a, A001511, A001511.P17146462531039486101.a, A004526, A004526.P10084182425416171735.a, A006068, A006068.P433290056721054414.a, A006519, A006519.P10435570611646570274.a, A028310, A028310.P18130301328277559831.a, A035327, A035327.P258997810375859489.a, A038572, A038572.P6039021529582153667.a, A055945, A055945.P5963763732554067333.a, A278219, A278219.P3825217007817809804.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175665

/-! ## A175665.P17841700382684111626

`(A043276(n+1)-A175599(n+1))*A043276(n+1)`
-/

namespace A175665.P17841700382684111626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A043276 (n + 1) - A175599 (n + 1)) * A043276 (n + 1)

end

end A175665.P17841700382684111626

namespace A175665

/-- `(A043276(n+1)-A175599(n+1))*A043276(n+1)` -/
def P17841700382684111626.Spec : Prop :=
  ∀ n, P17841700382684111626.a n = A175665 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17841700382684111626.correct : P17841700382684111626.Spec := by
  intro n
  simp only [A175665, Nat.add_sub_cancel, A175665.P17841700382684111626.a, A175665.P4607596782560675310.a, A043276, A043276.P1642899858786712398.a, A175597, A175597.P15187906800499114256.a, A175599, A175599.P15103203248488645960.a, A035928, A035928.P1929867611185398910.a, A087117, A087117.P16590069521577039516.a, A144790, A144790.P15607644562133245083.a, A341915, A341915.P17925517424698579369.a, A007814, A007814.P13537437864234730737.a, A025480, A025480.P15873863116418380882.a, A036044, A036044.P16648927426293672306.a, A051904, A051904.P3503880915053639126.f1, A051904.P3503880915053639126.a, A062383, A062383.P4595411753464333460.a, A080542, A080542.P9634742044237708567.a, A278222, A278222.P17984582888025768899.a, A001511, A001511.P17146462531039486101.a, A004526, A004526.P10084182425416171735.a, A006068, A006068.P433290056721054414.a, A006519, A006519.P10435570611646570274.a, A028310, A028310.P18130301328277559831.a, A035327, A035327.P258997810375859489.a, A038572, A038572.P6039021529582153667.a, A055945, A055945.P5963763732554067333.a, A278219, A278219.P3825217007817809804.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175665

/-! ## A175665.P4992977520145529965

`(A175681(n+1)-A043276(n+1))*A043276(n+1)`
-/

namespace A175665.P4992977520145529965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A175681 (n + 1) - A043276 (n + 1)) * A043276 (n + 1)

end

end A175665.P4992977520145529965

namespace A175665

/-- `(A175681(n+1)-A043276(n+1))*A043276(n+1)` -/
def P4992977520145529965.Spec : Prop :=
  ∀ n, P4992977520145529965.a n = A175665 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4992977520145529965.correct : P4992977520145529965.Spec := by
  intro n
  simp only [A175665, Nat.add_sub_cancel, A175665.P4992977520145529965.a, A175665.P4607596782560675310.a, A043276, A043276.P1642899858786712398.a, A175597, A175597.P15187906800499114256.a, A175681, A175681.P8833139429948162726.a, A035928, A035928.P1929867611185398910.a, A087117, A087117.P16590069521577039516.a, A144790, A144790.P15607644562133245083.a, A341915, A341915.P17925517424698579369.a, A007814, A007814.P13537437864234730737.a, A025480, A025480.P15873863116418380882.a, A036044, A036044.P16648927426293672306.a, A051904, A051904.P3503880915053639126.f1, A051904.P3503880915053639126.a, A062383, A062383.P4595411753464333460.a, A080542, A080542.P9634742044237708567.a, A278222, A278222.P17984582888025768899.a, A001511, A001511.P17146462531039486101.a, A004526, A004526.P10084182425416171735.a, A006068, A006068.P433290056721054414.a, A006519, A006519.P10435570611646570274.a, A028310, A028310.P18130301328277559831.a, A035327, A035327.P258997810375859489.a, A038572, A038572.P6039021529582153667.a, A055945, A055945.P5963763732554067333.a, A278219, A278219.P3825217007817809804.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175665

/-! ## A175665.P1381881391076894911

`(A175681(n+1)-A175597(n+1))*A175597(n+1)`
-/

namespace A175665.P1381881391076894911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A175681 (n + 1) - A175597 (n + 1)) * A175597 (n + 1)

end

end A175665.P1381881391076894911

namespace A175665

/-- `(A175681(n+1)-A175597(n+1))*A175597(n+1)` -/
def P1381881391076894911.Spec : Prop :=
  ∀ n, P1381881391076894911.a n = A175665 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1381881391076894911.correct : P1381881391076894911.Spec := by
  intro n
  simp only [A175665, Nat.add_sub_cancel, A175665.P1381881391076894911.a, A175665.P4607596782560675310.a, A043276, A043276.P1642899858786712398.a, A175597, A175597.P15187906800499114256.a, A175681, A175681.P8833139429948162726.a, A035928, A035928.P1929867611185398910.a, A087117, A087117.P16590069521577039516.a, A144790, A144790.P15607644562133245083.a, A341915, A341915.P17925517424698579369.a, A007814, A007814.P13537437864234730737.a, A025480, A025480.P15873863116418380882.a, A036044, A036044.P16648927426293672306.a, A051904, A051904.P3503880915053639126.f1, A051904.P3503880915053639126.a, A062383, A062383.P4595411753464333460.a, A080542, A080542.P9634742044237708567.a, A278222, A278222.P17984582888025768899.a, A001511, A001511.P17146462531039486101.a, A004526, A004526.P10084182425416171735.a, A006068, A006068.P433290056721054414.a, A006519, A006519.P10435570611646570274.a, A028310, A028310.P18130301328277559831.a, A035327, A035327.P258997810375859489.a, A038572, A038572.P6039021529582153667.a, A055945, A055945.P5963763732554067333.a, A278219, A278219.P3825217007817809804.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175665

/-!
# A175666: Sum of Sophie Germain prime p and corresponding safe prime q=2p+1.

The programs for A175666, the canonical program `A175666.P11802829545752177848` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175666 has offset 1).

The definition of A175666 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005384, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A175666.P11802829545752177848

`3*A005384(n+1)+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A175666

/-- `3*A005384(n+1)+1` -/
def P11802829545752177848.Spec : Prop :=
  ∀ n, P11802829545752177848.a n = A175666 (n + 1)

theorem P11802829545752177848.correct : P11802829545752177848.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel]

end A175666

/-! ## A175666.P4048509339128168689

`(3*A005385(n+1)-1)/2`
-/

namespace A175666.P4048509339128168689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A005385 (n + 1) - 1 : ℚ) / 2

end

end A175666.P4048509339128168689

namespace A175666

/-- `(3*A005385(n+1)-1)/2` -/
def P4048509339128168689.Spec : Prop :=
  ∀ n, P4048509339128168689.a n = (A175666 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4048509339128168689.correct : P4048509339128168689.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel, A175666.P4048509339128168689.a, A175666.P11802829545752177848.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175666

/-! ## A175666.P11929778478489547674

`A005384(n+1)+A005385(n+1)`
-/

namespace A175666.P11929778478489547674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1) + A005385 (n + 1)

end

end A175666.P11929778478489547674

namespace A175666

/-- `A005384(n+1)+A005385(n+1)` -/
def P11929778478489547674.Spec : Prop :=
  ∀ n, P11929778478489547674.a n = A175666 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11929778478489547674.correct : P11929778478489547674.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel, A175666.P11929778478489547674.a, A175666.P11802829545752177848.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175666

/-! ## A175666.P5839371804157168322

`3*A176045(n+1)-2`
-/

namespace A175666.P5839371804157168322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A176045 (n + 1) - 2

end

end A175666.P5839371804157168322

namespace A175666

/-- `3*A176045(n+1)-2` -/
def P5839371804157168322.Spec : Prop :=
  ∀ n, P5839371804157168322.a n = A175666 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5839371804157168322.correct : P5839371804157168322.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel, A175666.P5839371804157168322.a, A175666.P11802829545752177848.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A176045, A176045.P10228396740254184789.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175666

/-! ## A175666.P4595825422601154245

`3*A077065(n+1)/2+1`
-/

namespace A175666.P4595825422601154245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((A077065 (n + 1) : ℚ) / 2) + 1

end

end A175666.P4595825422601154245

namespace A175666

/-- `3*A077065(n+1)/2+1` -/
def P4595825422601154245.Spec : Prop :=
  ∀ n, P4595825422601154245.a n = (A175666 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4595825422601154245.correct : P4595825422601154245.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel, A175666.P4595825422601154245.a, A175666.P11802829545752177848.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A077065, A077065.P3431251406781570749.a, A005385, A005385.P12850744102754472242.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175666

/-! ## A175666.P9225524731140844268

`A176045(n+1)+A077065(n+1)`
-/

namespace A175666.P9225524731140844268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176045 (n + 1) + A077065 (n + 1)

end

end A175666.P9225524731140844268

namespace A175666

/-- `A176045(n+1)+A077065(n+1)` -/
def P9225524731140844268.Spec : Prop :=
  ∀ n, P9225524731140844268.a n = A175666 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9225524731140844268.correct : P9225524731140844268.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel, A175666.P9225524731140844268.a, A175666.P11802829545752177848.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A077065, A077065.P3431251406781570749.a, A176045, A176045.P10228396740254184789.a, A005385, A005385.P12850744102754472242.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175666

/-! ## A175666.P1849981428674753277

`A005384(n+1)+A077065(n+1)+1`
-/

namespace A175666.P1849981428674753277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1) + (A077065 (n + 1) + 1)

end

end A175666.P1849981428674753277

namespace A175666

/-- `A005384(n+1)+A077065(n+1)+1` -/
def P1849981428674753277.Spec : Prop :=
  ∀ n, P1849981428674753277.a n = A175666 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1849981428674753277.correct : P1849981428674753277.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel, A175666.P1849981428674753277.a, A175666.P11802829545752177848.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A077065, A077065.P3431251406781570749.a, A005385, A005385.P12850744102754472242.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175666

/-! ## A175666.P4291244231941440919

`A005385(n+1)+A176045(n+1)-1`
-/

namespace A175666.P4291244231941440919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005385 (n + 1) + (A176045 (n + 1) - 1)

end

end A175666.P4291244231941440919

namespace A175666

/-- `A005385(n+1)+A176045(n+1)-1` -/
def P4291244231941440919.Spec : Prop :=
  ∀ n, P4291244231941440919.a n = A175666 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4291244231941440919.correct : P4291244231941440919.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel, A175666.P4291244231941440919.a, A175666.P11802829545752177848.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A176045, A176045.P10228396740254184789.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175666

/-! ## A175666.P17886952427521467827

`A005385(n+1)+A077065(n+1)/2`
-/

namespace A175666.P17886952427521467827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005385 (n + 1) : ℚ) + (A077065 (n + 1) : ℚ) / 2

end

end A175666.P17886952427521467827

namespace A175666

/-- `A005385(n+1)+A077065(n+1)/2` -/
def P17886952427521467827.Spec : Prop :=
  ∀ n, P17886952427521467827.a n = (A175666 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17886952427521467827.correct : P17886952427521467827.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel, A175666.P17886952427521467827.a, A175666.P11802829545752177848.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A077065, A077065.P3431251406781570749.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175666

/-! ## A175666.P13655141187619328286

`A005384(n+1)+A176045(n+1)+A005384(n+1)`
-/

namespace A175666.P13655141187619328286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1) + (A176045 (n + 1) + A005384 (n + 1))

end

end A175666.P13655141187619328286

namespace A175666

/-- `A005384(n+1)+A176045(n+1)+A005384(n+1)` -/
def P13655141187619328286.Spec : Prop :=
  ∀ n, P13655141187619328286.a n = A175666 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13655141187619328286.correct : P13655141187619328286.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel, A175666.P13655141187619328286.a, A175666.P11802829545752177848.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A176045, A176045.P10228396740254184789.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175666

/-! ## A175666.P2955928314794198114

`A005384(n+1)+A156592(n+1)/A005384(n+1)`
-/

namespace A175666.P2955928314794198114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005384 (n + 1) : ℚ) + (A156592 (n + 1) : ℚ) / (A005384 (n + 1) : ℚ)

end

end A175666.P2955928314794198114

namespace A175666

/-- `A005384(n+1)+A156592(n+1)/A005384(n+1)` -/
def P2955928314794198114.Spec : Prop :=
  ∀ n, P2955928314794198114.a n = (A175666 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2955928314794198114.correct : P2955928314794198114.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel, A175666.P2955928314794198114.a, A175666.P11802829545752177848.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A156592, A156592.P11546580422876167646.a, A005385, A005385.P12850744102754472242.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175666

/-! ## A175666.P5004439733718872694

`A005385(n+1)+A156592(n+1)/A005385(n+1)`
-/

namespace A175666.P5004439733718872694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005385 (n + 1) : ℚ) + (A156592 (n + 1) : ℚ) / (A005385 (n + 1) : ℚ)

end

end A175666.P5004439733718872694

namespace A175666

/-- `A005385(n+1)+A156592(n+1)/A005385(n+1)` -/
def P5004439733718872694.Spec : Prop :=
  ∀ n, P5004439733718872694.a n = (A175666 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5004439733718872694.correct : P5004439733718872694.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel, A175666.P5004439733718872694.a, A175666.P11802829545752177848.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A156592, A156592.P11546580422876167646.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175666

/-! ## A175666.P17129700649506721543

`A194593(n+2)-A176045(n+1)`
-/

namespace A175666.P17129700649506721543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194593 (n + 2) - A176045 (n + 1)

end

end A175666.P17129700649506721543

namespace A175666

/-- `A194593(n+2)-A176045(n+1)` -/
def P17129700649506721543.Spec : Prop :=
  ∀ n, P17129700649506721543.a n = A175666 (n + 1)

end A175666

/-! ## A175666.P11065692163665220473

`A079148(n+3)+A005384(n+1)`
-/

namespace A175666.P11065692163665220473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079148 (n + 3) + A005384 (n + 1)

end

end A175666.P11065692163665220473

namespace A175666

/-- `A079148(n+3)+A005384(n+1)` -/
def P11065692163665220473.Spec : Prop :=
  ∀ n, P11065692163665220473.a n = A175666 (n + 1)

end A175666

/-! ## A175666.P2948242716334610417

`A005385(n+1)+p?[A348511(n+1)]`
-/

namespace A175666.P2948242716334610417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348511 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005385 (n + 1) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A175666.P2948242716334610417

namespace A175666

/-- `A005385(n+1)+p?[A348511(n+1)]` -/
def P2948242716334610417.Spec : Prop :=
  ∀ n, P2948242716334610417.a n = A175666 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2948242716334610417.correct : P2948242716334610417.Spec := by
  intro n
  simp only [A175666, Nat.add_sub_cancel, A175666.P2948242716334610417.f1, A175666.P2948242716334610417.a, A175666.P11802829545752177848.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, A122111, A122111.P18124015185857335041.a, A243074, A243074.P6910029884229255604.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175666

/-! ## A175666.P3820301853012292822

`p?[2*A000040(n+1)+1]+p?[A348511(n+1)]`
-/

namespace A175666.P3820301853012292822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000040 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348511 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

end

end A175666.P3820301853012292822

namespace A175666

/-- `p?[2*A000040(n+1)+1]+p?[A348511(n+1)]` -/
def P3820301853012292822.Spec : Prop :=
  ∀ n, P3820301853012292822.a n = A175666 (n + 1)

end A175666

/-! ## A175666.P7137138890052051679

`A005385(n+1)+A000040(A072192(n+1))`
-/

namespace A175666.P7137138890052051679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005385 (n + 1) + A000040 (A072192 (n + 1)).toNat

end

end A175666.P7137138890052051679

namespace A175666

/-- `A005385(n+1)+A000040(A072192(n+1))` -/
def P7137138890052051679.Spec : Prop :=
  ∀ n, P7137138890052051679.a n = A175666 (n + 1)

end A175666

/-! ## A175666.P10939057493737626310

`A023590(A072192(n+1))+A005384(n+1)`
-/

namespace A175666.P10939057493737626310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023590 (A072192 (n + 1)).toNat + A005384 (n + 1)

end

end A175666.P10939057493737626310

namespace A175666

/-- `A023590(A072192(n+1))+A005384(n+1)` -/
def P10939057493737626310.Spec : Prop :=
  ∀ n, P10939057493737626310.a n = A175666 (n + 1)

end A175666

/-! ## A175666.P11249783956678016392

`A077065(n+1)+A000203(A005384(n+1))`
-/

namespace A175666.P11249783956678016392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077065 (n + 1) + A000203 (A005384 (n + 1)).toNat

end

end A175666.P11249783956678016392

namespace A175666

/-- `A077065(n+1)+A000203(A005384(n+1))` -/
def P11249783956678016392.Spec : Prop :=
  ∀ n, P11249783956678016392.a n = A175666 (n + 1)

end A175666

/-! ## A175666.P7432611023116343036

`∩[A088707(n+1), A179209(n+1)]`
-/

namespace A175666.P7432611023116343036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088707 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179209 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175666.P7432611023116343036

namespace A175666

/-- `∩[A088707(n+1), A179209(n+1)]` -/
def P7432611023116343036.Spec : Prop :=
  ∀ n, (P7432611023116343036.a n : ℤ) = A175666 (n + 1)

end A175666

/-!
# A175668: First differences of A175648.

The programs for A175668, the canonical program `A175668.P1868408342156283504` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175668 has offset 1).

The definition of A175668 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A175648, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A175668.P1868408342156283504

`A175648(n+2)-A175648(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A175668

/-- `A175648(n+2)-A175648(n+1)` -/
def P1868408342156283504.Spec : Prop :=
  ∀ n, P1868408342156283504.a n = A175668 (n + 1)

theorem P1868408342156283504.correct : P1868408342156283504.Spec := by
  intro n
  simp only [A175668, Nat.add_sub_cancel]

end A175668

/-! ## A175668.P17821756380606542065

`Δ[A105571(1+n)]`
-/

namespace A175668.P17821756380606542065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105571 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175668.P17821756380606542065

namespace A175668

/-- `Δ[A105571(1+n)]` -/
def P17821756380606542065.Spec : Prop :=
  ∀ n, P17821756380606542065.a n = A175668 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17821756380606542065.correct : P17821756380606542065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175668] [A175668.P17821756380606542065.f1, A175668.P17821756380606542065.a, A175668.P1868408342156283504.a] [A105571, A105571.P16111528285224742405.a, A175648, A175648.P2620209135010887620.f1, A175648.P2620209135010887620.f2, A175648.P2620209135010887620.a, A001358, A001358.P632087320844056370.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a]

end A175668

/-! ## A175668.P9199816421401109812

`Δ[A175648(1+n)]`
-/

namespace A175668.P9199816421401109812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175648 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175668.P9199816421401109812

namespace A175668

/-- `Δ[A175648(1+n)]` -/
def P9199816421401109812.Spec : Prop :=
  ∀ n, P9199816421401109812.a n = A175668 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P9199816421401109812.correct : P9199816421401109812.Spec := by
  intro n
  simp only [A175668, Nat.add_sub_cancel, A175668.P9199816421401109812.f1, A175668.P9199816421401109812.a, A175668.P1868408342156283504.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A175668

/-! ## A175668.P2809111990267641964

`A105571(n+2)-A105571(n+1)`
-/

namespace A175668.P2809111990267641964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105571 (n + 2) - A105571 (n + 1)

end

end A175668.P2809111990267641964

namespace A175668

/-- `A105571(n+2)-A105571(n+1)` -/
def P2809111990267641964.Spec : Prop :=
  ∀ n, P2809111990267641964.a n = A175668 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2809111990267641964.correct : P2809111990267641964.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175668] [A175668.P2809111990267641964.a, A175668.P1868408342156283504.a] [A105571, A105571.P16111528285224742405.a, A175648, A175648.P2620209135010887620.f1, A175648.P2620209135010887620.f2, A175648.P2620209135010887620.a, A001358, A001358.P632087320844056370.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a]

end A175668

/-! ## A175668.P8325674962040457888

`Δ[A175664(n+1)]`
-/

namespace A175668.P8325674962040457888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175664 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175668.P8325674962040457888

namespace A175668

/-- `Δ[A175664(n+1)]` -/
def P8325674962040457888.Spec : Prop :=
  ∀ n, P8325674962040457888.a n = A175668 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8325674962040457888.correct : P8325674962040457888.Spec := by
  intro n
  simp only [A175668, Nat.add_sub_cancel, A175668.P8325674962040457888.f1, A175668.P8325674962040457888.a, A175668.P1868408342156283504.a, A175648, A175648.P2620209135010887620.f1, A175648.P2620209135010887620.f2, A175648.P2620209135010887620.a, A175664, A175664.P16197100699760102453.a, A001358, A001358.P632087320844056370.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175668

/-! ## A175668.P1001578197356088025

`A175664(n+2)-A175664(n+1)`
-/

namespace A175668.P1001578197356088025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175664 (n + 2) - A175664 (n + 1)

end

end A175668.P1001578197356088025

namespace A175668

/-- `A175664(n+2)-A175664(n+1)` -/
def P1001578197356088025.Spec : Prop :=
  ∀ n, P1001578197356088025.a n = A175668 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1001578197356088025.correct : P1001578197356088025.Spec := by
  intro n
  simp only [A175668, Nat.add_sub_cancel, A175668.P1001578197356088025.a, A175668.P1868408342156283504.a, A175648, A175648.P2620209135010887620.f1, A175648.P2620209135010887620.f2, A175648.P2620209135010887620.a, A175664, A175664.P16197100699760102453.a, A001358, A001358.P632087320844056370.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175668

/-!
# A175670: Composite numbers n such that p^2 * (p - 1) divides 2(n - p) for every prime p dividing n.

The programs for A175670, there is no canonical definition to state claims against.
-/

/-! ## A175670.P11869977747502816853

`A081611(∑[5*2^n])`
-/

namespace A175670.P11869977747502816853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * 2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081611 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A175670.P11869977747502816853

/-! ## A175670.P15214933574365929211

`∑[A132383(A147617(n))]`
-/

namespace A175670.P15214933574365929211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132383 (A147617 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175670.P15214933574365929211

/-! ## A175670.P3688814881704772339

`A105321(A273180(n+2))`
-/

namespace A175670.P3688814881704772339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105321 (A273180 (n + 2)).toNat

end

end A175670.P3688814881704772339

/-! ## A175670.P9589833998884502710

`∑[A061392(A106421(n+1))]`
-/

namespace A175670.P9589833998884502710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061392 (A106421 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A175670.P9589833998884502710

/-! ## A175670.P5099204765672001091

`4*A033676(A001787(n+1))`
-/

namespace A175670.P5099204765672001091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A033676 (A001787 (n + 1)).toNat

end

end A175670.P5099204765672001091

/-!
# A175671: Denominator of [x^(2n)] of the Taylor expansion log(cosec(x)*arctan(x)).

The programs for A175671, there is no canonical definition to state claims against.
-/

/-! ## A175671.P212849762997303497

`A114136(n+1)*A232562(A168450(n))`
-/

namespace A175671.P212849762997303497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114136 (n + 1) * A232562 (A168450 n).toNat

end

end A175671.P212849762997303497

/-!
# A175672: y-values in the solution to x^2 - 28*y^2=1.

The programs for A175672, the canonical program `A175672.P3101595619347321225` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175672 has offset 1).

The definition of A175672 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175672.P14021667010969225587

`ogf(24x/(1-254x+x^2))`
-/

namespace A175672.P14021667010969225587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 24] [1, -254, 1] n

end

end A175672.P14021667010969225587

namespace A175672

/-- `ogf(24x/(1-254x+x^2))` -/
def P14021667010969225587.Spec : Prop :=
  ∀ n, P14021667010969225587.a n = A175672 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14021667010969225587.correct : P14021667010969225587.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A175672, Nat.add_sub_cancel, A175672.P14021667010969225587.a, A175672.P3101595619347321225.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A175672

/-! ## A175672.P3101595619347321225

`254*a(n-1)-a(n-2)` with `a(0)=0, a(1)=24`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175672

/-- `254*a(n-1)-a(n-2)` -/
def P3101595619347321225.Spec : Prop :=
  ∀ n, P3101595619347321225.a n = A175672 (n + 1)

theorem P3101595619347321225.correct : P3101595619347321225.Spec := by
  intro n
  simp only [A175672, Nat.add_sub_cancel]

end A175672

/-! ## A175672.P17691944972182767952

`A001080(n)*A001081(n)`
-/

namespace A175672.P17691944972182767952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001080 n * A001081 n

end

end A175672.P17691944972182767952

namespace A175672

/-- `A001080(n)*A001081(n)` -/
def P17691944972182767952.Spec : Prop :=
  ∀ n, P17691944972182767952.a n = A175672 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17691944972182767952.correct : P17691944972182767952.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175672] [A175672.P17691944972182767952.a, A175672.P3101595619347321225.a] [A001080, A001080.P4242873644044324586.a, A001081, A001081.P10681149803492547199.a]

end A175672

/-! ## A175672.P3195428905884388101

`A001081(n)*A204517(3*n+2)`
-/

namespace A175672.P3195428905884388101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001081 n * A204517 (3 * n + 2)

end

end A175672.P3195428905884388101

namespace A175672

/-- `A001081(n)*A204517(3*n+2)` -/
def P3195428905884388101.Spec : Prop :=
  ∀ n, P3195428905884388101.a n = A175672 (n + 1)

end A175672

/-! ## A175672.P10895274213157736413

`(A307173(n+1)-A159678(n+1))*A001081(n)`
-/

namespace A175672.P10895274213157736413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A307173 (n + 1) - A159678 (n + 1)) * A001081 n

end

end A175672.P10895274213157736413

namespace A175672

/-- `(A307173(n+1)-A159678(n+1))*A001081(n)` -/
def P10895274213157736413.Spec : Prop :=
  ∀ n, P10895274213157736413.a n = A175672 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10895274213157736413.correct : P10895274213157736413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175672] [A175672.P10895274213157736413.a, A175672.P3101595619347321225.a] [A001081, A001081.P10681149803492547199.a, A159678, A159678.P4994080254151396250.a, A307173, A307173.P4414439459139758788.a]

end A175672

/-!
# A175676: a(n) = binomial(n,3) mod n.

The programs for A175676, the canonical program `A175676.P4829225361434916953` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175676 has offset 1).

The definition of A175676 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+1, 3)%(n+1)` (program `A175676.P4829225361434916953`, by `A175676.P4829225361434916953.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175676.P4829225361434916953

`C(n+1, 3)%(n+1)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175676

/-- `C(n+1, 3)%(n+1)` -/
def P4829225361434916953.Spec : Prop :=
  ∀ n, (P4829225361434916953.a n : ℤ) = A175676 (n + 1)

theorem P4829225361434916953.correct : P4829225361434916953.Spec := by
  intro n
  simp only [A175676, Nat.add_sub_cancel]

end A175676

/-! ## A175676.P2000761748845395804

`ogf(x^2/(1-2x^3+x^6))`
-/

namespace A175676.P2000761748845395804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, 0, 0, -2, 0, 0, 1] n

end

end A175676.P2000761748845395804

namespace A175676

/-- `ogf(x^2/(1-2x^3+x^6))` -/
def P2000761748845395804.Spec : Prop :=
  ∀ n, P2000761748845395804.a n = A175676 (n + 1)

end A175676

/-! ## A175676.P1891341993679921175

`A008620(n)*A079978(n+1)`
-/

namespace A175676.P1891341993679921175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 n * A079978 (n + 1)

end

end A175676.P1891341993679921175

namespace A175676

/-- `A008620(n)*A079978(n+1)` -/
def P1891341993679921175.Spec : Prop :=
  ∀ n, P1891341993679921175.a n = A175676 (n + 1)

end A175676

/-! ## A175676.P9498690893059393103

`∑[C(n, 2)]%(1+n)`
-/

namespace A175676.P9498690893059393103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (1 + n)

end

end A175676.P9498690893059393103

namespace A175676

/-- `∑[C(n, 2)]%(1+n)` -/
def P9498690893059393103.Spec : Prop :=
  ∀ n, (P9498690893059393103.a n : ℤ) = A175676 (n + 1)

end A175676

/-! ## A175676.P3323510931062524519

`Δ[C(∑[char[3*n]], 2)]`
-/

namespace A175676.P3323510931062524519
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A175676.P3323510931062524519

namespace A175676

/-- `Δ[C(∑[char[3*n]], 2)]` -/
def P3323510931062524519.Spec : Prop :=
  ∀ n, P3323510931062524519.a n = A175676 (n + 1)

end A175676

/-! ## A175676.P4325736883229093518

`∑[2*n²]%(n+1)`
-/

namespace A175676.P4325736883229093518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1)

end

end A175676.P4325736883229093518

namespace A175676

/-- `∑[2*n²]%(n+1)` -/
def P4325736883229093518.Spec : Prop :=
  ∀ n, (P4325736883229093518.a n : ℤ) = A175676 (n + 1)

end A175676

/-! ## A175676.P10813890826721109518

`abs(∑[n-∑[n]]%(n+1))`
-/

namespace A175676.P10813890826721109518
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (n + 1 : ℤ)|

end

end A175676.P10813890826721109518

namespace A175676

/-- `abs(∑[n-∑[n]]%(n+1))` -/
def P10813890826721109518.Spec : Prop :=
  ∀ n, P10813890826721109518.a n = A175676 (n + 1)

end A175676

/-! ## A175676.P5269432848359588278

`∑[∑[2*n]]%(n+1)/2`
-/

namespace A175676.P5269432848359588278
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1) : ℕ) : ℚ) / 2

end

end A175676.P5269432848359588278

namespace A175676

/-- `∑[∑[2*n]]%(n+1)/2` -/
def P5269432848359588278.Spec : Prop :=
  ∀ n, P5269432848359588278.a n = (A175676 (n + 1) : ℚ)

end A175676

/-! ## A175676.P4424638643463786683

`a(n-3)+a(n%3)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A175676.P4424638643463786683
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  a (n - 3) + a (n % 3)

end

end A175676.P4424638643463786683

namespace A175676

/-- `a(n-3)+a(n%3)` -/
def P4424638643463786683.Spec : Prop :=
  ∀ n, (P4424638643463786683.a n : ℤ) = A175676 (n + 1)

end A175676

/-! ## A175676.P16661343308867329559

`round(n/(lcm(3, n+1)-(n-2)))`
-/

namespace A175676.P16661343308867329559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / ((Nat.lcm 3 (n + 1) : ℤ) - ((n : ℤ) - 2) : ℚ))

end

end A175676.P16661343308867329559

namespace A175676

/-- `round(n/(lcm(3, n+1)-(n-2)))` -/
def P16661343308867329559.Spec : Prop :=
  ∀ n, P16661343308867329559.a n = A175676 (n + 1)

end A175676

/-! ## A175676.P10453237379451163740

`root(∑[∑[n+1]]%(n+1), 2)²`
-/

namespace A175676.P10453237379451163740
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((((∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1) : ℕ) : ℝ) ^ (1 / (2 : ℝ))) ^ 2

end

end A175676.P10453237379451163740

namespace A175676

/-- `root(∑[∑[n+1]]%(n+1), 2)²` -/
def P10453237379451163740.Spec : Prop :=
  ∀ n, P10453237379451163740.a n = (A175676 (n + 1) : ℝ)

end A175676

/-! ## A175676.P11451786465796492182

`sqrt(∑[∑[n+1]]²%(n+1)²)`
-/

namespace A175676.P11451786465796492182
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 % (n + 1) ^ 2 : ℕ) : ℝ)

end

end A175676.P11451786465796492182

namespace A175676

/-- `sqrt(∑[∑[n+1]]²%(n+1)²)` -/
def P11451786465796492182.Spec : Prop :=
  ∀ n, P11451786465796492182.a n = (A175676 (n + 1) : ℝ)

end A175676

/-! ## A175676.P15207597163429565006

`(gcd(3, n+1)-1)*(n+1)/6`
-/

namespace A175676.P15207597163429565006
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.gcd 3 (n + 1) : ℤ) - 1 : ℚ) * ((n + 1 : ℚ) / 6)

end

end A175676.P15207597163429565006

namespace A175676

/-- `(gcd(3, n+1)-1)*(n+1)/6` -/
def P15207597163429565006.Spec : Prop :=
  ∀ n, P15207597163429565006.a n = (A175676 (n + 1) : ℚ)

end A175676

/-! ## A175676.P15000331480081234065

`(1-(n+1)²%3)*(n+1)/3`
-/

namespace A175676.P15000331480081234065
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - (((n + 1) ^ 2 % 3 : ℕ) : ℤ) : ℚ) * ((n + 1 : ℚ) / 3)

end

end A175676.P15000331480081234065

namespace A175676

/-- `(1-(n+1)²%3)*(n+1)/3` -/
def P15000331480081234065.Spec : Prop :=
  ∀ n, P15000331480081234065.a n = (A175676 (n + 1) : ℚ)

end A175676

/-! ## A175676.P4395608726020924483

`ceil((n+1)/3)*Δ[ceil((n+1)/3)]`
-/

namespace A175676.P4395608726020924483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℚ) / 3⌉ * (f1 (n + 1) - f1 n)

end

end A175676.P4395608726020924483

namespace A175676

/-- `ceil((n+1)/3)*Δ[ceil((n+1)/3)]` -/
def P4395608726020924483.Spec : Prop :=
  ∀ n, P4395608726020924483.a n = A175676 (n + 1)

end A175676

/-! ## A175676.P12669012330927661100

`a(n-3)/(1-3/(n+1))` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A175676.P12669012330927661100
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  a (n - 3) / (1 - 3 / (n + 1 : ℚ))

end

end A175676.P12669012330927661100

namespace A175676

/-- `a(n-3)/(1-3/(n+1))` -/
def P12669012330927661100.Spec : Prop :=
  ∀ n, P12669012330927661100.a n = (A175676 (n + 1) : ℚ)

end A175676

/-! ## A175676.P14130088374264003255

`a(n-3)+1-a(n-1)^a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A175676.P14130088374264003255
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  a (n - 3) + (1 - a (n - 1) ^ (a (n - 3)))

end

end A175676.P14130088374264003255

namespace A175676

/-- `a(n-3)+1-a(n-1)^a(n-3)` -/
def P14130088374264003255.Spec : Prop :=
  ∀ n, P14130088374264003255.a n = (A175676 (n + 1) : ℝ)

end A175676

/-! ## A175676.P9993531479429700886

`1-(a(n-1)^a(n-3)-a(n-3))` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A175676.P9993531479429700886
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  1 - (a (n - 1) ^ (a (n - 3)) - a (n - 3))

end

end A175676.P9993531479429700886

namespace A175676

/-- `1-(a(n-1)^a(n-3)-a(n-3))` -/
def P9993531479429700886.Spec : Prop :=
  ∀ n, P9993531479429700886.a n = (A175676 (n + 1) : ℝ)

end A175676

/-! ## A175676.P6607797344286032860

`∑[a(n-3)²]-(a(n-1)+a(n-2))` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A175676.P6607797344286032860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  f1 (n - 3) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (a (n - 1) + a (n - 2))

end

end A175676.P6607797344286032860

namespace A175676

/-- `∑[a(n-3)²]-(a(n-1)+a(n-2))` -/
def P6607797344286032860.Spec : Prop :=
  ∀ n, P6607797344286032860.a n = A175676 (n + 1)

end A175676

/-! ## A175676.P819982997288624248

`∑[a(n-3)²]-a(n-1)-a(n-2)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A175676.P819982997288624248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  f1 (n - 3) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 1) - a (n - 2)

end

end A175676.P819982997288624248

namespace A175676

/-- `∑[a(n-3)²]-a(n-1)-a(n-2)` -/
def P819982997288624248.Spec : Prop :=
  ∀ n, P819982997288624248.a n = A175676 (n + 1)

end A175676

/-!
# A175677: Binomial(n,4) mod n.

The programs for A175677, the canonical program `A175677.P18369609069159197558` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175677 has offset 1).

The definition of A175677 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+1, 4)%(n+1)` (program `A175677.P18369609069159197558`, by `A175677.P18369609069159197558.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A175677.P18369609069159197558

`C(n+1, 4)%(n+1)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175677

/-- `C(n+1, 4)%(n+1)` -/
def P18369609069159197558.Spec : Prop :=
  ∀ n, (P18369609069159197558.a n : ℤ) = A175677 (n + 1)

theorem P18369609069159197558.correct : P18369609069159197558.Spec := by
  intro n
  simp only [A175677, Nat.add_sub_cancel]

end A175677

/-! ## A175677.P12954479847941458953

`∑[C(n, 3)]%(1+n)`
-/

namespace A175677.P12954479847941458953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (1 + n)

end

end A175677.P12954479847941458953

namespace A175677

/-- `∑[C(n, 3)]%(1+n)` -/
def P12954479847941458953.Spec : Prop :=
  ∀ n, (P12954479847941458953.a n : ℤ) = A175677 (n + 1)

end A175677

/-! ## A175677.P13399767217145834097

`∑[∑[n+∑[n]]]%(n+1)`
-/

namespace A175677.P13399767217145834097
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1)

end

end A175677.P13399767217145834097

namespace A175677

/-- `∑[∑[n+∑[n]]]%(n+1)` -/
def P13399767217145834097.Spec : Prop :=
  ∀ n, (P13399767217145834097.a n : ℤ) = A175677 (n + 1)

end A175677

/-! ## A175677.P17374812243537060553

`1-A111607(n+1)+n`
-/

namespace A175677.P17374812243537060553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A111607 (n + 1) + (n : ℤ)

end

end A175677.P17374812243537060553

namespace A175677

/-- `1-A111607(n+1)+n` -/
def P17374812243537060553.Spec : Prop :=
  ∀ n, P17374812243537060553.a n = A175677 (n + 1)

end A175677

/-! ## A175677.P4971420156230382961

`n-A176145(n+3)%(n+1)`
-/

namespace A175677.P4971420156230382961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.tmod (A176145 (n + 3)) (n + 1 : ℤ)

end

end A175677.P4971420156230382961

namespace A175677

/-- `n-A176145(n+3)%(n+1)` -/
def P4971420156230382961.Spec : Prop :=
  ∀ n, P4971420156230382961.a n = A175677 (n + 1)

end A175677

/-! ## A175677.P2571375299076058051

`A026393(n+2)%(n+1)*and(1, ∏{p}[n, #])`
-/

namespace A175677.P2571375299076058051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A026393 (n + 2)) (n + 1 : ℤ) * (Nat.land 1 (∏ p ∈ Nat.primeFactors (f1 n), p) : ℤ)

end

end A175677.P2571375299076058051

namespace A175677

/-- `A026393(n+2)%(n+1)*and(1, ∏{p}[n, #])` -/
def P2571375299076058051.Spec : Prop :=
  ∀ n, P2571375299076058051.a n = A175677 (n + 1)

end A175677

/-! ## A175677.P8282165247481770057

`A231642(∑[n]+4)`
-/

namespace A175677.P8282165247481770057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231642 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A175677.P8282165247481770057

namespace A175677

/-- `A231642(∑[n]+4)` -/
def P8282165247481770057.Spec : Prop :=
  ∀ n, P8282165247481770057.a n = A175677 (n + 1)

end A175677

/-! ## A175677.P4958681730151889724

`A397275(A238377(n))`
-/

namespace A175677.P4958681730151889724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397275 (A238377 n).toNat

end

end A175677.P4958681730151889724

namespace A175677

/-- `A397275(A238377(n))` -/
def P4958681730151889724.Spec : Prop :=
  ∀ n, P4958681730151889724.a n = A175677 (n + 1)

end A175677

/-!
# A175678: Numbers m such that the arithmetic mean Ad(m) of the divisors of m and the arithmetic mean Ah(m) of the numbers h < m such that gcd(h,m) = 1 are both integer.

The programs for A175678, there is no canonical definition to state claims against.
-/

/-! ## A175678.P4365763938185522403

`∩[floor(2/acot(n)), A003601(n+1)]`
-/

namespace A175678.P4365763938185522403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / SequenceMachineLib.acot (n : ℝ)⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175678.P4365763938185522403

/-! ## A175678.P15936439804992704875

`∩[floor(2/acot(n)), A023883(n+1)]`
-/

namespace A175678.P15936439804992704875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / SequenceMachineLib.acot (n : ℝ)⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023883 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175678.P15936439804992704875

/-! ## A175678.P18192892425997420113

`eq[(n%2)^n, A057021(n+1)]+1`
-/

namespace A175678.P18192892425997420113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n % 2) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057021 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A175678.P18192892425997420113

/-! ## A175678.P14441535798209867207

`eq[C(or(1, n), n), A176801(n+1)]+1`
-/

namespace A175678.P14441535798209867207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.lor 1 n) n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176801 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A175678.P14441535798209867207

/-! ## A175678.P14306126402028072668

`record[gcd(n*and(1, n)+1, A054025(n+1))]`
-/

namespace A175678.P14306126402028072668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n * Nat.land 1 n + 1 : ℤ) (A054025 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A175678.P14306126402028072668

/-! ## A175678.P15426580880961802326

`filter[A004277(n), A245656(#)]`
-/

namespace A175678.P15426580880961802326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A175678.P15426580880961802326

/-! ## A175678.P15493211699253848669

`filter[A103517(n), A245656(#)]`
-/

namespace A175678.P15493211699253848669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A175678.P15493211699253848669

/-! ## A175678.P12901891159509894076

`filter[A003601(n+1), A135528(#)]`
-/

namespace A175678.P12901891159509894076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A175678.P12901891159509894076

/-! ## A175678.P2954798063415553

`filter[A023883(n+1), A135528(#)]`
-/

namespace A175678.P2954798063415553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A135528 (f1 j).toNat = 1) n)

end

end A175678.P2954798063415553

/-! ## A175678.P9512025928412513691

`filter[A004275(n+1), A245656(#)]`
-/

namespace A175678.P9512025928412513691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A175678.P9512025928412513691

/-!
# A175679: Numbers m such that arithmetic mean Ad(m) of divisors of m and arithmetic mean Ak(m) of numbers 1 <= k <= m are both integer.

The programs for A175679, there is no canonical definition to state claims against.
-/

/-! ## A175679.P7848878237996040084

`filter[1+n*2, A057021(#)]`
-/

namespace A175679.P7848878237996040084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n * 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A057021 (f1 j) = 1) n)

end

end A175679.P7848878237996040084

/-! ## A175679.P16711936851485131998

`filter[2*n+1, A176801(#)]`
-/

namespace A175679.P16711936851485131998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A176801 (f1 j) = 1) n)

end

end A175679.P16711936851485131998

/-! ## A175679.P10871133750392447267

`filter[2*n+1, A245656(#)]`
-/

namespace A175679.P10871133750392447267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j) = 1) n)

end

end A175679.P10871133750392447267

/-! ## A175679.P8800453972640244310

`filter[A003601(n+1), #%2]`
-/

namespace A175679.P8800453972640244310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A175679.P8800453972640244310

/-! ## A175679.P7378492169102756423

`eq[n%2, A057021(or(1, n))]`
-/

namespace A175679.P7378492169102756423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057021 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A175679.P7378492169102756423

/-! ## A175679.P9226919103567437873

`eq[gcd(2, n), A245656(or(1, n))]`
-/

namespace A175679.P9226919103567437873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245656 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A175679.P9226919103567437873

/-! ## A175679.P2097887896386701367

`comp[∪[2*n, A049642(n+1)]]`
-/

namespace A175679.P2097887896386701367
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049642 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A175679.P2097887896386701367

/-! ## A175679.P16025912110432457792

`∩[2*n+1, A046839(n+1)]`
-/

namespace A175679.P16025912110432457792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046839 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175679.P16025912110432457792

/-! ## A175679.P9103640782708128229

`eq[(-1)^n, A057021(n+1)]+1`
-/

namespace A175679.P9103640782708128229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057021 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A175679.P9103640782708128229

/-! ## A175679.P18283289910228825020

`eq[(-1)^n, A176801(n+1)]+1`
-/

namespace A175679.P18283289910228825020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176801 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A175679.P18283289910228825020

/-!
# A175680: Semiprimes that are not Chen semiprimes A175634.

The programs for A175680, there is no canonical definition to state claims against.
-/

/-! ## A175680.P2233053073111719041

`lt[exp(A105700(n+4)), A105700(n)]`
-/

namespace A175680.P2233053073111719041
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (A105700 (n + 4) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A175680.P2233053073111719041

/-! ## A175680.P2291999350351683740

`A175735(n+1)+A175634(n+1)`
-/

namespace A175680.P2291999350351683740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175735 (n + 1) + A175634 (n + 1)

end

end A175680.P2291999350351683740

/-! ## A175680.P16243928789787649156

`∩[lt[3, A222084(n+4)], A001358(n+1)]`
-/

namespace A175680.P16243928789787649156
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222084 (n + 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A175680.P16243928789787649156

/-! ## A175680.P13775683496102529711

`∩[lt[2, A050379(n+4)], A186621(n+1)+1]`
-/

namespace A175680.P13775683496102529711
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050379 (n + 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186621 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A175680.P13775683496102529711

/-! ## A175680.P18072330417150467645

`eq[A105700(n+4)+A040000(n), A105700(n)]`
-/

namespace A175680.P18072330417150467645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 (n + 4) + A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A175680.P18072330417150467645

/-! ## A175680.P10423833817768448057

`lt[A105700(n+4)+A000035(n), A105700(n)]`
-/

namespace A175680.P10423833817768448057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 (n + 4) + A000035 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A175680.P10423833817768448057

/-! ## A175680.P11211687974673286760

`lt[A016815(n)^A105700(n+4), A105700(n)]`
-/

namespace A175680.P11211687974673286760
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016815 n : ℚ) ^ (A105700 (n + 4) : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A175680.P11211687974673286760

/-! ## A175680.P9004437399556669643

`lt[A006881(n+1)^A105700(n+4), A105700(n)]`
-/

namespace A175680.P9004437399556669643
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006881 (n + 1) : ℚ) ^ (A105700 (n + 4) : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A175680.P9004437399556669643

/-! ## A175680.P11653641924423830003

`lt[A070006(n+1)^A105700(n+4), A105700(n)]`
-/

namespace A175680.P11653641924423830003
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070006 (n + 1) : ℚ) ^ (A105700 (n + 4) : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A175680.P11653641924423830003

/-!
# A175681: The sum of maximal run and minimal run lengths in binary representation of n.

The programs for A175681, the canonical program `A175681.P8833139429948162726` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175681 has offset 1).

The definition of A175681 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A043276, A175597, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A175681.P8833139429948162726

`A043276(n+1)+A175597(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A175681

/-- `A043276(n+1)+A175597(n+1)` -/
def P8833139429948162726.Spec : Prop :=
  ∀ n, P8833139429948162726.a n = A175681 (n + 1)

theorem P8833139429948162726.correct : P8833139429948162726.Spec := by
  intro n
  simp only [A175681, Nat.add_sub_cancel]

end A175681

/-! ## A175681.P18144862250476632280

`A175597(n+1)+A175599(n+1)+A175597(n+1)`
-/

namespace A175681.P18144862250476632280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175597 (n + 1) + (A175599 (n + 1) + A175597 (n + 1))

end

end A175681.P18144862250476632280

namespace A175681

/-- `A175597(n+1)+A175599(n+1)+A175597(n+1)` -/
def P18144862250476632280.Spec : Prop :=
  ∀ n, P18144862250476632280.a n = A175681 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18144862250476632280.correct : P18144862250476632280.Spec := by
  intro n
  simp only [A175681, Nat.add_sub_cancel, A175681.P18144862250476632280.a, A175681.P8833139429948162726.a, A043276, A043276.P1642899858786712398.a, A175597, A175597.P15187906800499114256.a, A175599, A175599.P15103203248488645960.a, A035928, A035928.P1929867611185398910.a, A087117, A087117.P16590069521577039516.a, A144790, A144790.P15607644562133245083.a, A341915, A341915.P17925517424698579369.a, A007814, A007814.P13537437864234730737.a, A025480, A025480.P15873863116418380882.a, A036044, A036044.P16648927426293672306.a, A051904, A051904.P3503880915053639126.f1, A051904.P3503880915053639126.a, A062383, A062383.P4595411753464333460.a, A080542, A080542.P9634742044237708567.a, A278222, A278222.P17984582888025768899.a, A001511, A001511.P17146462531039486101.a, A004526, A004526.P10084182425416171735.a, A006068, A006068.P433290056721054414.a, A006519, A006519.P10435570611646570274.a, A028310, A028310.P18130301328277559831.a, A035327, A035327.P258997810375859489.a, A038572, A038572.P6039021529582153667.a, A055945, A055945.P5963763732554067333.a, A278219, A278219.P3825217007817809804.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175681

/-! ## A175681.P463937104903780789

`A043276(n+1)+A043276(n+1)-A175599(n+1)`
-/

namespace A175681.P463937104903780789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043276 (n + 1) + (A043276 (n + 1) - A175599 (n + 1))

end

end A175681.P463937104903780789

namespace A175681

/-- `A043276(n+1)+A043276(n+1)-A175599(n+1)` -/
def P463937104903780789.Spec : Prop :=
  ∀ n, P463937104903780789.a n = A175681 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P463937104903780789.correct : P463937104903780789.Spec := by
  intro n
  simp only [A175681, Nat.add_sub_cancel, A175681.P463937104903780789.a, A175681.P8833139429948162726.a, A043276, A043276.P1642899858786712398.a, A175597, A175597.P15187906800499114256.a, A175599, A175599.P15103203248488645960.a, A035928, A035928.P1929867611185398910.a, A087117, A087117.P16590069521577039516.a, A144790, A144790.P15607644562133245083.a, A341915, A341915.P17925517424698579369.a, A007814, A007814.P13537437864234730737.a, A025480, A025480.P15873863116418380882.a, A036044, A036044.P16648927426293672306.a, A051904, A051904.P3503880915053639126.f1, A051904.P3503880915053639126.a, A062383, A062383.P4595411753464333460.a, A080542, A080542.P9634742044237708567.a, A278222, A278222.P17984582888025768899.a, A001511, A001511.P17146462531039486101.a, A004526, A004526.P10084182425416171735.a, A006068, A006068.P433290056721054414.a, A006519, A006519.P10435570611646570274.a, A028310, A028310.P18130301328277559831.a, A035327, A035327.P258997810375859489.a, A038572, A038572.P6039021529582153667.a, A055945, A055945.P5963763732554067333.a, A278219, A278219.P3825217007817809804.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A175681

/-! ## A175681.P17951209608538367491

`A043276(n+1)+A175665(n+1)/A043276(n+1)`
-/

namespace A175681.P17951209608538367491
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A043276 (n + 1) : ℚ) + (A175665 (n + 1) : ℚ) / (A043276 (n + 1) : ℚ)

end

end A175681.P17951209608538367491

namespace A175681

/-- `A043276(n+1)+A175665(n+1)/A043276(n+1)` -/
def P17951209608538367491.Spec : Prop :=
  ∀ n, P17951209608538367491.a n = (A175681 (n + 1) : ℚ)

end A175681

/-! ## A175681.P13218884210390562051

`A175597(n+1)+A175665(n+1)/A175597(n+1)`
-/

namespace A175681.P13218884210390562051
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175597 (n + 1) : ℚ) + (A175665 (n + 1) : ℚ) / (A175597 (n + 1) : ℚ)

end

end A175681.P13218884210390562051

namespace A175681

/-- `A175597(n+1)+A175665(n+1)/A175597(n+1)` -/
def P13218884210390562051.Spec : Prop :=
  ∀ n, P13218884210390562051.a n = (A175681 (n + 1) : ℚ)

end A175681

/-! ## A175681.P5682567766280695699

`A175597(n+1)+A087117(A320261(n+1)-A320263(n+1))`
-/

namespace A175681.P5682567766280695699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175597 (n + 1) + A087117 (A320261 (n + 1) - A320263 (n + 1)).toNat

end

end A175681.P5682567766280695699

namespace A175681

/-- `A175597(n+1)+A087117(A320261(n+1)-A320263(n+1))` -/
def P5682567766280695699.Spec : Prop :=
  ∀ n, P5682567766280695699.a n = A175681 (n + 1)

end A175681

/-! ## A175681.P16991513891561576601

`A175597(n+1)+A038374(A035928(n+1))`
-/

namespace A175681.P16991513891561576601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175597 (n + 1) + A038374 (A035928 (n + 1)).toNat

end

end A175681.P16991513891561576601

namespace A175681

/-- `A175597(n+1)+A038374(A035928(n+1))` -/
def P16991513891561576601.Spec : Prop :=
  ∀ n, P16991513891561576601.a n = A175681 (n + 1)

end A175681

/-! ## A175681.P8976016899295737697

`A175597(n+1)+A038374(A253608(n+1))`
-/

namespace A175681.P8976016899295737697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175597 (n + 1) + A038374 (A253608 (n + 1)).toNat

end

end A175681.P8976016899295737697

namespace A175681

/-- `A175597(n+1)+A038374(A253608(n+1))` -/
def P8976016899295737697.Spec : Prop :=
  ∀ n, P8976016899295737697.a n = A175681 (n + 1)

end A175681

/-! ## A175681.P11513833045371451260

`A330036(A035928(n+1))-A175599(n+1)`
-/

namespace A175681.P11513833045371451260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330036 (A035928 (n + 1)).toNat - A175599 (n + 1)

end

end A175681.P11513833045371451260

namespace A175681

/-- `A330036(A035928(n+1))-A175599(n+1)` -/
def P11513833045371451260.Spec : Prop :=
  ∀ n, P11513833045371451260.a n = A175681 (n + 1)

end A175681

/-! ## A175681.P17613985862124343704

`A144790(A035928(n+1))+A038374(A253608(n+1))`
-/

namespace A175681.P17613985862124343704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144790 (A035928 (n + 1)).toNat + A038374 (A253608 (n + 1)).toNat

end

end A175681.P17613985862124343704

namespace A175681

/-- `A144790(A035928(n+1))+A038374(A253608(n+1))` -/
def P17613985862124343704.Spec : Prop :=
  ∀ n, P17613985862124343704.a n = A175681 (n + 1)

end A175681

/-!
# A175682: Maximal run length of positive primes of the form ..., n-2*3*5, n-2*3, n-2, n, n+2, n+2*3, n+2*3*5, ...

The programs for A175682, there is no canonical definition to state claims against.
-/

/-! ## A175682.P7294393923683563657

`Δ[A230980(n)]*A332888(A277709(n+1))`
-/

namespace A175682.P7294393923683563657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A332888 (A277709 (n + 1)).toNat

end

end A175682.P7294393923683563657

/-! ## A175682.P1047950797615049986

`A010051(n+1)*A332888(A277709(n+1))`
-/

namespace A175682.P1047950797615049986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1) * A332888 (A277709 (n + 1)).toNat

end

end A175682.P1047950797615049986

/-! ## A175682.P13152770857727751061

`A210435(A112040(n+1))%A089026(n+1)`
-/

namespace A175682.P13152770857727751061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A210435 (A112040 (n + 1)).toNat) (A089026 (n + 1))

end

end A175682.P13152770857727751061

/-! ## A175682.P15070881511933630929

`A332888(A277709(n+1))%A089026(n+1)`
-/

namespace A175682.P15070881511933630929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A332888 (A277709 (n + 1)).toNat) (A089026 (n + 1))

end

end A175682.P15070881511933630929

/-! ## A175682.P11433044049015452444

`char[A008578(n+2)-1]*A332888(A277709(n+1))`
-/

namespace A175682.P11433044049015452444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A332888 (A277709 (n + 1)).toNat

end

end A175682.P11433044049015452444

/-!
# A175683: Numbers n such that 30n-13, 30n-11, 30n-1, 30n+1, 30n+11, 30n+13 are all prime.

The programs for A175683, there is no canonical definition to state claims against.
-/

/-! ## A175683.P14935597569065447235

`ceil(A253624(2+n)/30)`
-/

namespace A175683.P14935597569065447235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A253624 (2 + n) : ℚ) / 30⌉

end

end A175683.P14935597569065447235

/-! ## A175683.P3066899177973660948

`round(A253624(n+2)/30)`
-/

namespace A175683.P3066899177973660948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A253624 (n + 2) : ℚ) / 30)

end

end A175683.P3066899177973660948

/-!
# A175684: a(0)=11, then a(n) is the smallest prime p not already used such that (first two digits of p) = (last two digits of a(n-1)).

The programs for A175684, there is no canonical definition to state claims against.
-/

/-! ## A175684.P5518737988148222916

`A381130(A292125(n+1))`
-/

namespace A175684.P5518737988148222916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381130 (A292125 (n + 1)).toNat

end

end A175684.P5518737988148222916

/-! ## A175684.P17015240146978928754

`A381130(n+1)%A074978(n+5)`
-/

namespace A175684.P17015240146978928754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A381130 (n + 1)) (A074978 (n + 5))

end

end A175684.P17015240146978928754

/-!
# A175685: Array a(n,m) = Sum_{j=floor((n-1)/2)-m..floor(n-1)/2} binomial(n-j-1,j) read by antidiagonals.

The programs for A175685, there is no canonical definition to state claims against.
-/

/-! ## A175685.P11488712690337915561

`A164002(A133713(n+3))`
-/

namespace A175685.P11488712690337915561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164002 (A133713 (n + 3)).toNat

end

end A175685.P11488712690337915561

/-! ## A175685.P2874965764368623289

`A055642(A044950(n+1)*A393390(n+1))`
-/

namespace A175685.P2874965764368623289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A044950 (n + 1) * A393390 (n + 1)).toNat

end

end A175685.P2874965764368623289

/-! ## A175685.P767467717902749259

`gcd(A055642(A222005(n+1)), A066121(n+1))`
-/

namespace A175685.P767467717902749259
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A055642 (A222005 (n + 1)).toNat) (A066121 (n + 1))

end

end A175685.P767467717902749259

/-! ## A175685.P16474152897319206497

`A008284(lt[A051308(n+2), A186110(n+1)])`
-/

namespace A175685.P16474152897319206497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051308 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186110 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008284 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A175685.P16474152897319206497

/-! ## A175685.P11333802696680780247

`A044947(A105623(n))`
-/

namespace A175685.P11333802696680780247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044947 (A105623 n).toNat

end

end A175685.P11333802696680780247

/-!
# A175686: a(n) = binomial(n-j-1,j) + binomial(n-j,j-1) with j= floor((n-1)/2).

The programs for A175686, the canonical program `A175686.P16920548616251606721` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A175686 has offset 0).

The definition of A175686 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A175686.P12934969288185310529

`ogf((x+x^2-2x^3-x^4+2x^5+x^6-x^7)/(1-4x^2+6x^4-4x^6+x^8))`
-/

namespace A175686.P12934969288185310529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, -2, -1, 2, 1, -1] [1, 0, -4, 0, 6, 0, -4, 0, 1] n

end

end A175686.P12934969288185310529

namespace A175686

/-- `ogf((x+x^2-2x^3-x^4+2x^5+x^6-x^7)/(1-4x^2+6x^4-4x^6+x^8))` -/
def P12934969288185310529.Spec : Prop :=
  ∀ n, P12934969288185310529.a n = A175686 n

/-- Found by the tactic `generating_function`. -/
theorem P12934969288185310529.correct : P12934969288185310529.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A175686, Nat.add_sub_cancel, A175686.P12934969288185310529.a, A175686.P16920548616251606721.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A175686

/-! ## A175686.P16920548616251606721

`4*a(n-2)-6*a(n-4)+4*a(n-6)-a(n-8)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=2, a(4)=3, a(5)=4, a(6)=7, a(7)=7`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A175686

/-- `4*a(n-2)-6*a(n-4)+4*a(n-6)-a(n-8)` -/
def P16920548616251606721.Spec : Prop :=
  ∀ n, P16920548616251606721.a n = A175686 n

theorem P16920548616251606721.correct : P16920548616251606721.Spec := by
  intro n
  simp only [A175686]

end A175686

/-! ## A175686.P15514391581677875259

`A055803(n+4)-a(n-1)` with `a(0)=0`
-/

namespace A175686.P15514391581677875259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A055803 (n + 4) - a (n - 1)

end

end A175686.P15514391581677875259

namespace A175686

/-- `A055803(n+4)-a(n-1)` -/
def P15514391581677875259.Spec : Prop :=
  ∀ n, P15514391581677875259.a n = A175686 n

end A175686

/-! ## A175686.P6522674714667018502

`Δ[A055804(n+5)]`
-/

namespace A175686.P6522674714667018502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055804 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175686.P6522674714667018502

namespace A175686

/-- `Δ[A055804(n+5)]` -/
def P6522674714667018502.Spec : Prop :=
  ∀ n, P6522674714667018502.a n = A175686 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6522674714667018502.correct : P6522674714667018502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175686] [A175686.P6522674714667018502.f1, A175686.P6522674714667018502.a, A175686.P16920548616251606721.a] [A055804, A055804.P6044844288458468299.a]

end A175686

/-! ## A175686.P14515030327292329991

`A055804(n+6)-A055804(n+5)`
-/

namespace A175686.P14515030327292329991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055804 (n + 6) - A055804 (n + 5)

end

end A175686.P14515030327292329991

namespace A175686

/-- `A055804(n+6)-A055804(n+5)` -/
def P14515030327292329991.Spec : Prop :=
  ∀ n, P14515030327292329991.a n = A175686 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14515030327292329991.correct : P14515030327292329991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A175686] [A175686.P14515030327292329991.a, A175686.P16920548616251606721.a] [A055804, A055804.P6044844288458468299.a]

end A175686

/-! ## A175686.P18332874867809298315

`A114092(A004275(n))-A000007(n)`
-/

namespace A175686.P18332874867809298315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114092 (A004275 n).toNat - A000007 n

end

end A175686.P18332874867809298315

namespace A175686

/-- `A114092(A004275(n))-A000007(n)` -/
def P18332874867809298315.Spec : Prop :=
  ∀ n, P18332874867809298315.a n = A175686 n

end A175686

/-! ## A175686.P4861033838292118190

`A114092(A004275(n))%A001753(n)`
-/

namespace A175686.P4861033838292118190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A114092 (A004275 n).toNat) (A001753 n)

end

end A175686.P4861033838292118190

namespace A175686

/-- `A114092(A004275(n))%A001753(n)` -/
def P4861033838292118190.Spec : Prop :=
  ∀ n, P4861033838292118190.a n = A175686 n

end A175686

/-! ## A175686.P678297284576399953

`A000035(A004273(n))*A114092(A004275(n))`
-/

namespace A175686.P678297284576399953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A004273 n).toNat * A114092 (A004275 n).toNat

end

end A175686.P678297284576399953

namespace A175686

/-- `A000035(A004273(n))*A114092(A004275(n))` -/
def P678297284576399953.Spec : Prop :=
  ∀ n, P678297284576399953.a n = A175686 n

end A175686

/-! ## A175686.P14191269671221756061

`A228074(A165157(n))`
-/

namespace A175686.P14191269671221756061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228074 (A165157 n).toNat

end

end A175686.P14191269671221756061

namespace A175686

/-- `A228074(A165157(n))` -/
def P14191269671221756061.Spec : Prop :=
  ∀ n, P14191269671221756061.a n = A175686 n

end A175686

/-! ## A175686.P7487965200592192577

`Δ[A055801(∑[n+6]+10)]`
-/

namespace A175686.P7487965200592192577
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055801 (∑ j ∈ Finset.range (n + 1), f2 j + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A175686.P7487965200592192577

namespace A175686

/-- `Δ[A055801(∑[n+6]+10)]` -/
def P7487965200592192577.Spec : Prop :=
  ∀ n, P7487965200592192577.a n = A175686 n

end A175686

/-!
# A175688: Numbers k with property that arithmetic mean of its digits is both an integer and one of the digits of k.

The programs for A175688, there is no canonical definition to state claims against.
-/

/-! ## A175688.P18334440876685155313

`∩[A178403(1+n), A061383(n)]`
-/

namespace A175688.P18334440876685155313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178403 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061383 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A175688.P18334440876685155313

/-! ## A175688.P17787939141089840419

`A144200(3*(n+1))+A002113(n+1)`
-/

namespace A175688.P17787939141089840419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144200 (3 * (n + 1)) + A002113 (n + 1)

end

end A175688.P17787939141089840419

/-! ## A175688.P3984334369678241892

`eq[A347689(n), A382056(A073053(n))]`
-/

namespace A175688.P3984334369678241892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347689 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382056 (A073053 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A175688.P3984334369678241892

/-! ## A175688.P811581557541223126

`eq[A347689(n), A382056(A171797(n))]`
-/

namespace A175688.P811581557541223126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347689 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382056 (A171797 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A175688.P811581557541223126

/-!
# A175689: a(n) is the smallest square that has n as a string immediately before the final digit, or 0 if no such number exists.

The programs for A175689, there is no canonical definition to state claims against.
-/

/-! ## A175689.P12338565429835357909

`A110304((4+n)²)`
-/

namespace A175689.P12338565429835357909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110304 ((4 + n) ^ 2)

end

end A175689.P12338565429835357909

/-!
# A175690: a(n) is the least number such that k = n*a(n) has sum of digits n and ends with the digit string n, or 0 if no such number exists.

The programs for A175690, there is no canonical definition to state claims against.
-/

/-! ## A175690.P4164838030155155133

`A187924(n+1)/A241909(A241909(n+1))`
-/

namespace A175690.P4164838030155155133
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187924 (n + 1) : ℚ) / (A241909 (A241909 (n + 1)).toNat : ℚ)

end

end A175690.P4164838030155155133

/-! ## A175690.P9774999845313647568

`A187924(n+1)/A000005(sqrt(A130279(n+1)))`
-/

namespace A175690.P9774999845313647568
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187924 (n + 1) : ℚ) / (A000005 (SequenceMachineLib.roundAway (Real.sqrt (A130279 (n + 1) : ℝ))).toNat : ℚ)

end

end A175690.P9774999845313647568

/-! ## A175690.P9297160043498622891

`A187924(n+1)/A000005(2^n)`
-/

namespace A175690.P9297160043498622891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187924 (n + 1) : ℚ) / (A000005 (2 ^ n) : ℚ)

end

end A175690.P9297160043498622891

/-! ## A175690.P6247684122872716689

`A187924(n+1)/A090996(A126646(n))`
-/

namespace A175690.P6247684122872716689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187924 (n + 1) : ℚ) / (A090996 (A126646 n).toNat : ℚ)

end

end A175690.P6247684122872716689

/-! ## A175690.P15854760870914196999

`A187924(n+1)/A292286(A003680(n+1))`
-/

namespace A175690.P15854760870914196999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187924 (n + 1) : ℚ) / (A292286 (A003680 (n + 1)).toNat : ℚ)

end

end A175690.P15854760870914196999

/-!
# A175699: a(n) = n ^ phi(n-1), phi(n) = A000010(n) = Euler totient function.

The programs for A175699, there is no canonical definition to state claims against.
-/

/-! ## A175699.P544279179131979181

`(1+n)^A390279(∑[n])`
-/

namespace A175699.P544279179131979181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) ^ (A390279 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A175699.P544279179131979181

/-! ## A175699.P16729892175416610712

`(n+1)^∑{d}[n, A007431(#)]`
-/

namespace A175699.P16729892175416610712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (∑ d ∈ Nat.divisors (f1 n), A007431 d : ℤ)

end

end A175699.P16729892175416610712

/-! ## A175699.P9619322460456374465

`(n+1)^A054526(∑[n+3])`
-/

namespace A175699.P9619322460456374465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A054526 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A175699.P9619322460456374465

/-! ## A175699.P1156686677476979757

`(n+1)^A000010(gcd(n, C(2, n)))`
-/

namespace A175699.P1156686677476979757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A000010 (Nat.gcd n (Nat.choose 2 n)) : ℤ)

end

end A175699.P1156686677476979757

/-! ## A175699.P5984011165466602700

`(n+1)^Δ[A005728(abs(1-n))]`
-/

namespace A175699.P5984011165466602700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 |1 - (n : ℤ)|.toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A175699.P5984011165466602700

/-! ## A175699.P8600089366973463802

`(n+1)^A000010(ceil(abs(γ-n)))`
-/

namespace A175699.P8600089366973463802
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A000010 ⌈|Real.eulerMascheroniConstant - (n : ℝ)|⌉.toNat : ℤ)

end

end A175699.P8600089366973463802

/-! ## A175699.P7911966634299646484

`(n+1)^A059380(A179865(n+1))`
-/

namespace A175699.P7911966634299646484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A059380 (A179865 (n + 1)).toNat : ℤ)

end

end A175699.P7911966634299646484

/-! ## A175699.P3104311793830099915

`(n+1)^A324104(A005940(n+1))`
-/

namespace A175699.P3104311793830099915
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A324104 (A005940 (n + 1)).toNat : ℤ)

end

end A175699.P3104311793830099915

