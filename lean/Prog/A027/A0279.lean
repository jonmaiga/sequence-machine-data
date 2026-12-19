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
import Seq.B000.C025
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
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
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
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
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
import Seq.Opaque.C013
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
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A027901: Divisors of 10^9 + 1.

The programs for A027901, there is no canonical definition to state claims against.
-/

/-! ## A027901.P9248215282743611706

`∩[A043292(n+1), A113522(n+1)]`
-/

namespace A027901.P9248215282743611706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043292 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113522 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027901.P9248215282743611706

/-! ## A027901.P11588484835083102062

`∩[A087008(n+1), A292315(n+1)]`
-/

namespace A027901.P11588484835083102062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087008 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A027901.P11588484835083102062

/-! ## A027901.P6027107038061549598

`record[gcd(A158548(3*n), A158552(n+1))]`
-/

namespace A027901.P6027107038061549598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A158548 (3 * n)) (A158552 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027901.P6027107038061549598

/-! ## A027901.P16758579058507568811

`∪[11*A133029(n+1), A133029(n+1)]`
-/

namespace A027901.P16758579058507568811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A133029 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A027901.P16758579058507568811

/-! ## A027901.P1163632217967978691

`∪[A018768(A087008(n+1)), A133029(n+1)]`
-/

namespace A027901.P1163632217967978691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018768 (A087008 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A027901.P1163632217967978691

/-!
# A027902: Divisors of 3^24 - 1.

The programs for A027902, there is no canonical definition to state claims against.
-/

/-! ## A027902.P12141572757792547775

`eq[A192006(n), A327804(2*n)]`
-/

namespace A027902.P12141572757792547775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192006 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327804 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A027902.P12141572757792547775

/-! ## A027902.P18130669278137764367

`record[A060789(2*(n+1))/A003523(A366779(n+1))]`
-/

namespace A027902.P18130669278137764367
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060789 (2 * (n + 1)) : ℚ) / (A003523 (A366779 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027902.P18130669278137764367

/-! ## A027902.P12012238785078168121

`record[gcd(n+1, A162668(A139272(n)))]`
-/

namespace A027902.P12012238785078168121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A162668 (A139272 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027902.P12012238785078168121

/-! ## A027902.P9113478788890491581

`eq[A011655(n), A106602(A232989(n))]`
-/

namespace A027902.P9113478788890491581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106602 (A232989 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A027902.P9113478788890491581

/-! ## A027902.P13149700002462797722

`lt[A343380(n), n%3/2]`
-/

namespace A027902.P13149700002462797722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343380 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n % 3 : ℕ) : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A027902.P13149700002462797722

/-!
# A027903: a(n) = n*(n + 1)*(3*n + 1).

The programs for A027903, the canonical program `A027903.P4209147286881915011` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027903 has offset 0).

The definition of A027903 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n+1)*(3*n+1)` (program `A027903.P4209147286881915011`, by `A027903.P4209147286881915011.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A027903.P12891804631562963412

`ogf((8x+10x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A027903.P12891804631562963412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 10] [1, -4, 6, -4, 1] n

end

end A027903.P12891804631562963412

namespace A027903

/-- `ogf((8x+10x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P12891804631562963412.Spec : Prop :=
  ∀ n, P12891804631562963412.a n = A027903 n

/-- Found by the tactic `generating_function`. -/
theorem P12891804631562963412.correct : P12891804631562963412.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027903, Nat.add_sub_cancel, A027903.P12891804631562963412.a, A027903.P4209147286881915011.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A027903

/-! ## A027903.P4209147286881915011

`n*(n+1)*(3*n+1)`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027903

/-- `n*(n+1)*(3*n+1)` -/
def P4209147286881915011.Spec : Prop :=
  ∀ n, (P4209147286881915011.a n : ℤ) = A027903 n

theorem P4209147286881915011.correct : P4209147286881915011.Spec := by
  intro n
  simp only [A027903]

end A027903

/-! ## A027903.P4680344566321004058

`A117642(n)+A016742(n)+n`
-/

namespace A027903.P4680344566321004058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117642 n + A016742 n + (n : ℤ)

end

end A027903.P4680344566321004058

namespace A027903

/-- `A117642(n)+A016742(n)+n` -/
def P4680344566321004058.Spec : Prop :=
  ∀ n, P4680344566321004058.a n = A027903 n

/-- Found by the tactic `unfold_references`. -/
theorem P4680344566321004058.correct : P4680344566321004058.Spec := by
  intro n
  simp only [A027903, Nat.add_sub_cancel, A027903.P4680344566321004058.a, A027903.P4209147286881915011.a, A016742, A016742.P17821809754172938154.a, A117642, A117642.P2206942344561243653.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A027903

/-! ## A027903.P5344620047854816847

`lcm(∑[6*n+1], n)`
-/

namespace A027903.P5344620047854816847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (∑ j ∈ Finset.range (n + 1), f1 j) n

end

end A027903.P5344620047854816847

namespace A027903

/-- `lcm(∑[6*n+1], n)` -/
def P5344620047854816847.Spec : Prop :=
  ∀ n, (P5344620047854816847.a n : ℤ) = A027903 n

end A027903

/-! ## A027903.P2903574323848133754

`∑[or(1, 6*n)]*n`
-/

namespace A027903.P2903574323848133754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (6 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * n

end

end A027903.P2903574323848133754

namespace A027903

/-- `∑[or(1, 6*n)]*n` -/
def P2903574323848133754.Spec : Prop :=
  ∀ n, (P2903574323848133754.a n : ℤ) = A027903 n

end A027903

/-! ## A027903.P17640463599743716865

`2*∑[C(9*n, 2)/9]`
-/

namespace A027903.P17640463599743716865
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (9 * n) 2 : ℚ) / 9

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027903.P17640463599743716865

namespace A027903

/-- `2*∑[C(9*n, 2)/9]` -/
def P17640463599743716865.Spec : Prop :=
  ∀ n, P17640463599743716865.a n = (A027903 n : ℚ)

end A027903

/-! ## A027903.P2299412068441398359

`∑[∑[a(n-1)+18]]` with `a(0)=0, a(1)=8`
-/

namespace A027903.P2299412068441398359
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 8] fun n f2 =>
  f2 (n - 1) + 18

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027903.P2299412068441398359

namespace A027903

/-- `∑[∑[a(n-1)+18]]` -/
def P2299412068441398359.Spec : Prop :=
  ∀ n, (P2299412068441398359.a n : ℤ) = A027903 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2299412068441398359.correct : P2299412068441398359.Spec := by
  sequence_tactic Tactics.keepers_merged [A027903] [A027903.P2299412068441398359.f2, A027903.P2299412068441398359.f1, A027903.P2299412068441398359.a, A027903.P4209147286881915011.a] []

end A027903

/-! ## A027903.P8818674459620474471

`n*∑[xor(1, 3*2*n)]`
-/

namespace A027903.P8818674459620474471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (3 * (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027903.P8818674459620474471

namespace A027903

/-- `n*∑[xor(1, 3*2*n)]` -/
def P8818674459620474471.Spec : Prop :=
  ∀ n, (P8818674459620474471.a n : ℤ) = A027903 n

end A027903

/-! ## A027903.P13340600495920525422

`(3*n)²-(n-a(n-1))` with `a(0)=0`
-/

namespace A027903.P13340600495920525422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((3 * n) ^ 2 : ℤ) - ((n : ℤ) - a (n - 1))

end

end A027903.P13340600495920525422

namespace A027903

/-- `(3*n)²-(n-a(n-1))` -/
def P13340600495920525422.Spec : Prop :=
  ∀ n, P13340600495920525422.a n = A027903 n

/-- Found by the tactic `induction_first_order`. -/
theorem P13340600495920525422.correct : P13340600495920525422.Spec := by
  intro n
  induction n with
  | zero => simp [A027903, A027903.P13340600495920525422.a, A027903.P4209147286881915011.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A027903, Nat.add_sub_cancel, A027903.P13340600495920525422.a, A027903.P4209147286881915011.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A027903

/-! ## A027903.P12709843909828973683

`∑[2*A022266(n)]`
-/

namespace A027903.P12709843909828973683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022266 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027903.P12709843909828973683

namespace A027903

/-- `∑[2*A022266(n)]` -/
def P12709843909828973683.Spec : Prop :=
  ∀ n, P12709843909828973683.a n = A027903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12709843909828973683.correct : P12709843909828973683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027903] [A027903.P12709843909828973683.f1, A027903.P12709843909828973683.a, A027903.P4209147286881915011.a] [A022266, A022266.P7379945511447748601.a]

end A027903

/-! ## A027903.P10969498750226166950

`A249354(n)+n²`
-/

namespace A027903.P10969498750226166950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249354 n + (n ^ 2 : ℤ)

end

end A027903.P10969498750226166950

namespace A027903

/-- `A249354(n)+n²` -/
def P10969498750226166950.Spec : Prop :=
  ∀ n, P10969498750226166950.a n = A027903 n

/-- Found by the tactic `unfold_references`. -/
theorem P10969498750226166950.correct : P10969498750226166950.Spec := by
  intro n
  simp only [A027903, Nat.add_sub_cancel, A027903.P10969498750226166950.a, A027903.P4209147286881915011.a, A249354, A249354.P14794765986060037338.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A027903

/-! ## A027903.P2164043199435514944

`∑[A013656(n)+n]`
-/

namespace A027903.P2164043199435514944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013656 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027903.P2164043199435514944

namespace A027903

/-- `∑[A013656(n)+n]` -/
def P2164043199435514944.Spec : Prop :=
  ∀ n, P2164043199435514944.a n = A027903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2164043199435514944.correct : P2164043199435514944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027903] [A027903.P2164043199435514944.f1, A027903.P2164043199435514944.a, A027903.P4209147286881915011.a] [A013656, A013656.P11559324039876728310.a]

end A027903

/-! ## A027903.P12834803261642947829

`∑[A016766(n)-n]`
-/

namespace A027903.P12834803261642947829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016766 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027903.P12834803261642947829

namespace A027903

/-- `∑[A016766(n)-n]` -/
def P12834803261642947829.Spec : Prop :=
  ∀ n, P12834803261642947829.a n = A027903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12834803261642947829.correct : P12834803261642947829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027903] [A027903.P12834803261642947829.f1, A027903.P12834803261642947829.a, A027903.P4209147286881915011.a] [A016766, A016766.P3834823630241441293.a]

end A027903

/-! ## A027903.P15951181266713002586

`A220443(n)-∑[n]`
-/

namespace A027903.P15951181266713002586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220443 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A027903.P15951181266713002586

namespace A027903

/-- `A220443(n)-∑[n]` -/
def P15951181266713002586.Spec : Prop :=
  ∀ n, P15951181266713002586.a n = A027903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15951181266713002586.correct : P15951181266713002586.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027903] [A027903.P15951181266713002586.f1, A027903.P15951181266713002586.a, A027903.P4209147286881915011.a] [A220443, A220443.P13166015038943470805.a]

end A027903

/-! ## A027903.P5002163528648369519

`A084367(n)-n^3`
-/

namespace A027903.P5002163528648369519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084367 n - (n ^ 3 : ℤ)

end

end A027903.P5002163528648369519

namespace A027903

/-- `A084367(n)-n^3` -/
def P5002163528648369519.Spec : Prop :=
  ∀ n, P5002163528648369519.a n = A027903 n

/-- Found by the tactic `unfold_references`. -/
theorem P5002163528648369519.correct : P5002163528648369519.Spec := by
  intro n
  simp only [A027903, Nat.add_sub_cancel, A027903.P5002163528648369519.a, A027903.P4209147286881915011.a, A084367, A084367.P17760541641912809913.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A027903

/-! ## A027903.P16996578602699500909

`∑[A139274(n)+n²]`
-/

namespace A027903.P16996578602699500909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139274 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027903.P16996578602699500909

namespace A027903

/-- `∑[A139274(n)+n²]` -/
def P16996578602699500909.Spec : Prop :=
  ∀ n, P16996578602699500909.a n = A027903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16996578602699500909.correct : P16996578602699500909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027903] [A027903.P16996578602699500909.f1, A027903.P16996578602699500909.a, A027903.P4209147286881915011.a] [A139274, A139274.P5572148062200826074.a]

end A027903

/-! ## A027903.P16368652171610324016

`∑[A008585(n)²-n]`
-/

namespace A027903.P16368652171610324016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 n ^ 2 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027903.P16368652171610324016

namespace A027903

/-- `∑[A008585(n)²-n]` -/
def P16368652171610324016.Spec : Prop :=
  ∀ n, P16368652171610324016.a n = A027903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16368652171610324016.correct : P16368652171610324016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027903] [A027903.P16368652171610324016.f1, A027903.P16368652171610324016.a, A027903.P4209147286881915011.a] [A008585, A008585.P13732812384316341435.a]

end A027903

/-! ## A027903.P17498321908755681193

`n*A100176(n+1)/(n+1)`
-/

namespace A027903.P17498321908755681193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A100176 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A027903.P17498321908755681193

namespace A027903

/-- `n*A100176(n+1)/(n+1)` -/
def P17498321908755681193.Spec : Prop :=
  ∀ n, P17498321908755681193.a n = (A027903 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17498321908755681193.correct : P17498321908755681193.Spec := by
  intro n
  simp only [A027903, Nat.add_sub_cancel, A027903.P17498321908755681193.a, A027903.P4209147286881915011.a, A100176, A100176.P16581623128881660207.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A027903

/-! ## A027903.P11707243736083223260

`A022271(n)+A005945(n)`
-/

namespace A027903.P11707243736083223260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022271 n + A005945 n

end

end A027903.P11707243736083223260

namespace A027903

/-- `A022271(n)+A005945(n)` -/
def P11707243736083223260.Spec : Prop :=
  ∀ n, P11707243736083223260.a n = A027903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11707243736083223260.correct : P11707243736083223260.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027903] [A027903.P11707243736083223260.a, A027903.P4209147286881915011.a] [A005945, A005945.P457557800414493776.a, A022271, A022271.P11082766484875666443.a]

end A027903

/-! ## A027903.P757497983277829409

`A050409(n)+A016061(n)`
-/

namespace A027903.P757497983277829409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050409 n + A016061 n

end

end A027903.P757497983277829409

namespace A027903

/-- `A050409(n)+A016061(n)` -/
def P757497983277829409.Spec : Prop :=
  ∀ n, P757497983277829409.a n = A027903 n

end A027903

/-!
# A027906: Expansion of Product_{m>=1} (1+q^m)^(4*m).

The programs for A027906, there is no canonical definition to state claims against.
-/

/-! ## A027906.P7912850149594751113

`∑{#}[n, A026011(#)*A026011(n-#)]`
-/

namespace A027906.P7912850149594751113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A026011 k * A026011 (n - k)

end

end A027906.P7912850149594751113

/-! ## A027906.P16650051202338335320

`A277938(∑[n+5]+5)`
-/

namespace A027906.P16650051202338335320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277938 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A027906.P16650051202338335320

/-! ## A027906.P16399555085467328501

`record[A277938(A052905(n))]`
-/

namespace A027906.P16399555085467328501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277938 (A052905 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027906.P16399555085467328501

/-! ## A027906.P6062130549846089970

`record[A277938(A055999(n)+1)]`
-/

namespace A027906.P6062130549846089970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277938 (A055999 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027906.P6062130549846089970

/-! ## A027906.P13563494322973920687

`record[A277938(abs(A046691(n))-1)]`
-/

namespace A027906.P13563494322973920687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277938 (|A046691 n| - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027906.P13563494322973920687

/-! ## A027906.P11579691424114305784

`record[A277938(A046691(n+1)-1)]`
-/

namespace A027906.P11579691424114305784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277938 (A046691 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027906.P11579691424114305784

/-! ## A027906.P11588164291710546149

`record[A277938(A027379(n+1)-2)]`
-/

namespace A027906.P11588164291710546149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277938 (A027379 (n + 1) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027906.P11588164291710546149

/-! ## A027906.P17262466250727116529

`record[A277938(A055998(n+1)-2)]`
-/

namespace A027906.P17262466250727116529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277938 (A055998 (n + 1) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027906.P17262466250727116529

/-! ## A027906.P3121159429592346649

`record[A277938(A034856(n+2)-3)]`
-/

namespace A027906.P3121159429592346649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277938 (A034856 (n + 2) - 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027906.P3121159429592346649

/-! ## A027906.P8497923210858033160

`record[A277938(A165157(2*n+1)+n)]`
-/

namespace A027906.P8497923210858033160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277938 (A165157 (2 * n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027906.P8497923210858033160

/-! ## A027906.P5603636012103530177

`A277938(eq[4, A025581(n)])%A042864(n)`
-/

namespace A027906.P5603636012103530177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A277938 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) (A042864 n)

end

end A027906.P5603636012103530177

/-! ## A027906.P12499346897568247526

`A277938(eq[4, A025581(n)])^A019428(2*n)`
-/

namespace A027906.P12499346897568247526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277938 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) ^ (A019428 (2 * n) : ℤ)

end

end A027906.P12499346897568247526

/-!
# A027907: Triangle of trinomial coefficients T(n,k) (n >= 0, 0 <= k <= 2*n), read by rows: n-th row is obtained by expanding (1 + x + x^2)^n.

The programs for A027907, the canonical program `A027907.P16049525766680264518` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027907 has offset 0).

The definition of A027907 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027907.P16049525766680264518

`A169623(A161983(n))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027907

/-- `A169623(A161983(n))` -/
def P16049525766680264518.Spec : Prop :=
  ∀ n, P16049525766680264518.a n = A027907 n

theorem P16049525766680264518.correct : P16049525766680264518.Spec := by
  intro n
  simp only [A027907]

end A027907

/-! ## A027907.P7558447766836694521

`(A025564(n)+A025177(n))/2`
-/

namespace A027907.P7558447766836694521
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025564 n + A025177 n : ℚ) / 2

end

end A027907.P7558447766836694521

namespace A027907

/-- `(A025564(n)+A025177(n))/2` -/
def P7558447766836694521.Spec : Prop :=
  ∀ n, P7558447766836694521.a n = (A027907 n : ℚ)

end A027907

/-! ## A027907.P3862658956203960777

`A325678(A324960(n))`
-/

namespace A027907.P3862658956203960777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325678 (A324960 n).toNat

end

end A027907.P3862658956203960777

namespace A027907

/-- `A325678(A324960(n))` -/
def P3862658956203960777.Spec : Prop :=
  ∀ n, P3862658956203960777.a n = A027907 n

end A027907

/-! ## A027907.P3722821632092481810

`A097688(A161127(n+1))`
-/

namespace A027907.P3722821632092481810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097688 (A161127 (n + 1)).toNat

end

end A027907.P3722821632092481810

namespace A027907

/-- `A097688(A161127(n+1))` -/
def P3722821632092481810.Spec : Prop :=
  ∀ n, P3722821632092481810.a n = A027907 n

end A027907

/-! ## A027907.P13259874323430541557

`A088519(A256158(n))`
-/

namespace A027907.P13259874323430541557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088519 (A256158 n).toNat

end

end A027907.P13259874323430541557

namespace A027907

/-- `A088519(A256158(n))` -/
def P13259874323430541557.Spec : Prop :=
  ∀ n, P13259874323430541557.a n = A027907 n

end A027907

/-!
# A027908: a(n) = T(2*n, n), T given by A027907.

The programs for A027908, the canonical program `A027908.P12985672127469456037` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027908 has offset 0).

The definition of A027908 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027908.P12985672127469456037

`∑{#}[floor(n/2), C(2*n, n-#)*C(n-#, #)]`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027908

/-- `∑{#}[floor(n/2), C(2*n, n-#)*C(n-#, #)]` -/
def P12985672127469456037.Spec : Prop :=
  ∀ n, (P12985672127469456037.a n : ℤ) = A027908 n

theorem P12985672127469456037.correct : P12985672127469456037.Spec := by
  intro n
  simp only [A027908]

end A027908

/-! ## A027908.P6991158199850533752

`A027913(2*n)`
-/

namespace A027908.P6991158199850533752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027913 (2 * n)

end

end A027908.P6991158199850533752

namespace A027908

/-- `A027913(2*n)` -/
def P6991158199850533752.Spec : Prop :=
  ∀ n, P6991158199850533752.a n = A027908 n

end A027908

/-! ## A027908.P316913500191035338

`record[A027913(n%4+n)]`
-/

namespace A027908.P316913500191035338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027913 (n % 4 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027908.P316913500191035338

namespace A027908

/-- `record[A027913(n%4+n)]` -/
def P316913500191035338.Spec : Prop :=
  ∀ n, P316913500191035338.a n = A027908 n

end A027908

/-! ## A027908.P10693957071918633

`record[gcd(val(n+1, 2), A027913(n))]`
-/

namespace A027908.P10693957071918633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.valuation (n + 1) 2 : ℤ) (A027913 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027908.P10693957071918633

namespace A027908

/-- `record[gcd(val(n+1, 2), A027913(n))]` -/
def P10693957071918633.Spec : Prop :=
  ∀ n, (P10693957071918633.a n : ℤ) = A027908 n

end A027908

/-! ## A027908.P2324002394820965760

`record[A027913(n)/A033999(n)]`
-/

namespace A027908.P2324002394820965760
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027913 n : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027908.P2324002394820965760

namespace A027908

/-- `record[A027913(n)/A033999(n)]` -/
def P2324002394820965760.Spec : Prop :=
  ∀ n, P2324002394820965760.a n = (A027908 n : ℚ)

end A027908

/-! ## A027908.P9676436742918812007

`A094531(∑[4*n])`
-/

namespace A027908.P9676436742918812007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094531 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027908.P9676436742918812007

namespace A027908

/-- `A094531(∑[4*n])` -/
def P9676436742918812007.Spec : Prop :=
  ∀ n, P9676436742918812007.a n = A027908 n

end A027908

/-! ## A027908.P10608765728353174695

`A111808((n+1)²+n²)`
-/

namespace A027908.P10608765728353174695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111808 ((n + 1) ^ 2 + n ^ 2)

end

end A027908.P10608765728353174695

namespace A027908

/-- `A111808((n+1)²+n²)` -/
def P10608765728353174695.Spec : Prop :=
  ∀ n, P10608765728353174695.a n = A027908 n

end A027908

/-! ## A027908.P6397844580277133499

`A082870(2*n+3*n²)`
-/

namespace A027908.P6397844580277133499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082870 (2 * n + 3 * n ^ 2)

end

end A027908.P6397844580277133499

namespace A027908

/-- `A082870(2*n+3*n²)` -/
def P6397844580277133499.Spec : Prop :=
  ∀ n, P6397844580277133499.a n = A027908 n

end A027908

/-! ## A027908.P11013991212634577105

`A027907((2*n)²+n)`
-/

namespace A027908.P11013991212634577105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027907 ((2 * n) ^ 2 + n)

end

end A027908.P11013991212634577105

namespace A027908

/-- `A027907((2*n)²+n)` -/
def P11013991212634577105.Spec : Prop :=
  ∀ n, P11013991212634577105.a n = A027908 n

end A027908

/-! ## A027908.P8997426968484265586

`A169623(A139276(n))`
-/

namespace A027908.P8997426968484265586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169623 (A139276 n).toNat

end

end A027908.P8997426968484265586

namespace A027908

/-- `A169623(A139276(n))` -/
def P8997426968484265586.Spec : Prop :=
  ∀ n, P8997426968484265586.a n = A027908 n

end A027908

/-!
# A027909: T(2n,n-1), T given by A027907.

The programs for A027909, the canonical program `A027909.P15729517213780400596` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027909 has offset 0).

The definition of A027909 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 130 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027909.P1113345657876706144

`∑{#}[floor(n/2), C(2*(n+1), #)*C(2*(n+1)-#, n-2*#)]`
-/

namespace A027909.P1113345657876706144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * (n + 1)) k * Nat.choose ((2 * (n + 1) : ℤ) - (k : ℤ)).toNat ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A027909.P1113345657876706144

namespace A027909

/-- `∑{#}[floor(n/2), C(2*(n+1), #)*C(2*(n+1)-#, n-2*#)]` -/
def P1113345657876706144.Spec : Prop :=
  ∀ n, (P1113345657876706144.a n : ℤ) = A027909 n

end A027909

/-! ## A027909.P15729517213780400596

`(1+n)*A143927(n)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A027909

/-- `(1+n)*A143927(n)` -/
def P15729517213780400596.Spec : Prop :=
  ∀ n, P15729517213780400596.a n = A027909 n

theorem P15729517213780400596.correct : P15729517213780400596.Spec := by
  intro n
  simp only [A027909]

end A027909

/-! ## A027909.P17343306781471838008

`(1+n)*A378292(∑[n+3])`
-/

namespace A027909.P17343306781471838008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A378292 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027909.P17343306781471838008

namespace A027909

/-- `(1+n)*A378292(∑[n+3])` -/
def P17343306781471838008.Spec : Prop :=
  ∀ n, P17343306781471838008.a n = A027909 n

end A027909

/-! ## A027909.P18352286507239575434

`A143926(2*(1+n))*(n+1)`
-/

namespace A027909.P18352286507239575434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143926 (2 * (1 + n)) * (n + 1 : ℤ)

end

end A027909.P18352286507239575434

namespace A027909

/-- `A143926(2*(1+n))*(n+1)` -/
def P18352286507239575434.Spec : Prop :=
  ∀ n, P18352286507239575434.a n = A027909 n

end A027909

/-! ## A027909.P12075788753261537912

`2/ratio[n+1]*A327871(n+1)`
-/

namespace A027909.P12075788753261537912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / ((f1 (n + 1) : ℚ) / (f1 n : ℚ)) * (A327871 (n + 1) : ℚ)

end

end A027909.P12075788753261537912

namespace A027909

/-- `2/ratio[n+1]*A327871(n+1)` -/
def P12075788753261537912.Spec : Prop :=
  ∀ n, P12075788753261537912.a n = (A027909 n : ℚ)

end A027909

/-! ## A027909.P14520266834337898306

`(n+1)*record[A143926(A133265(n))]`
-/

namespace A027909.P14520266834337898306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143926 (A133265 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027909.P14520266834337898306

namespace A027909

/-- `(n+1)*record[A143926(A133265(n))]` -/
def P14520266834337898306.Spec : Prop :=
  ∀ n, P14520266834337898306.a n = A027909 n

end A027909

/-! ## A027909.P11474611255198580717

`A111808(∑[4*(n+1)])`
-/

namespace A027909.P11474611255198580717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111808 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027909.P11474611255198580717

namespace A027909

/-- `A111808(∑[4*(n+1)])` -/
def P11474611255198580717.Spec : Prop :=
  ∀ n, P11474611255198580717.a n = A027909 n

end A027909

/-! ## A027909.P5895214212620130975

`A094531(A001844(n+1))`
-/

namespace A027909.P5895214212620130975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094531 (A001844 (n + 1)).toNat

end

end A027909.P5895214212620130975

namespace A027909

/-- `A094531(A001844(n+1))` -/
def P5895214212620130975.Spec : Prop :=
  ∀ n, P5895214212620130975.a n = A027909 n

end A027909

/-! ## A027909.P10336133860825524298

`A082870(A080663(n+1))`
-/

namespace A027909.P10336133860825524298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082870 (A080663 (n + 1)).toNat

end

end A027909.P10336133860825524298

namespace A027909

/-- `A082870(A080663(n+1))` -/
def P10336133860825524298.Spec : Prop :=
  ∀ n, P10336133860825524298.a n = A027909 n

end A027909

/-!
# A027910: T(2n,n-2), T given by A027907.

The programs for A027910, the canonical program `A027910.P17075560994906795129` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027910 has offset 2).

The definition of A027910 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027910.P17075560994906795129

`∑{#}[floor((2*(n+2)-3)/2), C(2*(n+2), n-#)*C(n-#, #)]`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027910

/-- `∑{#}[floor((2*(n+2)-3)/2), C(2*(n+2), n-#)*C(n-#, #)]` -/
def P17075560994906795129.Spec : Prop :=
  ∀ n, (P17075560994906795129.a n : ℤ) = A027910 (n + 2)

theorem P17075560994906795129.correct : P17075560994906795129.Spec := by
  intro n
  simp only [A027910, Nat.add_sub_cancel]

end A027910

/-! ## A027910.P349146156974308207

`record[A120987(A004273(n²))]`
-/

namespace A027910.P349146156974308207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120987 (A004273 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027910.P349146156974308207

namespace A027910

/-- `record[A120987(A004273(n²))]` -/
def P349146156974308207.Spec : Prop :=
  ∀ n, P349146156974308207.a n = A027910 (n + 2)

end A027910

/-! ## A027910.P13472661201070715578

`A120987(A004273((n+2)²))`
-/

namespace A027910.P13472661201070715578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120987 (A004273 ((n + 2) ^ 2)).toNat

end

end A027910.P13472661201070715578

namespace A027910

/-- `A120987(A004273((n+2)²))` -/
def P13472661201070715578.Spec : Prop :=
  ∀ n, P13472661201070715578.a n = A027910 (n + 2)

end A027910

/-! ## A027910.P17656821555343188036

`A094531(A099776(n+2)+1)`
-/

namespace A027910.P17656821555343188036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094531 (A099776 (n + 2) + 1).toNat

end

end A027910.P17656821555343188036

namespace A027910

/-- `A094531(A099776(n+2)+1)` -/
def P17656821555343188036.Spec : Prop :=
  ∀ n, P17656821555343188036.a n = A027910 (n + 2)

end A027910

/-! ## A027910.P11240361952404891179

`A111808(A014105(n+2)+n+1)`
-/

namespace A027910.P11240361952404891179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111808 (A014105 (n + 2) + (n + 1 : ℤ)).toNat

end

end A027910.P11240361952404891179

namespace A027910

/-- `A111808(A014105(n+2)+n+1)` -/
def P11240361952404891179.Spec : Prop :=
  ∀ n, P11240361952404891179.a n = A027910 (n + 2)

end A027910

/-! ## A027910.P15155113242170126822

`A082870(A140676(n+1))`
-/

namespace A027910.P15155113242170126822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082870 (A140676 (n + 1)).toNat

end

end A027910.P15155113242170126822

namespace A027910

/-- `A082870(A140676(n+1))` -/
def P15155113242170126822.Spec : Prop :=
  ∀ n, P15155113242170126822.a n = A027910 (n + 2)

end A027910

/-!
# A027911: a(n) = T(2*n+1,n), with T given by A027907.

The programs for A027911, the canonical program `A027911.P3273737909107855833` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027911 has offset 0).

The definition of A027911 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027911.P3273737909107855833

`∑{#}[floor(n/2), C(2*n+1, #)*C(2*n+1-#, n-2*#)]`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027911

/-- `∑{#}[floor(n/2), C(2*n+1, #)*C(2*n+1-#, n-2*#)]` -/
def P3273737909107855833.Spec : Prop :=
  ∀ n, (P3273737909107855833.a n : ℤ) = A027911 n

theorem P3273737909107855833.correct : P3273737909107855833.Spec := by
  intro n
  simp only [A027911]

end A027911

/-! ## A027911.P12287729544222162908

`A027913(Δ[n²])`
-/

namespace A027911.P12287729544222162908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027913 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A027911.P12287729544222162908

namespace A027911

/-- `A027913(Δ[n²])` -/
def P12287729544222162908.Spec : Prop :=
  ∀ n, P12287729544222162908.a n = A027911 n

end A027911

/-! ## A027911.P3012443376700605033

`(1+2*n)*A006605(n)`
-/

namespace A027911.P3012443376700605033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + 2 * n : ℤ) * A006605 n

end

end A027911.P3012443376700605033

namespace A027911

/-- `(1+2*n)*A006605(n)` -/
def P3012443376700605033.Spec : Prop :=
  ∀ n, P3012443376700605033.a n = A027911 n

end A027911

/-! ## A027911.P15806778936602018843

`record[A027913(n+(-1)^n)]`
-/

namespace A027911.P15806778936602018843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027913 ((n : ℤ) + (-1) ^ n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027911.P15806778936602018843

namespace A027911

/-- `record[A027913(n+(-1)^n)]` -/
def P15806778936602018843.Spec : Prop :=
  ∀ n, P15806778936602018843.a n = A027911 n

end A027911

/-! ## A027911.P16348324425742928460

`(2*n+1)*A143926(Δ[n²])`
-/

namespace A027911.P16348324425742928460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * A143926 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A027911.P16348324425742928460

namespace A027911

/-- `(2*n+1)*A143926(Δ[n²])` -/
def P16348324425742928460.Spec : Prop :=
  ∀ n, P16348324425742928460.a n = A027911 n

end A027911

/-! ## A027911.P10626631908770896148

`(2*n+1)/(n+1)*A026307(2*n)`
-/

namespace A027911.P10626631908770896148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) / (n + 1 : ℚ) * (A026307 (2 * n) : ℚ)

end

end A027911.P10626631908770896148

namespace A027911

/-- `(2*n+1)/(n+1)*A026307(2*n)` -/
def P10626631908770896148.Spec : Prop :=
  ∀ n, P10626631908770896148.a n = (A027911 n : ℚ)

end A027911

/-! ## A027911.P15881524513512318945

`2*A026302(n)-A006605(n)`
-/

namespace A027911.P15881524513512318945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026302 n - A006605 n

end

end A027911.P15881524513512318945

namespace A027911

/-- `2*A026302(n)-A006605(n)` -/
def P15881524513512318945.Spec : Prop :=
  ∀ n, P15881524513512318945.a n = A027911 n

end A027911

/-! ## A027911.P16157211942670420117

`record[(A133265(n)-1)*A143926(n)]`
-/

namespace A027911.P16157211942670420117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A133265 n - 1) * A143926 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027911.P16157211942670420117

namespace A027911

/-- `record[(A133265(n)-1)*A143926(n)]` -/
def P16157211942670420117.Spec : Prop :=
  ∀ n, P16157211942670420117.a n = A027911 n

end A027911

/-! ## A027911.P9504150277310914005

`2*(n+1)*A143926(2*n+1)-A143926(2*n+1)`
-/

namespace A027911.P9504150277310914005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) * A143926 (2 * n + 1) - A143926 (2 * n + 1)

end

end A027911.P9504150277310914005

namespace A027911

/-- `2*(n+1)*A143926(2*n+1)-A143926(2*n+1)` -/
def P9504150277310914005.Spec : Prop :=
  ∀ n, P9504150277310914005.a n = A027911 n

end A027911

/-! ## A027911.P14417038941208799343

`(4*n+2)*A143926(2*n+1)/2`
-/

namespace A027911.P14417038941208799343
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * n + 2 : ℤ) * A143926 (2 * n + 1) : ℚ) / 2

end

end A027911.P14417038941208799343

namespace A027911

/-- `(4*n+2)*A143926(2*n+1)/2` -/
def P14417038941208799343.Spec : Prop :=
  ∀ n, P14417038941208799343.a n = (A027911 n : ℚ)

end A027911

/-!
# A027912: T(2n-1,n-2), T given by A027907.

The programs for A027912, there is no canonical definition to state claims against.
-/

/-! ## A027912.P3426979015852916040

`A094531(A167614(2*(n+1))+n)`
-/

namespace A027912.P3426979015852916040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094531 (A167614 (2 * (n + 1)) + (n : ℤ)).toNat

end

end A027912.P3426979015852916040

/-! ## A027912.P8786330690144818062

`A082870(A270710(n+1))`
-/

namespace A027912.P8786330690144818062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082870 (A270710 (n + 1)).toNat

end

end A027912.P8786330690144818062

/-! ## A027912.P15169841477169233117

`A027907(∑[8*n+9])`
-/

namespace A027912.P15169841477169233117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027907 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027912.P15169841477169233117

/-! ## A027912.P10306782981552936737

`record[A027907(A249122(n+1)+A005563(n))]`
-/

namespace A027912.P10306782981552936737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027907 (A249122 (n + 1) + A005563 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027912.P10306782981552936737

/-! ## A027912.P12880087523756724502

`A078802(A081270(n))`
-/

namespace A027912.P12880087523756724502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078802 (A081270 n).toNat

end

end A027912.P12880087523756724502

/-!
# A027913: T(n,[ n/2 ]), T given by A027907.

The programs for A027913, the canonical program `A027913.P7140244632140072028` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027913 has offset 0).

The definition of A027913 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 260 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027913.P7140244632140072028

`∑{#}[n-ceil(n/2), C(n, #+ceil(n/2))*C(#+ceil(n/2), n-#)]`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027913

/-- `∑{#}[n-ceil(n/2), C(n, #+ceil(n/2))*C(#+ceil(n/2), n-#)]` -/
def P7140244632140072028.Spec : Prop :=
  ∀ n, (P7140244632140072028.a n : ℤ) = A027913 n

theorem P7140244632140072028.correct : P7140244632140072028.Spec := by
  intro n
  simp only [A027913]

end A027913

/-! ## A027913.P4394443325495855922

`A094531(A007590(n+1))`
-/

namespace A027913.P4394443325495855922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094531 (A007590 (n + 1)).toNat

end

end A027913.P4394443325495855922

namespace A027913

/-- `A094531(A007590(n+1))` -/
def P4394443325495855922.Spec : Prop :=
  ∀ n, P4394443325495855922.a n = A027913 n

end A027913

/-! ## A027913.P17030257436638577750

`A111808(A000982(n+1))`
-/

namespace A027913.P17030257436638577750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111808 (A000982 (n + 1)).toNat

end

end A027913.P17030257436638577750

namespace A027913

/-- `A111808(A000982(n+1))` -/
def P17030257436638577750.Spec : Prop :=
  ∀ n, P17030257436638577750.a n = A027913 n

end A027913

/-! ## A027913.P5175119042461938298

`A082870(A001082(n+1))`
-/

namespace A027913.P5175119042461938298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082870 (A001082 (n + 1)).toNat

end

end A027913.P5175119042461938298

namespace A027913

/-- `A082870(A001082(n+1))` -/
def P5175119042461938298.Spec : Prop :=
  ∀ n, P5175119042461938298.a n = A027913 n

end A027913

/-! ## A027913.P14841401995322394741

`A027907(floor(n/2)+n²)`
-/

namespace A027913.P14841401995322394741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027907 (⌊(n : ℚ) / 2⌋ + (n ^ 2 : ℤ)).toNat

end

end A027913.P14841401995322394741

namespace A027913

/-- `A027907(floor(n/2)+n²)` -/
def P14841401995322394741.Spec : Prop :=
  ∀ n, P14841401995322394741.a n = A027913 n

end A027913

/-! ## A027913.P11798914090088976587

`A169623(A139593(n))`
-/

namespace A027913.P11798914090088976587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169623 (A139593 n).toNat

end

end A027913.P11798914090088976587

namespace A027913

/-- `A169623(A139593(n))` -/
def P11798914090088976587.Spec : Prop :=
  ∀ n, P11798914090088976587.a n = A027913 n

end A027913

/-! ## A027913.P5388908228801919490

`A082601(A210981(n))`
-/

namespace A027913.P5388908228801919490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082601 (A210981 n).toNat

end

end A027913.P5388908228801919490

namespace A027913

/-- `A082601(A210981(n))` -/
def P5388908228801919490.Spec : Prop :=
  ∀ n, P5388908228801919490.a n = A027913 n

end A027913

/-!
# A027914: T(n,0) + T(n,1) + ... + T(n,n), T given by A027907.

The programs for A027914, the canonical program `A027914.P5443014063113288149` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027914 has offset 0).

The definition of A027914 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027914.P5443014063113288149

`(3^n+A002426(n))/2`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027914

/-- `(3^n+A002426(n))/2` -/
def P5443014063113288149.Spec : Prop :=
  ∀ n, P5443014063113288149.a n = (A027914 n : ℚ)

end A027914

/-! ## A027914.P2271598177852779820

`∑[A025191(n)]`
-/

namespace A027914.P2271598177852779820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025191 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027914.P2271598177852779820

namespace A027914

/-- `∑[A025191(n)]` -/
def P2271598177852779820.Spec : Prop :=
  ∀ n, P2271598177852779820.a n = A027914 n

end A027914

/-! ## A027914.P15494300172338677798

`∑{#}[n, C(n, #)*A027306(#)]`
-/

namespace A027914.P15494300172338677798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A027306 k

end

end A027914.P15494300172338677798

namespace A027914

/-- `∑{#}[n, C(n, #)*A027306(#)]` -/
def P15494300172338677798.Spec : Prop :=
  ∀ n, P15494300172338677798.a n = A027914 n

end A027914

/-! ## A027914.P14355996895196961556

`A097861(n)+A007051(n)`
-/

namespace A027914.P14355996895196961556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097861 n + A007051 n

end

end A027914.P14355996895196961556

namespace A027914

/-- `A097861(n)+A007051(n)` -/
def P14355996895196961556.Spec : Prop :=
  ∀ n, P14355996895196961556.a n = A027914 n

end A027914

/-! ## A027914.P2297583052727510912

`A140429(n)+A116410(n)`
-/

namespace A027914.P2297583052727510912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n + A116410 n

end

end A027914.P2297583052727510912

namespace A027914

/-- `A140429(n)+A116410(n)` -/
def P2297583052727510912.Spec : Prop :=
  ∀ n, P2297583052727510912.a n = A027914 n

end A027914

/-! ## A027914.P16720292109625842945

`A257520(n)+A003462(n)`
-/

namespace A027914.P16720292109625842945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257520 n + A003462 n

end

end A027914.P16720292109625842945

namespace A027914

/-- `A257520(n)+A003462(n)` -/
def P16720292109625842945.Spec : Prop :=
  ∀ n, P16720292109625842945.a n = A027914 n

end A027914

/-! ## A027914.P10635200469297199949

`A257520(n)+∑[A140429(n)]`
-/

namespace A027914.P10635200469297199949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257520 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027914.P10635200469297199949

namespace A027914

/-- `A257520(n)+∑[A140429(n)]` -/
def P10635200469297199949.Spec : Prop :=
  ∀ n, P10635200469297199949.a n = A027914 n

end A027914

/-! ## A027914.P610467115789999473

`A108863(n)+A005717(n+1)`
-/

namespace A027914.P610467115789999473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108863 n + A005717 (n + 1)

end

end A027914.P610467115789999473

namespace A027914

/-- `A108863(n)+A005717(n+1)` -/
def P610467115789999473.Spec : Prop :=
  ∀ n, P610467115789999473.a n = A027914 n

end A027914

/-! ## A027914.P17562940878047756088

`A124302(n+1)+A097861(n)`
-/

namespace A027914.P17562940878047756088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124302 (n + 1) + A097861 n

end

end A027914.P17562940878047756088

namespace A027914

/-- `A124302(n+1)+A097861(n)` -/
def P17562940878047756088.Spec : Prop :=
  ∀ n, P17562940878047756088.a n = A027914 n

end A027914

/-! ## A027914.P10556101176152315173

`ceil(A003462(n)+A002426(n)/2)`
-/

namespace A027914.P10556101176152315173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003462 n : ℚ) + (A002426 n : ℚ) / 2⌉

end

end A027914.P10556101176152315173

namespace A027914

/-- `ceil(A003462(n)+A002426(n)/2)` -/
def P10556101176152315173.Spec : Prop :=
  ∀ n, P10556101176152315173.a n = A027914 n

end A027914

/-! ## A027914.P2122764183193441991

`A116410(n+1)+A005043(n)-A002426(n)`
-/

namespace A027914.P2122764183193441991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116410 (n + 1) + (A005043 n - A002426 n)

end

end A027914.P2122764183193441991

namespace A027914

/-- `A116410(n+1)+A005043(n)-A002426(n)` -/
def P2122764183193441991.Spec : Prop :=
  ∀ n, P2122764183193441991.a n = A027914 n

end A027914

/-! ## A027914.P8851588046447735050

`1/2*(3^n+∑{#}[n, C(n, #)*C(n-#, #)])`
-/

namespace A027914.P8851588046447735050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((3 ^ n + ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℕ) : ℚ)

end

end A027914.P8851588046447735050

namespace A027914

/-- `1/2*(3^n+∑{#}[n, C(n, #)*C(n-#, #)])` -/
def P8851588046447735050.Spec : Prop :=
  ∀ n, P8851588046447735050.a n = (A027914 n : ℚ)

end A027914

/-! ## A027914.P5545359131088052042

`ceil(A081673(n)/2)`
-/

namespace A027914.P5545359131088052042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A081673 n : ℚ) / 2⌉

end

end A027914.P5545359131088052042

namespace A027914

/-- `ceil(A081673(n)/2)` -/
def P5545359131088052042.Spec : Prop :=
  ∀ n, P5545359131088052042.a n = A027914 n

end A027914

/-! ## A027914.P631194581852466160

`ceil(3^n/2)+A097861(n)`
-/

namespace A027914.P631194581852466160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 ^ n : ℚ) / 2⌉ + A097861 n

end

end A027914.P631194581852466160

namespace A027914

/-- `ceil(3^n/2)+A097861(n)` -/
def P631194581852466160.Spec : Prop :=
  ∀ n, P631194581852466160.a n = A027914 n

end A027914

/-! ## A027914.P9580910112684929416

`A257520(n)+(3^n-1)/2`
-/

namespace A027914.P9580910112684929416
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257520 n : ℚ) + ((3 ^ n : ℤ) - 1 : ℚ) / 2

end

end A027914.P9580910112684929416

namespace A027914

/-- `A257520(n)+(3^n-1)/2` -/
def P9580910112684929416.Spec : Prop :=
  ∀ n, P9580910112684929416.a n = (A027914 n : ℚ)

end A027914

/-! ## A027914.P15331704019069266954

`A025578(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A027914.P15331704019069266954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A025578 (n + 1) - a (n - 1)

end

end A027914.P15331704019069266954

namespace A027914

/-- `A025578(n+1)-a(n-1)` -/
def P15331704019069266954.Spec : Prop :=
  ∀ n, P15331704019069266954.a n = A027914 n

end A027914

/-! ## A027914.P5676277452741401347

`A055217(n)-A330796(n)`
-/

namespace A027914.P5676277452741401347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055217 n - A330796 n

end

end A027914.P5676277452741401347

namespace A027914

/-- `A055217(n)-A330796(n)` -/
def P5676277452741401347.Spec : Prop :=
  ∀ n, P5676277452741401347.a n = A027914 n

end A027914

/-! ## A027914.P17132094097534648201

`round(A081673(n)/A040000(n))`
-/

namespace A027914.P17132094097534648201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A081673 n : ℚ) / (A040000 n : ℚ))

end

end A027914.P17132094097534648201

namespace A027914

/-- `round(A081673(n)/A040000(n))` -/
def P17132094097534648201.Spec : Prop :=
  ∀ n, P17132094097534648201.a n = A027914 n

end A027914

/-! ## A027914.P7235777195367709909

`A097861(n)-A123183(n+2)`
-/

namespace A027914.P7235777195367709909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097861 n - A123183 (n + 2)

end

end A027914.P7235777195367709909

namespace A027914

/-- `A097861(n)-A123183(n+2)` -/
def P7235777195367709909.Spec : Prop :=
  ∀ n, P7235777195367709909.a n = A027914 n

end A027914

/-! ## A027914.P12105158983516347912

`(A002426(n)+A000244(n))/2`
-/

namespace A027914.P12105158983516347912
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002426 n + A000244 n : ℚ) / 2

end

end A027914.P12105158983516347912

namespace A027914

/-- `(A002426(n)+A000244(n))/2` -/
def P12105158983516347912.Spec : Prop :=
  ∀ n, P12105158983516347912.a n = (A027914 n : ℚ)

end A027914

/-!
# A027915: a(n) = Sum_{0<=j<=i, 0<=i<=n} A027907(i, j).

The programs for A027915, the canonical program `A027915.P5286031001483950181` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027915 has offset 0).

The definition of A027915 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027915.P5286031001483950181

`∑[A027914(n)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A027915

/-- `∑[A027914(n)]` -/
def P5286031001483950181.Spec : Prop :=
  ∀ n, P5286031001483950181.a n = A027915 n

theorem P5286031001483950181.correct : P5286031001483950181.Spec := by
  intro n
  simp only [A027915]

end A027915

/-! ## A027915.P142231848396090860

`∑[∑[A025191(n)]]`
-/

namespace A027915.P142231848396090860
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025191 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027915.P142231848396090860

namespace A027915

/-- `∑[∑[A025191(n)]]` -/
def P142231848396090860.Spec : Prop :=
  ∀ n, P142231848396090860.a n = A027915 n

end A027915

/-! ## A027915.P1192424366181456322

`∑[ceil(A081673(n)/2)]`
-/

namespace A027915.P1192424366181456322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A081673 n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027915.P1192424366181456322

namespace A027915

/-- `∑[ceil(A081673(n)/2)]` -/
def P1192424366181456322.Spec : Prop :=
  ∀ n, P1192424366181456322.a n = A027915 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1192424366181456322.correct : P1192424366181456322.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027915] [A027915.P1192424366181456322.f1, A027915.P1192424366181456322.a, A027915.P5286031001483950181.f1, A027915.P5286031001483950181.a] [A027914, A027914.P5443014063113288149.a, A081673, A081673.P11586713415045764858.a, A002426, A002426.P18316219981098248731.a]

end A027915

/-! ## A027915.P102741873046788617

`∑{#}[n, C(n, #)*A248574(#)]`
-/

namespace A027915.P102741873046788617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A248574 k

end

end A027915.P102741873046788617

namespace A027915

/-- `∑{#}[n, C(n, #)*A248574(#)]` -/
def P102741873046788617.Spec : Prop :=
  ∀ n, P102741873046788617.a n = A027915 n

end A027915

/-! ## A027915.P1924329712585670038

`∑[(A002426(n)+3^n)/2]`
-/

namespace A027915.P1924329712585670038
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002426 n + (3 ^ n : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027915.P1924329712585670038

namespace A027915

/-- `∑[(A002426(n)+3^n)/2]` -/
def P1924329712585670038.Spec : Prop :=
  ∀ n, P1924329712585670038.a n = (A027915 n : ℚ)

end A027915

/-! ## A027915.P5030654634045938520

`A116410(n)+a(n-1)+3^(n-1)` with `a(0)=1`
-/

namespace A027915.P5030654634045938520
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A116410 n : ℚ) + (a (n - 1) + (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ))

end

end A027915.P5030654634045938520

namespace A027915

/-- `A116410(n)+a(n-1)+3^(n-1)` -/
def P5030654634045938520.Spec : Prop :=
  ∀ n, P5030654634045938520.a n = (A027915 n : ℚ)

end A027915

/-! ## A027915.P6882878339429164821

`A116409(n)+A003462(n)`
-/

namespace A027915.P6882878339429164821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116409 n + A003462 n

end

end A027915.P6882878339429164821

namespace A027915

/-- `A116409(n)+A003462(n)` -/
def P6882878339429164821.Spec : Prop :=
  ∀ n, P6882878339429164821.a n = A027915 n

end A027915

/-! ## A027915.P10879964899844149572

`A247287(n)+A047926(n)`
-/

namespace A027915.P10879964899844149572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247287 n + A047926 n

end

end A027915.P10879964899844149572

namespace A027915

/-- `A247287(n)+A047926(n)` -/
def P10879964899844149572.Spec : Prop :=
  ∀ n, P10879964899844149572.a n = A027915 n

end A027915

/-! ## A027915.P2397063598341988325

`∑[A097861(n)+A007051(n)]`
-/

namespace A027915.P2397063598341988325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097861 n + A007051 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027915.P2397063598341988325

namespace A027915

/-- `∑[A097861(n)+A007051(n)]` -/
def P2397063598341988325.Spec : Prop :=
  ∀ n, P2397063598341988325.a n = A027915 n

end A027915

/-! ## A027915.P16615425504940579677

`A003462(n)+∑[A116410(n)]`
-/

namespace A027915.P16615425504940579677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116410 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027915.P16615425504940579677

namespace A027915

/-- `A003462(n)+∑[A116410(n)]` -/
def P16615425504940579677.Spec : Prop :=
  ∀ n, P16615425504940579677.a n = A027915 n

end A027915

/-! ## A027915.P16940477720410772917

`∑[A257520(n)+∑[A140429(n)]]`
-/

namespace A027915.P16940477720410772917
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257520 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027915.P16940477720410772917

namespace A027915

/-- `∑[A257520(n)+∑[A140429(n)]]` -/
def P16940477720410772917.Spec : Prop :=
  ∀ n, P16940477720410772917.a n = A027915 n

end A027915

/-! ## A027915.P15186435376429418259

`∑[A108863(n)+A005717(n+1)]`
-/

namespace A027915.P15186435376429418259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108863 n + A005717 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027915.P15186435376429418259

namespace A027915

/-- `∑[A108863(n)+A005717(n+1)]` -/
def P15186435376429418259.Spec : Prop :=
  ∀ n, P15186435376429418259.a n = A027915 n

/-- Found by the tactic `unfold_references`. -/
theorem P15186435376429418259.correct : P15186435376429418259.Spec := by
  intro n
  simp only [A027915, Nat.add_sub_cancel, A027915.P15186435376429418259.f1, A027915.P15186435376429418259.a, A027915.P5286031001483950181.f1, A027915.P5286031001483950181.a, A005717, A005717.P3550266723113261491.a, A027914, A027914.P5443014063113288149.a, A108863, A108863.P15641938226968541285.a, A001006, A001006.P11199602840237397285.a, A002426, A002426.P18316219981098248731.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A027915

/-! ## A027915.P18308022238812569766

`∑[(A024023(n)+A002426(n)+1)/2]`
-/

namespace A027915.P18308022238812569766
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024023 n + A002426 n + 1 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027915.P18308022238812569766

namespace A027915

/-- `∑[(A024023(n)+A002426(n)+1)/2]` -/
def P18308022238812569766.Spec : Prop :=
  ∀ n, P18308022238812569766.a n = (A027915 n : ℚ)

end A027915

/-! ## A027915.P3086903905370934156

`a(n-1)+A027914(A000007(n)+n)` with `a(0)=1`
-/

namespace A027915.P3086903905370934156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A027914 (A000007 n + (n : ℤ)).toNat

end

end A027915.P3086903905370934156

namespace A027915

/-- `a(n-1)+A027914(A000007(n)+n)` -/
def P3086903905370934156.Spec : Prop :=
  ∀ n, P3086903905370934156.a n = A027915 n

end A027915

/-!
# A027916: Least k such that 1+2+...+k >= E{1,2,...,n}, where E = 2nd elementary symmetric function.

The programs for A027916, the canonical program `A027916.P11935412473002307859` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027916 has offset 2).

The definition of A027916 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027916.P2775160838142736541

`ogf((2+x)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A027916.P2775160838142736541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1] [1, -2, 1, -1, 2, -1] n

end

end A027916.P2775160838142736541

namespace A027916

/-- `ogf((2+x)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P2775160838142736541.Spec : Prop :=
  ∀ n, P2775160838142736541.a n = A027916 (n + 2)

end A027916

/-! ## A027916.P10309037187855032997

`n+1+(n+1)²%3+a(n-1)` with `a(0)=2`
-/

namespace A027916.P10309037187855032997
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  n + 1 + (n + 1) ^ 2 % 3 + a (n - 1)

end

end A027916.P10309037187855032997

namespace A027916

/-- `n+1+(n+1)²%3+a(n-1)` -/
def P10309037187855032997.Spec : Prop :=
  ∀ n, (P10309037187855032997.a n : ℤ) = A027916 (n + 2)

end A027916

/-! ## A027916.P11935412473002307859

`((n+2)²+n+2-2)/2-floor((n+1)/3)`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027916

/-- `((n+2)²+n+2-2)/2-floor((n+1)/3)` -/
def P11935412473002307859.Spec : Prop :=
  ∀ n, P11935412473002307859.a n = (A027916 (n + 2) : ℚ)

end A027916

/-! ## A027916.P1427093150827268320

`∑[∑[2-n%3]]`
-/

namespace A027916.P1427093150827268320
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((n % 3 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P1427093150827268320

namespace A027916

/-- `∑[∑[2-n%3]]` -/
def P1427093150827268320.Spec : Prop :=
  ∀ n, P1427093150827268320.a n = A027916 (n + 2)

end A027916

/-! ## A027916.P6113087696961037205

`∑[∑[(2*(n+1))%3]]`
-/

namespace A027916.P6113087696961037205
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1) % 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P6113087696961037205

namespace A027916

/-- `∑[∑[(2*(n+1))%3]]` -/
def P6113087696961037205.Spec : Prop :=
  ∀ n, (P6113087696961037205.a n : ℤ) = A027916 (n + 2)

end A027916

/-! ## A027916.P2930121622116762910

`∑[a(n-3)+3]` with `a(0)=2, a(1)=3, a(2)=3`
-/

namespace A027916.P2930121622116762910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 3] fun n f1 =>
  f1 (n - 3) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P2930121622116762910

namespace A027916

/-- `∑[a(n-3)+3]` -/
def P2930121622116762910.Spec : Prop :=
  ∀ n, (P2930121622116762910.a n : ℤ) = A027916 (n + 2)

end A027916

/-! ## A027916.P14854767157442228403

`∑[∑[abs(a(n-3))]]` with `a(0)=2, a(1)=1, a(2)=0`
-/

namespace A027916.P14854767157442228403
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 0] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P14854767157442228403

namespace A027916

/-- `∑[∑[abs(a(n-3))]]` -/
def P14854767157442228403.Spec : Prop :=
  ∀ n, (P14854767157442228403.a n : ℤ) = A027916 (n + 2)

end A027916

/-! ## A027916.P9444405469450524574

`∑[∑[dr(a(n-3))]]` with `a(0)=2, a(1)=1, a(2)=0`
-/

namespace A027916.P9444405469450524574
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 0] fun n f2 =>
  SequenceMachineLib.digitalRoot (f2 (n - 3) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P9444405469450524574

namespace A027916

/-- `∑[∑[dr(a(n-3))]]` -/
def P9444405469450524574.Spec : Prop :=
  ∀ n, (P9444405469450524574.a n : ℤ) = A027916 (n + 2)

end A027916

/-! ## A027916.P2465713805303209139

`∑[∑[floor(a(n-3))]]` with `a(0)=2, a(1)=1, a(2)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A027916.P2465713805303209139
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 0] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P2465713805303209139

namespace A027916

/-- `∑[∑[floor(a(n-3))]]` -/
def P2465713805303209139.Spec : Prop :=
  ∀ n, (P2465713805303209139.a n : ℤ) = A027916 (n + 2)

end A027916

/-! ## A027916.P8990575291689096705

`∑[∑[ceil(a(n-3))]]` with `a(0)=2, a(1)=1, a(2)=0`

`ceil` is left out, it is the identity on integers.
-/

namespace A027916.P8990575291689096705
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 0] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P8990575291689096705

namespace A027916

/-- `∑[∑[ceil(a(n-3))]]` -/
def P8990575291689096705.Spec : Prop :=
  ∀ n, (P8990575291689096705.a n : ℤ) = A027916 (n + 2)

end A027916

/-! ## A027916.P14970947954667461445

`∑[∑[round(a(n-3))]]` with `a(0)=2, a(1)=1, a(2)=0`

`round` is left out, it is the identity on integers.
-/

namespace A027916.P14970947954667461445
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 0] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P14970947954667461445

namespace A027916

/-- `∑[∑[round(a(n-3))]]` -/
def P14970947954667461445.Spec : Prop :=
  ∀ n, (P14970947954667461445.a n : ℤ) = A027916 (n + 2)

end A027916

/-! ## A027916.P2838367806681904690

`∑[fp[∑[(n+1)%3]]+2]`
-/

namespace A027916.P2838367806681904690
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0 + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P2838367806681904690

namespace A027916

/-- `∑[fp[∑[(n+1)%3]]+2]` -/
def P2838367806681904690.Spec : Prop :=
  ∀ n, (P2838367806681904690.a n : ℤ) = A027916 (n + 2)

end A027916

/-! ## A027916.P12055281435181490158

`∑[∑[∑[ogf((2+x)/(1+x+x^2))]]]`
-/

namespace A027916.P12055281435181490158
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1] [1, 1, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P12055281435181490158

namespace A027916

/-- `∑[∑[∑[ogf((2+x)/(1+x+x^2))]]]` -/
def P12055281435181490158.Spec : Prop :=
  ∀ n, P12055281435181490158.a n = A027916 (n + 2)

end A027916

/-! ## A027916.P14206608084273728557

`∑[∑[and(3, a(n-3))]]` with `a(0)=2, a(1)=1, a(2)=0`
-/

namespace A027916.P14206608084273728557
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 0] fun n f2 =>
  Nat.land 3 (f2 (n - 3))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P14206608084273728557

namespace A027916

/-- `∑[∑[and(3, a(n-3))]]` -/
def P14206608084273728557.Spec : Prop :=
  ∀ n, (P14206608084273728557.a n : ℤ) = A027916 (n + 2)

end A027916

/-! ## A027916.P8291512219947525352

`∑[∑[C(2, a(n-2)²)]]` with `a(0)=2, a(1)=1`
-/

namespace A027916.P8291512219947525352
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  Nat.choose 2 (f2 (n - 2) ^ 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P8291512219947525352

namespace A027916

/-- `∑[∑[C(2, a(n-2)²)]]` -/
def P8291512219947525352.Spec : Prop :=
  ∀ n, (P8291512219947525352.a n : ℤ) = A027916 (n + 2)

end A027916

/-! ## A027916.P8078275715592811358

`∑[(n+1)²%3+n+1]`
-/

namespace A027916.P8078275715592811358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 % 3 + (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P8078275715592811358

namespace A027916

/-- `∑[(n+1)²%3+n+1]` -/
def P8078275715592811358.Spec : Prop :=
  ∀ n, (P8078275715592811358.a n : ℤ) = A027916 (n + 2)

end A027916

/-! ## A027916.P18267520484605473053

`∑[∑[2-a(a(n-3))]]` with `a(0)=2, a(1)=1, a(2)=0`
-/

namespace A027916.P18267520484605473053
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 0] fun n f2 =>
  2 - f2 (f2 (n - 3)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027916.P18267520484605473053

namespace A027916

/-- `∑[∑[2-a(a(n-3))]]` -/
def P18267520484605473053.Spec : Prop :=
  ∀ n, P18267520484605473053.a n = A027916 (n + 2)

end A027916

/-! ## A027916.P7806981273692968825

`floor(C(n+3, 2)-(n+2)/3)`
-/

namespace A027916.P7806981273692968825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 3) 2 : ℚ) - (n + 2 : ℚ) / 3⌋

end

end A027916.P7806981273692968825

namespace A027916

/-- `floor(C(n+3, 2)-(n+2)/3)` -/
def P7806981273692968825.Spec : Prop :=
  ∀ n, P7806981273692968825.a n = A027916 (n + 2)

end A027916

/-! ## A027916.P3260722740100912687

`C(n+3, 2)-ceil((n+2)/3)`
-/

namespace A027916.P3260722740100912687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 3) 2 : ℤ) - ⌈(n + 2 : ℚ) / 3⌉

end

end A027916.P3260722740100912687

namespace A027916

/-- `C(n+3, 2)-ceil((n+2)/3)` -/
def P3260722740100912687.Spec : Prop :=
  ∀ n, P3260722740100912687.a n = A027916 (n + 2)

end A027916

/-!
# A027917: a(n) = least k such that 1+2+...+k >= E{1,2,...,n}, where E is the 3rd elementary symmetric function.

The programs for A027917, the canonical program `A027917.P8849645933797540329` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027917 has offset 3).

The definition of A027917 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1960 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027917.P8849645933797540329

`round(sqrt(2*C(n+4, 2)*C(n+4, 4)))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027917

/-- `round(sqrt(2*C(n+4, 2)*C(n+4, 4)))` -/
def P8849645933797540329.Spec : Prop :=
  ∀ n, P8849645933797540329.a n = A027917 (n + 3)

theorem P8849645933797540329.correct : P8849645933797540329.Spec := by
  intro n
  simp only [A027917, Nat.add_sub_cancel]

end A027917

/-! ## A027917.P10212291310317216081

`round(sqrt(2*A001303(1+n)))`
-/

namespace A027917.P10212291310317216081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * A001303 (1 + n) : ℝ))

end

end A027917.P10212291310317216081

namespace A027917

/-- `round(sqrt(2*A001303(1+n)))` -/
def P10212291310317216081.Spec : Prop :=
  ∀ n, P10212291310317216081.a n = A027917 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10212291310317216081.correct : P10212291310317216081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027917] [A027917.P10212291310317216081.a, A027917.P8849645933797540329.a] [A001303, A001303.P6537612790986009647.a]

end A027917

/-! ## A027917.P1991792337963925099

`row(A001303(n+1)-1)+1`
-/

namespace A027917.P1991792337963925099
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A001303 (n + 1) - 1).toNat + 1

end

end A027917.P1991792337963925099

namespace A027917

/-- `row(A001303(n+1)-1)+1` -/
def P1991792337963925099.Spec : Prop :=
  ∀ n, (P1991792337963925099.a n : ℤ) = A027917 (n + 3)

end A027917

/-! ## A027917.P5871980155304806530

`row(A130534(A046691(n+2))-1)+1`
-/

namespace A027917.P5871980155304806530
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A130534 (A046691 (n + 2)).toNat - 1).toNat + 1

end

end A027917.P5871980155304806530

namespace A027917

/-- `row(A130534(A046691(n+2))-1)+1` -/
def P5871980155304806530.Spec : Prop :=
  ∀ n, (P5871980155304806530.a n : ℤ) = A027917 (n + 3)

end A027917

/-! ## A027917.P15754490839103330496

`∑[A006075(2*n+5)-A054030(2*(n+1))]`
-/

namespace A027917.P15754490839103330496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006075 (2 * n + 5) - A054030 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027917.P15754490839103330496

namespace A027917

/-- `∑[A006075(2*n+5)-A054030(2*(n+1))]` -/
def P15754490839103330496.Spec : Prop :=
  ∀ n, P15754490839103330496.a n = A027917 (n + 3)

end A027917

/-!
# A027918: Least k such that 1+2+...+k >= E{1,2,...,n}, where E is the 4th elementary symmetric function.

The programs for A027918, the canonical program `A027918.P17482262749408064975` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027918 has offset 4).

The definition of A027918 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 445 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027918.P17482262749408064975

`row(A000915(n+1))+1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027918

/-- `row(A000915(n+1))+1` -/
def P17482262749408064975.Spec : Prop :=
  ∀ n, (P17482262749408064975.a n : ℤ) = A027918 (n + 4)

theorem P17482262749408064975.correct : P17482262749408064975.Spec := by
  intro n
  simp only [A027918, Nat.add_sub_cancel]

end A027918

/-! ## A027918.P13232994693009821171

`row(A008275(Δ[A264443(n)]))+1`
-/

namespace A027918.P13232994693009821171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A008275 (f1 (n + 1) - f1 n).toNat).toNat + 1

end

end A027918.P13232994693009821171

namespace A027918

/-- `row(A008275(Δ[A264443(n)]))+1` -/
def P13232994693009821171.Spec : Prop :=
  ∀ n, (P13232994693009821171.a n : ℤ) = A027918 (n + 4)

end A027918

/-! ## A027918.P3703471876944405298

`round(sqrt(2*A008275(A155212(n+1)+4)+1))`
-/

namespace A027918.P3703471876944405298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * A008275 (A155212 (n + 1) + 4).toNat + 1 : ℝ))

end

end A027918.P3703471876944405298

namespace A027918

/-- `round(sqrt(2*A008275(A155212(n+1)+4)+1))` -/
def P3703471876944405298.Spec : Prop :=
  ∀ n, P3703471876944405298.a n = A027918 (n + 4)

end A027918

/-!
# A027919: a(n) = least k such that 2nd elementary symmetric function of {1,2,...,k+1} >= 3rd elementary symmetric function of {1,2,...,n}.

The programs for A027919, there is no canonical definition to state claims against.
-/

/-! ## A027919.P14102963338445599192

`A172471(A027917(n+3)-A004524(n))`
-/

namespace A027919.P14102963338445599192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A027917 (n + 3) - A004524 n).toNat

end

end A027919.P14102963338445599192

/-! ## A027919.P7475950704981411623

`A002024(∑[A194144(n+2)])`
-/

namespace A027919.P7475950704981411623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194144 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A027919.P7475950704981411623

/-! ## A027919.P4961909080797237154

`ceil(log(A126340(n+3)))`
-/

namespace A027919.P4961909080797237154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (A126340 (n + 3) : ℝ)⌉

end

end A027919.P4961909080797237154

/-! ## A027919.P10713418087862805194

`round(log(A187117(n+3)))`
-/

namespace A027919.P10713418087862805194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (A187117 (n + 3) : ℝ))

end

end A027919.P10713418087862805194

/-! ## A027919.P11066784266260296018

`A360924(A123329(n+1))`
-/

namespace A027919.P11066784266260296018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360924 (A123329 (n + 1)).toNat

end

end A027919.P11066784266260296018

/-!
# A027920: Least k such that 2nd elementary symmetric function of {1,2,...,k} >= 4th elementary symmetric function of {1,2,...,n}.

The programs for A027920, there is no canonical definition to state claims against.
-/

/-! ## A027920.P1122200757187859019

`A002024(A216175(n+2)+n)`
-/

namespace A027920.P1122200757187859019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A216175 (n + 2) + (n : ℤ)).toNat

end

end A027920.P1122200757187859019

/-! ## A027920.P10521319839296432476

`A003056(A027918(n+4)+2*n)`
-/

namespace A027920.P10521319839296432476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A027918 (n + 4) + (2 * n : ℤ)).toNat

end

end A027920.P10521319839296432476

/-! ## A027920.P11545548267171389715

`A138373(A385177(n+2))`
-/

namespace A027920.P11545548267171389715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138373 (A385177 (n + 2)).toNat

end

end A027920.P11545548267171389715

/-! ## A027920.P4336664540100208771

`A049386(A002789(n+1))`
-/

namespace A027920.P4336664540100208771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049386 (A002789 (n + 1)).toNat

end

end A027920.P4336664540100208771

/-! ## A027920.P5428297476602858610

`A273859(A244240(n+1))`
-/

namespace A027920.P5428297476602858610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273859 (A244240 (n + 1 + 14)).toNat

end

end A027920.P5428297476602858610

/-!
# A027921: a(n) = least k such that 3rd elementary symmetric function of {1,2,...,k} >= 4th elementary symmetric function of {1,2,...,n}.

The programs for A027921, there is no canonical definition to state claims against.
-/

/-! ## A027921.P9213248716264277357

`round(A141214(n)^root(π, -3))`
-/

namespace A027921.P9213248716264277357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A141214 n : ℝ) ^ (Real.pi ^ (1 / (-3 : ℝ))))

end

end A027921.P9213248716264277357

/-! ## A027921.P7436409121667961153

`A000196(A112887(3*n+5)+A112873(2*n+1))`
-/

namespace A027921.P7436409121667961153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A112887 (3 * n + 5) + A112873 (2 * n + 1)).toNat

end

end A027921.P7436409121667961153

/-! ## A027921.P4723464263421287526

`A001462(∑{#}[A000217(2*n+3), A003849(#)])`
-/

namespace A027921.P4723464263421287526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (∑ k ∈ Finset.range (f1 n + 1).toNat, A003849 k).toNat

end

end A027921.P4723464263421287526

/-! ## A027921.P5649488586911276865

`A036042(A305498(n+1))+n`
-/

namespace A027921.P5649488586911276865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036042 (A305498 (n + 1)).toNat + (n : ℤ)

end

end A027921.P5649488586911276865

/-! ## A027921.P1846255261608034797

`A139338(A094019(n+1))`
-/

namespace A027921.P1846255261608034797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139338 (A094019 (n + 1)).toNat

end

end A027921.P1846255261608034797

/-!
# A027922: Least k such that 1+2+...+k >= 1^2 + 2^2 + ... + n^2.

The programs for A027922, the canonical program `A027922.P18366706613645388506` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027922 has offset 1).

The definition of A027922 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027922.P4246746085517978458

`round(sqrt(∑[2*(1+n)²]))`
-/

namespace A027922.P4246746085517978458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (1 + n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ))

end

end A027922.P4246746085517978458

namespace A027922

/-- `round(sqrt(∑[2*(1+n)²]))` -/
def P4246746085517978458.Spec : Prop :=
  ∀ n, P4246746085517978458.a n = A027922 (n + 1)

end A027922

/-! ## A027922.P18366706613645388506

`1+row(∑[(n+1)²]-1)`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027922

/-- `1+row(∑[(n+1)²]-1)` -/
def P18366706613645388506.Spec : Prop :=
  ∀ n, (P18366706613645388506.a n : ℤ) = A027922 (n + 1)

theorem P18366706613645388506.correct : P18366706613645388506.Spec := by
  intro n
  simp only [A027922, Nat.add_sub_cancel]

end A027922

/-! ## A027922.P10478743106751227547

`row(∑[(n+1)^2]-1)+1`
-/

namespace A027922.P10478743106751227547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1).toNat + 1

end

end A027922.P10478743106751227547

namespace A027922

/-- `row(∑[(n+1)^2]-1)+1` -/
def P10478743106751227547.Spec : Prop :=
  ∀ n, (P10478743106751227547.a n : ℤ) = A027922 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P10478743106751227547.correct : P10478743106751227547.Spec := by
  intro n
  simp only [A027922, Nat.add_sub_cancel, A027922.P10478743106751227547.f1, A027922.P10478743106751227547.a, A027922.P18366706613645388506.f1, A027922.P18366706613645388506.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A027922

/-! ## A027922.P781943895148153007

`lt[A065228(n), n+1]`
-/

namespace A027922.P781943895148153007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065228 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A027922.P781943895148153007

namespace A027922

/-- `lt[A065228(n), n+1]` -/
def P781943895148153007.Spec : Prop :=
  ∀ n, (P781943895148153007.a n : ℤ) = A027922 (n + 1)

end A027922

/-! ## A027922.P13829435691177791576

`A002024(∑[(n+1)²])`
-/

namespace A027922.P13829435691177791576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027922.P13829435691177791576

namespace A027922

/-- `A002024(∑[(n+1)²])` -/
def P13829435691177791576.Spec : Prop :=
  ∀ n, P13829435691177791576.a n = A027922 (n + 1)

end A027922

/-!
# A027923: a(n) = least k such that E{1,2,...,k} >= 1^2 + 2^2 + ... + n^2, where E = 2nd elementary symmetric function.

The programs for A027923, there is no canonical definition to state claims against.
-/

/-! ## A027923.P2595442517099184132

`A003056(A034463(n+1)+∑[A225687(n+1)])`
-/

namespace A027923.P2595442517099184132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225687 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A034463 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A027923.P2595442517099184132

/-! ## A027923.P4448299554411230852

`floor(sqrt(2*sqrt(n*A158381(2*n+3))+1))`
-/

namespace A027923.P4448299554411230852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 * Real.sqrt ((n : ℤ) * A158381 (2 * n + 3) : ℝ) + 1)⌋

end

end A027923.P4448299554411230852

/-! ## A027923.P7943818385276296741

`fp[log(A363417(n))]`
-/

namespace A027923.P7943818385276296741
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A363417 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A027923.P7943818385276296741

/-! ## A027923.P4639541169072155672

`fp[log(A399667(n+1))]`
-/

namespace A027923.P4639541169072155672
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A399667 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A027923.P4639541169072155672

/-! ## A027923.P14051636068078697473

`row(row(A008586(A002623(n))))`
-/

namespace A027923.P14051636068078697473
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.triRow (A008586 (A002623 n).toNat).toNat)

end

end A027923.P14051636068078697473

/-!
# A027924: a(n) = least k such that 1+2+...+k >= 1^3 + 2^3 + ... + n^3.

The programs for A027924, the canonical program `A027924.P14384980963376928318` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027924 has offset 1).

The definition of A027924 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027924.P14384980963376928318

`round(sqrt(1/2)*(n+1)*(n+2))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027924

/-- `round(sqrt(1/2)*(n+1)*(n+2))` -/
def P14384980963376928318.Spec : Prop :=
  ∀ n, P14384980963376928318.a n = A027924 (n + 1)

theorem P14384980963376928318.correct : P14384980963376928318.Spec := by
  intro n
  simp only [A027924, Nat.add_sub_cancel]

end A027924

/-! ## A027924.P575019413442256777

`round(sqrt(2)*C(n+2, 2))`
-/

namespace A027924.P575019413442256777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 : ℝ) * (Nat.choose (n + 2) 2 : ℝ))

end

end A027924.P575019413442256777

namespace A027924

/-- `round(sqrt(2)*C(n+2, 2))` -/
def P575019413442256777.Spec : Prop :=
  ∀ n, P575019413442256777.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P17036195841963952504

`round(sqrt(2*∑[xor(n, -1)]²))`
-/

namespace A027924.P17036195841963952504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℤ) : ℝ))

end

end A027924.P17036195841963952504

namespace A027924

/-- `round(sqrt(2*∑[xor(n, -1)]²))` -/
def P17036195841963952504.Spec : Prop :=
  ∀ n, P17036195841963952504.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P5089753179989718631

`row(∑[1+n]²-1)+1`
-/

namespace A027924.P5089753179989718631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - 1).toNat + 1

end

end A027924.P5089753179989718631

namespace A027924

/-- `row(∑[1+n]²-1)+1` -/
def P5089753179989718631.Spec : Prop :=
  ∀ n, (P5089753179989718631.a n : ℤ) = A027924 (n + 1)

end A027924

/-! ## A027924.P8400481772949746038

`round(lcm(2+n, n+1)/sqrt(2))`
-/

namespace A027924.P8400481772949746038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lcm (2 + n) (n + 1) : ℝ) / Real.sqrt (2 : ℝ))

end

end A027924.P8400481772949746038

namespace A027924

/-- `round(lcm(2+n, n+1)/sqrt(2))` -/
def P8400481772949746038.Spec : Prop :=
  ∀ n, P8400481772949746038.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P10890163318839863847

`ceil(floor(2*C(n+2, 2)*sqrt(2))/2)`
-/

namespace A027924.P10890163318839863847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌊(2 * Nat.choose (n + 2) 2 : ℝ) * Real.sqrt (2 : ℝ)⌋ : ℚ) / 2⌉

end

end A027924.P10890163318839863847

namespace A027924

/-- `ceil(floor(2*C(n+2, 2)*sqrt(2))/2)` -/
def P10890163318839863847.Spec : Prop :=
  ∀ n, P10890163318839863847.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P15316995913143746703

`floor(∑[(A000007(n)/2+sqrt(2))*(n+1)])`
-/

namespace A027924.P15316995913143746703
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((A000007 n : ℚ) / 2 : ℝ) + Real.sqrt (2 : ℝ)) * (n + 1 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A027924.P15316995913143746703

namespace A027924

/-- `floor(∑[(A000007(n)/2+sqrt(2))*(n+1)])` -/
def P15316995913143746703.Spec : Prop :=
  ∀ n, P15316995913143746703.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P905863030431135100

`A022846(∑[n+1])`
-/

namespace A027924.P905863030431135100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022846 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027924.P905863030431135100

namespace A027924

/-- `A022846(∑[n+1])` -/
def P905863030431135100.Spec : Prop :=
  ∀ n, P905863030431135100.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P13718413808196153472

`floor(A198263(∑[n+1])/2)`
-/

namespace A027924.P13718413808196153472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A198263 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 2⌋

end

end A027924.P13718413808196153472

namespace A027924

/-- `floor(A198263(∑[n+1])/2)` -/
def P13718413808196153472.Spec : Prop :=
  ∀ n, P13718413808196153472.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P18332802515657655017

`ceil(A022842(∑[n+1])/2)`
-/

namespace A027924.P18332802515657655017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A022842 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 2⌉

end

end A027924.P18332802515657655017

namespace A027924

/-- `ceil(A022842(∑[n+1])/2)` -/
def P18332802515657655017.Spec : Prop :=
  ∀ n, P18332802515657655017.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P2095593289513197609

`A184622(∑[n+1]+2)-2`
-/

namespace A027924.P2095593289513197609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184622 (∑ j ∈ Finset.range (n + 1), f1 j + 2) - 2

end

end A027924.P2095593289513197609

namespace A027924

/-- `A184622(∑[n+1]+2)-2` -/
def P2095593289513197609.Spec : Prop :=
  ∀ n, P2095593289513197609.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P10535871536427882090

`record[A022846(C(n, 2)-n+1)]`
-/

namespace A027924.P10535871536427882090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022846 ((Nat.choose n 2 : ℤ) - (n : ℤ) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027924.P10535871536427882090

namespace A027924

/-- `record[A022846(C(n, 2)-n+1)]` -/
def P10535871536427882090.Spec : Prop :=
  ∀ n, P10535871536427882090.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P8846323051444793314

`A003153(∑[n+1])-∑[n+1]`
-/

namespace A027924.P8846323051444793314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003153 (∑ j ∈ Finset.range (n + 1), f1 j) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A027924.P8846323051444793314

namespace A027924

/-- `A003153(∑[n+1])-∑[n+1]` -/
def P8846323051444793314.Spec : Prop :=
  ∀ n, P8846323051444793314.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P5645829321671660638

`record[A022846(A008795(n))]`
-/

namespace A027924.P5645829321671660638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022846 (A008795 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027924.P5645829321671660638

namespace A027924

/-- `record[A022846(A008795(n))]` -/
def P5645829321671660638.Spec : Prop :=
  ∀ n, P5645829321671660638.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P18368631565888735595

`record[A022846(A025796(n))]`
-/

namespace A027924.P18368631565888735595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022846 (A025796 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027924.P18368631565888735595

namespace A027924

/-- `record[A022846(A025796(n))]` -/
def P18368631565888735595.Spec : Prop :=
  ∀ n, P18368631565888735595.a n = A027924 (n + 1)

end A027924

/-! ## A027924.P13817017550307751601

`record[A022846(A038722(n+1))]`
-/

namespace A027924.P13817017550307751601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022846 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027924.P13817017550307751601

namespace A027924

/-- `record[A022846(A038722(n+1))]` -/
def P13817017550307751601.Spec : Prop :=
  ∀ n, P13817017550307751601.a n = A027924 (n + 1)

end A027924

/-!
# A027925: a(n) = least k such that E{1,2,...,k} >= 1^3 + 2^3 + ... + n^3, where E = 2nd elementary symmetric function.

The programs for A027925, the canonical program `A027925.P13465229352086100905` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027925 has offset 1).

The definition of A027925 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027925.P6174057573775141580

`floor(log(A001642(2*n+1)))+1`
-/

namespace A027925.P6174057573775141580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (A001642 (2 * n + 1) : ℝ)⌋ + 1

end

end A027925.P6174057573775141580

namespace A027925

/-- `floor(log(A001642(2*n+1)))+1` -/
def P6174057573775141580.Spec : Prop :=
  ∀ n, P6174057573775141580.a n = A027925 (n + 1)

end A027925

/-! ## A027925.P4962523694260260957

`floor(log(∑{d}[2*n+1, #*A060167(#)]))+1`
-/

namespace A027925.P4962523694260260957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log ((∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A060167 d : ℤ) : ℝ)⌋ + 1

end

end A027925.P4962523694260260957

namespace A027925

/-- `floor(log(∑{d}[2*n+1, #*A060167(#)]))+1` -/
def P4962523694260260957.Spec : Prop :=
  ∀ n, P4962523694260260957.a n = A027925 (n + 1)

end A027925

/-! ## A027925.P13465229352086100905

`A172471(∑[A001953(n)+1])`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027925

/-- `A172471(∑[A001953(n)+1])` -/
def P13465229352086100905.Spec : Prop :=
  ∀ n, P13465229352086100905.a n = A027925 (n + 1)

theorem P13465229352086100905.correct : P13465229352086100905.Spec := by
  intro n
  simp only [A027925, Nat.add_sub_cancel]

end A027925

/-! ## A027925.P12299883655717616229

`A003056(∑[A210357(2*(n+1))])`
-/

namespace A027925.P12299883655717616229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210357 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A027925.P12299883655717616229

namespace A027925

/-- `A003056(∑[A210357(2*(n+1))])` -/
def P12299883655717616229.Spec : Prop :=
  ∀ n, P12299883655717616229.a n = A027925 (n + 1)

end A027925

/-! ## A027925.P14015534409265362265

`ceil(sqrt(A285343(n²+1+n)))`
-/

namespace A027925.P14015534409265362265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A285343 (n ^ 2 + 1 + n) : ℝ)⌉

end

end A027925.P14015534409265362265

namespace A027925

/-- `ceil(sqrt(A285343(n²+1+n)))` -/
def P14015534409265362265.Spec : Prop :=
  ∀ n, P14015534409265362265.a n = A027925 (n + 1)

end A027925

/-! ## A027925.P2790758404337998522

`A003059(round(sqrt(A008514(n))))`
-/

namespace A027925.P2790758404337998522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (SequenceMachineLib.roundAway (Real.sqrt (A008514 n : ℝ))).toNat

end

end A027925.P2790758404337998522

namespace A027925

/-- `A003059(round(sqrt(A008514(n))))` -/
def P2790758404337998522.Spec : Prop :=
  ∀ n, P2790758404337998522.a n = A027925 (n + 1)

end A027925

/-!
# A027926: Triangular array T read by rows: T(n,0) = T(n,2n) = 1 for n >= 0; T(n,1) = 1 for n >= 1; T(n,k) = T(n-1,k-2) + T(n-1,k-1) for k = 2..2n-1, n >= 2.

The programs for A027926, there is no canonical definition to state claims against.
-/

/-! ## A027926.P14045620168161509536

`A162741(A020703(n+1))`
-/

namespace A027926.P14045620168161509536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162741 (A020703 (n + 1)).toNat

end

end A027926.P14045620168161509536

/-! ## A027926.P9845948916295528614

`A123736(A020703(1+n)+A000196(n))`
-/

namespace A027926.P9845948916295528614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123736 (A020703 (1 + n) + A000196 n).toNat

end

end A027926.P9845948916295528614

/-! ## A027926.P15042769885676385301

`A055801(2*C(floor(sqrt(n))+2, 2)+n)`
-/

namespace A027926.P15042769885676385301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055801 (2 * Nat.choose (Nat.sqrt n + 2) 2 + n)

end

end A027926.P15042769885676385301

/-! ## A027926.P12049152266639750066

`A358371(A092437(n+1))`
-/

namespace A027926.P12049152266639750066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358371 (A092437 (n + 1)).toNat

end

end A027926.P12049152266639750066

/-!
# A027927: Number of plane regions after drawing (in general position) a convex n-gon and all its diagonals.

The programs for A027927, the canonical program `A027927.P8470506974673547009` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027927 has offset 2).

The definition of A027927 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027927.P8470506974673547009

`1+C(n+2, 4)+C(n+1, 2)`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027927

/-- `1+C(n+2, 4)+C(n+1, 2)` -/
def P8470506974673547009.Spec : Prop :=
  ∀ n, (P8470506974673547009.a n : ℤ) = A027927 (n + 2)

theorem P8470506974673547009.correct : P8470506974673547009.Spec := by
  intro n
  simp only [A027927, Nat.add_sub_cancel]

end A027927

/-! ## A027927.P4916396926692022854

`ogf((1-3x+5x^2-3x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A027927.P4916396926692022854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 5, -3, 1] [1, -5, 10, -10, 5, -1] n

end

end A027927.P4916396926692022854

namespace A027927

/-- `ogf((1-3x+5x^2-3x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4916396926692022854.Spec : Prop :=
  ∀ n, P4916396926692022854.a n = A027927 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P4916396926692022854.correct : P4916396926692022854.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027927, Nat.add_sub_cancel, A027927.P4916396926692022854.a, A027927.P8470506974673547009.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A027927

/-! ## A027927.P14066186127080871114

`(n+2)*((n+2)^3-6*(n+2)²+23*(n+2)-42)/24+2`
-/

namespace A027927.P14066186127080871114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * (((n + 2) ^ 3 : ℤ) - (6 * (n + 2) ^ 2 : ℤ) + (23 * (n + 2) : ℤ) - 42) : ℚ) / 24 + 2

end

end A027927.P14066186127080871114

namespace A027927

/-- `(n+2)*((n+2)^3-6*(n+2)²+23*(n+2)-42)/24+2` -/
def P14066186127080871114.Spec : Prop :=
  ∀ n, P14066186127080871114.a n = (A027927 (n + 2) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14066186127080871114.correct : P14066186127080871114.Spec := by
  intro n
  simp only [A027927, Nat.add_sub_cancel, A027927.P14066186127080871114.a, A027927.P8470506974673547009.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027927

/-! ## A027927.P4398799928085911019

`1/6*A152950(n+1)*A152948(n+2)`
-/

namespace A027927.P4398799928085911019
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 6 * (A152950 (n + 1) : ℚ) * (A152948 (n + 2) : ℚ)

end

end A027927.P4398799928085911019

namespace A027927

/-- `1/6*A152950(n+1)*A152948(n+2)` -/
def P4398799928085911019.Spec : Prop :=
  ∀ n, P4398799928085911019.a n = (A027927 (n + 2) : ℚ)

end A027927

/-! ## A027927.P2707682670340562662

`C(∑[n]+3, 2)/3`
-/

namespace A027927.P2707682670340562662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j + 3) 2 : ℚ) / 3

end

end A027927.P2707682670340562662

namespace A027927

/-- `C(∑[n]+3, 2)/3` -/
def P2707682670340562662.Spec : Prop :=
  ∀ n, P2707682670340562662.a n = (A027927 (n + 2) : ℚ)

end A027927

/-! ## A027927.P730739472371445900

`∑[∑[C(n, 2)]+n]+1`
-/

namespace A027927.P730739472371445900
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A027927.P730739472371445900

namespace A027927

/-- `∑[∑[C(n, 2)]+n]+1` -/
def P730739472371445900.Spec : Prop :=
  ∀ n, (P730739472371445900.a n : ℤ) = A027927 (n + 2)

/-- Found by the tactic `offset_window_closers`. -/
theorem P730739472371445900.correct : P730739472371445900.Spec := by
  sequence_tactic Tactics.offset_window_closers [A027927] [A027927.P730739472371445900.f2, A027927.P730739472371445900.f1, A027927.P730739472371445900.a, A027927.P8470506974673547009.a] []

end A027927

/-! ## A027927.P12575559376279120679

`∑[∑[a(n-1)+n-1]]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A027927.P12575559376279120679
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n f2 =>
  f2 (n - 1) + ((n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027927.P12575559376279120679

namespace A027927

/-- `∑[∑[a(n-1)+n-1]]` -/
def P12575559376279120679.Spec : Prop :=
  ∀ n, P12575559376279120679.a n = A027927 (n + 2)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12575559376279120679.correct : P12575559376279120679.Spec := by
  sequence_tactic Tactics.offset_window_closers [A027927] [A027927.P12575559376279120679.f2, A027927.P12575559376279120679.f1, A027927.P12575559376279120679.a, A027927.P8470506974673547009.a] []

end A027927

/-! ## A027927.P10595256132497255298

`∑[∑[n-(1-a(n-1))]]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A027927.P10595256132497255298
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n f2 =>
  (n : ℤ) - (1 - f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027927.P10595256132497255298

namespace A027927

/-- `∑[∑[n-(1-a(n-1))]]` -/
def P10595256132497255298.Spec : Prop :=
  ∀ n, P10595256132497255298.a n = A027927 (n + 2)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10595256132497255298.correct : P10595256132497255298.Spec := by
  sequence_tactic Tactics.offset_window_closers [A027927] [A027927.P10595256132497255298.f2, A027927.P10595256132497255298.f1, A027927.P10595256132497255298.a, A027927.P8470506974673547009.a] []

end A027927

/-! ## A027927.P4323865120293065843

`(A008498(n)+4)/5`
-/

namespace A027927.P4323865120293065843
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008498 n + 4 : ℚ) / 5

end

end A027927.P4323865120293065843

namespace A027927

/-- `(A008498(n)+4)/5` -/
def P4323865120293065843.Spec : Prop :=
  ∀ n, P4323865120293065843.a n = (A027927 (n + 2) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4323865120293065843.correct : P4323865120293065843.Spec := by
  intro n
  simp only [A027927, Nat.add_sub_cancel, A027927.P4323865120293065843.a, A027927.P8470506974673547009.a, A008498, A008498.P8566296902789686221.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027927

/-! ## A027927.P7750911794305401015

`∑[A003600(n)-∑[n]]`
-/

namespace A027927.P7750911794305401015
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003600 n - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027927.P7750911794305401015

namespace A027927

/-- `∑[A003600(n)-∑[n]]` -/
def P7750911794305401015.Spec : Prop :=
  ∀ n, P7750911794305401015.a n = A027927 (n + 2)

end A027927

/-! ## A027927.P3575508698202990258

`∑[∑[A238531(n)]-n]`
-/

namespace A027927.P3575508698202990258
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238531 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027927.P3575508698202990258

namespace A027927

/-- `∑[∑[A238531(n)]-n]` -/
def P3575508698202990258.Spec : Prop :=
  ∀ n, P3575508698202990258.a n = A027927 (n + 2)

end A027927

/-! ## A027927.P8307747178209296864

`A055804(2*n+5)`
-/

namespace A027927.P8307747178209296864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055804 (2 * n + 5)

end

end A027927.P8307747178209296864

namespace A027927

/-- `A055804(2*n+5)` -/
def P8307747178209296864.Spec : Prop :=
  ∀ n, P8307747178209296864.a n = A027927 (n + 2)

end A027927

/-! ## A027927.P16222321789128738580

`∑[A055803(2*n+3)]`
-/

namespace A027927.P16222321789128738580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055803 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027927.P16222321789128738580

namespace A027927

/-- `∑[A055803(2*n+3)]` -/
def P16222321789128738580.Spec : Prop :=
  ∀ n, P16222321789128738580.a n = A027927 (n + 2)

end A027927

/-! ## A027927.P11474021713785410327

`∑[A255047(n)-A002663(n)]`
-/

namespace A027927.P11474021713785410327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n - A002663 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027927.P11474021713785410327

namespace A027927

/-- `∑[A255047(n)-A002663(n)]` -/
def P11474021713785410327.Spec : Prop :=
  ∀ n, P11474021713785410327.a n = A027927 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11474021713785410327.correct : P11474021713785410327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027927] [A027927.P11474021713785410327.f1, A027927.P11474021713785410327.a, A027927.P8470506974673547009.a] [A002663, A002663.P16035654248427437417.a, A255047, A255047.P15151361186674472798.a]

end A027927

/-! ## A027927.P1067426300194408093

`A000217(A000217(n)+2)/3`
-/

namespace A027927.P1067426300194408093
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000217 (A000217 n + 2).toNat : ℚ) / 3

end

end A027927.P1067426300194408093

namespace A027927

/-- `A000217(A000217(n)+2)/3` -/
def P1067426300194408093.Spec : Prop :=
  ∀ n, P1067426300194408093.a n = (A027927 (n + 2) : ℚ)

end A027927

/-! ## A027927.P2005844231547602882

`A001318(A096777(n+1))`
-/

namespace A027927.P2005844231547602882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 (A096777 (n + 1)).toNat

end

end A027927.P2005844231547602882

namespace A027927

/-- `A001318(A096777(n+1))` -/
def P2005844231547602882.Spec : Prop :=
  ∀ n, P2005844231547602882.a n = A027927 (n + 2)

end A027927

/-! ## A027927.P14343164212689576284

`A027626(∑[n])`
-/

namespace A027927.P14343164212689576284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027626 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027927.P14343164212689576284

namespace A027927

/-- `A027626(∑[n])` -/
def P14343164212689576284.Spec : Prop :=
  ∀ n, P14343164212689576284.a n = A027927 (n + 2)

end A027927

/-! ## A027927.P3704775740695464962

`A001840(∑[n]+1)`
-/

namespace A027927.P3704775740695464962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001840 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027927.P3704775740695464962

namespace A027927

/-- `A001840(∑[n]+1)` -/
def P3704775740695464962.Spec : Prop :=
  ∀ n, P3704775740695464962.a n = A027927 (n + 2)

end A027927

/-! ## A027927.P9210357635801555683

`A188623(∑[n]+1)`
-/

namespace A027927.P9210357635801555683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188623 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027927.P9210357635801555683

namespace A027927

/-- `A188623(∑[n]+1)` -/
def P9210357635801555683.Spec : Prop :=
  ∀ n, P9210357635801555683.a n = A027927 (n + 2)

end A027927

/-! ## A027927.P10491249784999906402

`A211004(∑[n]+1)`
-/

namespace A027927.P10491249784999906402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211004 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027927.P10491249784999906402

namespace A027927

/-- `A211004(∑[n]+1)` -/
def P10491249784999906402.Spec : Prop :=
  ∀ n, P10491249784999906402.a n = A027927 (n + 2)

end A027927

/-!
# A027928: a(n) = T(n, 2*n-5), T given by A027926.

The programs for A027928, the canonical program `A027928.P14965595465181621973` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027928 has offset 3).

The definition of A027928 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027928.P14965595465181621973

`ogf((1-3x+5x^2-3x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027928

/-- `ogf((1-3x+5x^2-3x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P14965595465181621973.Spec : Prop :=
  ∀ n, P14965595465181621973.a n = A027928 (n + 3)

theorem P14965595465181621973.correct : P14965595465181621973.Spec := by
  intro n
  simp only [A027928, Nat.add_sub_cancel]

end A027928

/-! ## A027928.P5891612510050957937

`(n+1)*((n+3)^4-8*(n+3)^3+39*(n+3)²-92*(n+3)+180)/120`
-/

namespace A027928.P5891612510050957937
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (((n + 3) ^ 4 : ℤ) - (8 * (n + 3) ^ 3 : ℤ) + (39 * (n + 3) ^ 2 : ℤ) - (92 * (n + 3) : ℤ) + 180) : ℚ) / 120

end

end A027928.P5891612510050957937

namespace A027928

/-- `(n+1)*((n+3)^4-8*(n+3)^3+39*(n+3)²-92*(n+3)+180)/120` -/
def P5891612510050957937.Spec : Prop :=
  ∀ n, P5891612510050957937.a n = (A027928 (n + 3) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5891612510050957937.correct : P5891612510050957937.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027928, Nat.add_sub_cancel, A027928.P5891612510050957937.a, A027928.P14965595465181621973.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A027928

/-! ## A027928.P16671161201051244754

`∑[C(3+∑[n], 2)/3]`
-/

namespace A027928.P16671161201051244754
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (3 + ∑ j ∈ Finset.range (n + 1), f2 j) 2 : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027928.P16671161201051244754

namespace A027928

/-- `∑[C(3+∑[n], 2)/3]` -/
def P16671161201051244754.Spec : Prop :=
  ∀ n, P16671161201051244754.a n = (A027928 (n + 3) : ℚ)

end A027928

/-! ## A027928.P16739264502091374425

`∑[∑[∑{#}[3, C(n, #)]]-n]`
-/

namespace A027928.P16739264502091374425
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f3 n + 1), Nat.choose n k

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027928.P16739264502091374425

namespace A027928

/-- `∑[∑[∑{#}[3, C(n, #)]]-n]` -/
def P16739264502091374425.Spec : Prop :=
  ∀ n, P16739264502091374425.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P8837924481202588496

`∑[∑[∑[C(n, 2)]+n]+1]`
-/

namespace A027928.P8837924481202588496
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027928.P8837924481202588496

namespace A027928

/-- `∑[∑[∑[C(n, 2)]+n]+1]` -/
def P8837924481202588496.Spec : Prop :=
  ∀ n, (P8837924481202588496.a n : ℤ) = A027928 (n + 3)

end A027928

/-! ## A027928.P16921975301387751755

`Δ[∑{#}[3, C(n+3-#, 6-2*#)]]`
-/

namespace A027928.P16921975301387751755
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), Nat.choose ((n + 3 : ℤ) - (k : ℤ)).toNat (6 - (2 * k : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A027928.P16921975301387751755

namespace A027928

/-- `Δ[∑{#}[3, C(n+3-#, 6-2*#)]]` -/
def P16921975301387751755.Spec : Prop :=
  ∀ n, P16921975301387751755.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P16256586638515498680

`∑[∑[n-1+a(n-1)]-1+a(n-1)]` with `a(0)=1`
-/

namespace A027928.P16256586638515498680
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  (n : ℤ) - 1 + f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1 + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027928.P16256586638515498680

namespace A027928

/-- `∑[∑[n-1+a(n-1)]-1+a(n-1)]` -/
def P16256586638515498680.Spec : Prop :=
  ∀ n, P16256586638515498680.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P16596439796599096941

`∑[A027927(n+2)]`
-/

namespace A027928.P16596439796599096941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027927 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027928.P16596439796599096941

namespace A027928

/-- `∑[A027927(n+2)]` -/
def P16596439796599096941.Spec : Prop :=
  ∀ n, P16596439796599096941.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P13344023297959366581

`A027660(n)-∑[n]`
-/

namespace A027928.P13344023297959366581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027660 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A027928.P13344023297959366581

namespace A027928

/-- `A027660(n)-∑[n]` -/
def P13344023297959366581.Spec : Prop :=
  ∀ n, P13344023297959366581.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P12369979246617204435

`∑[∑[A004006(n)]]+n+1`
-/

namespace A027928.P12369979246617204435
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004006 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A027928.P12369979246617204435

namespace A027928

/-- `∑[∑[A004006(n)]]+n+1` -/
def P12369979246617204435.Spec : Prop :=
  ∀ n, P12369979246617204435.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P4153734486266619712

`A134393(n+1)+∑[C(n, 4)]`
-/

namespace A027928.P4153734486266619712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134393 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A027928.P4153734486266619712

namespace A027928

/-- `A134393(n+1)+∑[C(n, 4)]` -/
def P4153734486266619712.Spec : Prop :=
  ∀ n, P4153734486266619712.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P14554540812173879121

`A154322(n)+A000292(n)`
-/

namespace A027928.P14554540812173879121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154322 n + A000292 n

end

end A027928.P14554540812173879121

namespace A027928

/-- `A154322(n)+A000292(n)` -/
def P14554540812173879121.Spec : Prop :=
  ∀ n, P14554540812173879121.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P7085656234925827701

`A161701(n)+A006007(n)`
-/

namespace A027928.P7085656234925827701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161701 n + A006007 n

end

end A027928.P7085656234925827701

namespace A027928

/-- `A161701(n)+A006007(n)` -/
def P7085656234925827701.Spec : Prop :=
  ∀ n, P7085656234925827701.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P11553859693180649436

`A042984(n)-A162668(n)`
-/

namespace A027928.P11553859693180649436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042984 n - A162668 n

end

end A027928.P11553859693180649436

namespace A027928

/-- `A042984(n)-A162668(n)` -/
def P11553859693180649436.Spec : Prop :=
  ∀ n, P11553859693180649436.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P5541015123737019948

`A161701(n)+∑[A033547(n)-n]`
-/

namespace A027928.P5541015123737019948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033547 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161701 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027928.P5541015123737019948

namespace A027928

/-- `A161701(n)+∑[A033547(n)-n]` -/
def P5541015123737019948.Spec : Prop :=
  ∀ n, P5541015123737019948.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P8054224070086580627

`A027660(n)+1+n-A000217(n+1)`
-/

namespace A027928.P8054224070086580627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027660 n + 1 + (n : ℤ) - A000217 (n + 1)

end

end A027928.P8054224070086580627

namespace A027928

/-- `A027660(n)+1+n-A000217(n+1)` -/
def P8054224070086580627.Spec : Prop :=
  ∀ n, P8054224070086580627.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P4860776586805484593

`A000292(n)+A145127(n)-∑[A000292(n)]`
-/

namespace A027928.P4860776586805484593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n + (A145127 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027928.P4860776586805484593

namespace A027928

/-- `A000292(n)+A145127(n)-∑[A000292(n)]` -/
def P4860776586805484593.Spec : Prop :=
  ∀ n, P4860776586805484593.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P13702907159362440764

`∑[A179865(n+1)+A145126(n)]-A145126(n)`
-/

namespace A027928.P13702907159362440764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179865 (n + 1) + A145126 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A145126 n

end

end A027928.P13702907159362440764

namespace A027928

/-- `∑[A179865(n+1)+A145126(n)]-A145126(n)` -/
def P13702907159362440764.Spec : Prop :=
  ∀ n, P13702907159362440764.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P6798694420972356129

`Δ[A027929(n+3)]`
-/

namespace A027928.P6798694420972356129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027929 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027928.P6798694420972356129

namespace A027928

/-- `Δ[A027929(n+3)]` -/
def P6798694420972356129.Spec : Prop :=
  ∀ n, P6798694420972356129.a n = A027928 (n + 3)

end A027928

/-! ## A027928.P14058374880330540168

`A134393(n+1)+A000389(n+1)`
-/

namespace A027928.P14058374880330540168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134393 (n + 1) + A000389 (n + 1)

end

end A027928.P14058374880330540168

namespace A027928

/-- `A134393(n+1)+A000389(n+1)` -/
def P14058374880330540168.Spec : Prop :=
  ∀ n, P14058374880330540168.a n = A027928 (n + 3)

end A027928

/-!
# A027929: a(n) = T(n, 2*n-6), T given by A027926.

The programs for A027929, the canonical program `A027929.P6239820118693458594` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027929 has offset 3).

The definition of A027929 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027929.P6239820118693458594

`∑{#}[3, C(n+3-#, 6-2*#)]`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027929

/-- `∑{#}[3, C(n+3-#, 6-2*#)]` -/
def P6239820118693458594.Spec : Prop :=
  ∀ n, (P6239820118693458594.a n : ℤ) = A027929 (n + 3)

theorem P6239820118693458594.correct : P6239820118693458594.Spec := by
  intro n
  simp only [A027929, Nat.add_sub_cancel]

end A027929

/-! ## A027929.P13621716266042499524

`ogf((1-5x+12x^2-15x^3+12x^4-5x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A027929.P13621716266042499524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 12, -15, 12, -5, 1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A027929.P13621716266042499524

namespace A027929

/-- `ogf((1-5x+12x^2-15x^3+12x^4-5x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P13621716266042499524.Spec : Prop :=
  ∀ n, P13621716266042499524.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P12688522285522700288

`A027928(n+2)+a(n-1)` with `a(0)=1`
-/

namespace A027929.P12688522285522700288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A027928 (n + 2) + a (n - 1)

end

end A027929.P12688522285522700288

namespace A027929

/-- `A027928(n+2)+a(n-1)` -/
def P12688522285522700288.Spec : Prop :=
  ∀ n, P12688522285522700288.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P1467759873999377019

`∑[∑[A000127(n+1)-n]]-n`
-/

namespace A027929.P1467759873999377019
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000127 (n + 1) - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A027929.P1467759873999377019

namespace A027929

/-- `∑[∑[A000127(n+1)-n]]-n` -/
def P1467759873999377019.Spec : Prop :=
  ∀ n, P1467759873999377019.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P10180849020830870900

`∑[A027928(n+3)]+1-A027928(n+3)`
-/

namespace A027929.P10180849020830870900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027928 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A027928 (n + 3))

end

end A027929.P10180849020830870900

namespace A027929

/-- `∑[A027928(n+3)]+1-A027928(n+3)` -/
def P10180849020830870900.Spec : Prop :=
  ∀ n, P10180849020830870900.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P681971461253246038

`∑[∑[A006522(n+1)]+n]+1`
-/

namespace A027929.P681971461253246038
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006522 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A027929.P681971461253246038

namespace A027929

/-- `∑[∑[A006522(n+1)]+n]+1` -/
def P681971461253246038.Spec : Prop :=
  ∀ n, P681971461253246038.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P8316116786135042509

`∑[∑[A000332(n+1)+C(n, 2)+1]-1]+1`
-/

namespace A027929.P8316116786135042509
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (n + 1) + (Nat.choose n 2 + 1 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A027929.P8316116786135042509

namespace A027929

/-- `∑[∑[A000332(n+1)+C(n, 2)+1]-1]+1` -/
def P8316116786135042509.Spec : Prop :=
  ∀ n, P8316116786135042509.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P1923313787307504907

`Δ[A027930(n+4)]-A027928(n+3)`
-/

namespace A027929.P1923313787307504907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027930 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A027928 (n + 3)

end

end A027929.P1923313787307504907

namespace A027929

/-- `Δ[A027930(n+4)]-A027928(n+3)` -/
def P1923313787307504907.Spec : Prop :=
  ∀ n, P1923313787307504907.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P16101353925801075521

`A027930(n+5)-(A027930(n+4)+A027928(n+3))`
-/

namespace A027929.P16101353925801075521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027930 (n + 5) - (A027930 (n + 4) + A027928 (n + 3))

end

end A027929.P16101353925801075521

namespace A027929

/-- `A027930(n+5)-(A027930(n+4)+A027928(n+3))` -/
def P16101353925801075521.Spec : Prop :=
  ∀ n, P16101353925801075521.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P13433840552515751885

`A055806(2*n+7)`
-/

namespace A027929.P13433840552515751885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055806 (2 * n + 7)

end

end A027929.P13433840552515751885

namespace A027929

/-- `A055806(2*n+7)` -/
def P13433840552515751885.Spec : Prop :=
  ∀ n, P13433840552515751885.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P9670983885672193332

`∑[A055805(2*n+5)]`
-/

namespace A027929.P9670983885672193332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055805 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027929.P9670983885672193332

namespace A027929

/-- `∑[A055805(2*n+5)]` -/
def P9670983885672193332.Spec : Prop :=
  ∀ n, P9670983885672193332.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P5954211472881285473

`record[A055806(n+6)^(n%2)]`
-/

namespace A027929.P5954211472881285473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055806 (n + 6) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027929.P5954211472881285473

namespace A027929

/-- `record[A055806(n+6)^(n%2)]` -/
def P5954211472881285473.Spec : Prop :=
  ∀ n, P5954211472881285473.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P8553932337034329032

`A115567(n+2)-A053436(2*n+1)`
-/

namespace A027929.P8553932337034329032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115567 (n + 2) - A053436 (2 * n + 1)

end

end A027929.P8553932337034329032

namespace A027929

/-- `A115567(n+2)-A053436(2*n+1)` -/
def P8553932337034329032.Spec : Prop :=
  ∀ n, P8553932337034329032.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P1081802227601559026

`A210215(∑[n+3])`
-/

namespace A027929.P1081802227601559026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210215 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027929.P1081802227601559026

namespace A027929

/-- `A210215(∑[n+3])` -/
def P1081802227601559026.Spec : Prop :=
  ∀ n, P1081802227601559026.a n = A027929 (n + 3)

end A027929

/-! ## A027929.P1065470315508916551

`A027935(∑[n+3]+n+3)`
-/

namespace A027929.P1065470315508916551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027935 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A027929.P1065470315508916551

namespace A027929

/-- `A027935(∑[n+3]+n+3)` -/
def P1065470315508916551.Spec : Prop :=
  ∀ n, P1065470315508916551.a n = A027929 (n + 3)

end A027929

/-!
# A027930: a(n) = T(n, 2*n-7), T given by A027926.

The programs for A027930, the canonical program `A027930.P14010890354957631076` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027930 has offset 4).

The definition of A027930 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027930.P14010890354957631076

`ogf((1-5x+12x^2-15x^3+12x^4-5x^5+x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027930

/-- `ogf((1-5x+12x^2-15x^3+12x^4-5x^5+x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P14010890354957631076.Spec : Prop :=
  ∀ n, P14010890354957631076.a n = A027930 (n + 4)

theorem P14010890354957631076.correct : P14010890354957631076.Spec := by
  intro n
  simp only [A027930, Nat.add_sub_cancel]

end A027930

/-! ## A027930.P11661241877142126632

`∑[∑{#}[3, C(n+3-#, 6-2*#)]]`
-/

namespace A027930.P11661241877142126632
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), Nat.choose ((n + 3 : ℤ) - (k : ℤ)).toNat (6 - (2 * k : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027930.P11661241877142126632

namespace A027930

/-- `∑[∑{#}[3, C(n+3-#, 6-2*#)]]` -/
def P11661241877142126632.Spec : Prop :=
  ∀ n, (P11661241877142126632.a n : ℤ) = A027930 (n + 4)

end A027930

/-! ## A027930.P3916725729206552347

`∑[A027929(3+n)]`
-/

namespace A027930.P3916725729206552347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027929 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027930.P3916725729206552347

namespace A027930

/-- `∑[A027929(3+n)]` -/
def P3916725729206552347.Spec : Prop :=
  ∀ n, P3916725729206552347.a n = A027930 (n + 4)

end A027930

/-! ## A027930.P5841120078368003344

`Δ[A027931(n+4)]`
-/

namespace A027930.P5841120078368003344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027931 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027930.P5841120078368003344

namespace A027930

/-- `Δ[A027931(n+4)]` -/
def P5841120078368003344.Spec : Prop :=
  ∀ n, P5841120078368003344.a n = A027930 (n + 4)

end A027930

/-! ## A027930.P15051937837758280694

`A027931(n+5)-A027931(n+4)`
-/

namespace A027930.P15051937837758280694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027931 (n + 5) - A027931 (n + 4)

end

end A027930.P15051937837758280694

namespace A027930

/-- `A027931(n+5)-A027931(n+4)` -/
def P15051937837758280694.Spec : Prop :=
  ∀ n, P15051937837758280694.a n = A027930 (n + 4)

end A027930

/-! ## A027930.P4460070665508531367

`∑[A055806(2*n+7)]`
-/

namespace A027930.P4460070665508531367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055806 (2 * n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027930.P4460070665508531367

namespace A027930

/-- `∑[A055806(2*n+7)]` -/
def P4460070665508531367.Spec : Prop :=
  ∀ n, P4460070665508531367.a n = A027930 (n + 4)

end A027930

/-! ## A027930.P3094243552977743845

`∑[∑[A055805(2*n+5)]]`
-/

namespace A027930.P3094243552977743845
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055805 (2 * n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027930.P3094243552977743845

namespace A027930

/-- `∑[∑[A055805(2*n+5)]]` -/
def P3094243552977743845.Spec : Prop :=
  ∀ n, P3094243552977743845.a n = A027930 (n + 4)

end A027930

/-! ## A027930.P17543579736791789764

`∑[A210215(∑[n+3])]`
-/

namespace A027930.P17543579736791789764
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210215 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027930.P17543579736791789764

namespace A027930

/-- `∑[A210215(∑[n+3])]` -/
def P17543579736791789764.Spec : Prop :=
  ∀ n, P17543579736791789764.a n = A027930 (n + 4)

end A027930

/-! ## A027930.P9643269783059217244

`∑[∑[A027926((n+3)²-6)]]`
-/

namespace A027930.P9643269783059217244
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027926 ((n + 3) ^ 2 - 6)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027930.P9643269783059217244

namespace A027930

/-- `∑[∑[A027926((n+3)²-6)]]` -/
def P9643269783059217244.Spec : Prop :=
  ∀ n, P9643269783059217244.a n = A027930 (n + 4)

end A027930

/-! ## A027930.P7955614419387619788

`A055800(A187989(n+2))`
-/

namespace A027930.P7955614419387619788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055800 (A187989 (n + 2)).toNat

end

end A027930.P7955614419387619788

namespace A027930

/-- `A055800(A187989(n+2))` -/
def P7955614419387619788.Spec : Prop :=
  ∀ n, P7955614419387619788.a n = A027930 (n + 4)

end A027930

/-!
# A027931: T(n, 2n-8), T given by A027926.

The programs for A027931, the canonical program `A027931.P1513704635559234304` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027931 has offset 4).

The definition of A027931 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027931.P1513704635559234304

`∑{#}[4, C(n+4-#, 8-2*#)]`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027931

/-- `∑{#}[4, C(n+4-#, 8-2*#)]` -/
def P1513704635559234304.Spec : Prop :=
  ∀ n, (P1513704635559234304.a n : ℤ) = A027931 (n + 4)

theorem P1513704635559234304.correct : P1513704635559234304.Spec := by
  intro n
  simp only [A027931, Nat.add_sub_cancel]

end A027931

/-! ## A027931.P3928742007627635557

`ogf((1-7x+23x^2-44x^3+55x^4-44x^5+23x^6-7x^7+x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`
-/

namespace A027931.P3928742007627635557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7, 23, -44, 55, -44, 23, -7, 1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] n

end

end A027931.P3928742007627635557

namespace A027931

/-- `ogf((1-7x+23x^2-44x^3+55x^4-44x^5+23x^6-7x^7+x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P3928742007627635557.Spec : Prop :=
  ∀ n, P3928742007627635557.a n = A027931 (n + 4)

end A027931

/-! ## A027931.P1336290053932205075

`A027930(n+3)+a(n-1)` with `a(0)=1`
-/

namespace A027931.P1336290053932205075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A027930 (n + 3) + a (n - 1)

end

end A027931.P1336290053932205075

namespace A027931

/-- `A027930(n+3)+a(n-1)` -/
def P1336290053932205075.Spec : Prop :=
  ∀ n, P1336290053932205075.a n = A027931 (n + 4)

end A027931

/-! ## A027931.P8383339183744069356

`∑[A027930(3+A004277(n)-n)]`
-/

namespace A027931.P8383339183744069356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027930 (3 + (A004277 n - (n : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027931.P8383339183744069356

namespace A027931

/-- `∑[A027930(3+A004277(n)-n)]` -/
def P8383339183744069356.Spec : Prop :=
  ∀ n, P8383339183744069356.a n = A027931 (n + 4)

end A027931

/-! ## A027931.P4229701880130188619

`∑[A027930(3+gcd(n, A004277(n)))]`
-/

namespace A027931.P4229701880130188619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027930 (3 + Int.gcd (n : ℤ) (A004277 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027931.P4229701880130188619

namespace A027931

/-- `∑[A027930(3+gcd(n, A004277(n)))]` -/
def P4229701880130188619.Spec : Prop :=
  ∀ n, P4229701880130188619.a n = A027931 (n + 4)

end A027931

/-! ## A027931.P1877777319778191666

`∑[A027930(n+4)]+1-A027930(n+4)`
-/

namespace A027931.P1877777319778191666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027930 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A027930 (n + 4))

end

end A027931.P1877777319778191666

namespace A027931

/-- `∑[A027930(n+4)]+1-A027930(n+4)` -/
def P1877777319778191666.Spec : Prop :=
  ∀ n, P1877777319778191666.a n = A027931 (n + 4)

end A027931

/-! ## A027931.P9621057430206575545

`Δ[A027932(n+5)]-A027930(n+4)`
-/

namespace A027931.P9621057430206575545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027932 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A027930 (n + 4)

end

end A027931.P9621057430206575545

namespace A027931

/-- `Δ[A027932(n+5)]-A027930(n+4)` -/
def P9621057430206575545.Spec : Prop :=
  ∀ n, P9621057430206575545.a n = A027931 (n + 4)

end A027931

/-! ## A027931.P8998470720657869951

`Δ[A027932(n+5)]-∑[A027929(n+3)]`
-/

namespace A027931.P8998470720657869951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027932 (n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027929 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A027931.P8998470720657869951

namespace A027931

/-- `Δ[A027932(n+5)]-∑[A027929(n+3)]` -/
def P8998470720657869951.Spec : Prop :=
  ∀ n, P8998470720657869951.a n = A027931 (n + 4)

end A027931

/-! ## A027931.P9934441849078561116

`A027932(n+6)-(A027932(n+5)+A027930(n+4))`
-/

namespace A027931.P9934441849078561116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027932 (n + 6) - (A027932 (n + 5) + A027930 (n + 4))

end

end A027931.P9934441849078561116

namespace A027931

/-- `A027932(n+6)-(A027932(n+5)+A027930(n+4))` -/
def P9934441849078561116.Spec : Prop :=
  ∀ n, P9934441849078561116.a n = A027931 (n + 4)

end A027931

/-! ## A027931.P19903597289924369

`∑[A027948(∑[n+4]+1)]`
-/

namespace A027931.P19903597289924369
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027948 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027931.P19903597289924369

namespace A027931

/-- `∑[A027948(∑[n+4]+1)]` -/
def P19903597289924369.Spec : Prop :=
  ∀ n, P19903597289924369.a n = A027931 (n + 4)

end A027931

/-! ## A027931.P4403560355084524986

`A210215(∑[n+3]+n+3)`
-/

namespace A027931.P4403560355084524986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210215 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A027931.P4403560355084524986

namespace A027931

/-- `A210215(∑[n+3]+n+3)` -/
def P4403560355084524986.Spec : Prop :=
  ∀ n, P4403560355084524986.a n = A027931 (n + 4)

end A027931

/-! ## A027931.P8054288416859884627

`A027935(∑[n+5]+5)`
-/

namespace A027931.P8054288416859884627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027935 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A027931.P8054288416859884627

namespace A027931

/-- `A027935(∑[n+5]+5)` -/
def P8054288416859884627.Spec : Prop :=
  ∀ n, P8054288416859884627.a n = A027931 (n + 4)

end A027931

/-!
# A027932: T(n, 2n-9), T given by A027926.

The programs for A027932, the canonical program `A027932.P16948340074831285023` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027932 has offset 5).

The definition of A027932 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027932.P16948340074831285023

`∑{#}[4, C(n+5-#, 9-2*#)]`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027932

/-- `∑{#}[4, C(n+5-#, 9-2*#)]` -/
def P16948340074831285023.Spec : Prop :=
  ∀ n, (P16948340074831285023.a n : ℤ) = A027932 (n + 5)

theorem P16948340074831285023.correct : P16948340074831285023.Spec := by
  intro n
  simp only [A027932, Nat.add_sub_cancel]

end A027932

/-! ## A027932.P4005646924924576482

`ogf((1-7x+23x^2-44x^3+55x^4-44x^5+23x^6-7x^7+x^8)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`
-/

namespace A027932.P4005646924924576482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7, 23, -44, 55, -44, 23, -7, 1] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] n

end

end A027932.P4005646924924576482

namespace A027932

/-- `ogf((1-7x+23x^2-44x^3+55x^4-44x^5+23x^6-7x^7+x^8)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P4005646924924576482.Spec : Prop :=
  ∀ n, P4005646924924576482.a n = A027932 (n + 5)

end A027932

/-! ## A027932.P4467083387623775547

`∑[A027931(4+n)]`
-/

namespace A027932.P4467083387623775547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027931 (4 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027932.P4467083387623775547

namespace A027932

/-- `∑[A027931(4+n)]` -/
def P4467083387623775547.Spec : Prop :=
  ∀ n, P4467083387623775547.a n = A027932 (n + 5)

end A027932

/-! ## A027932.P17766971854455852849

`A027931(n+4)+a(n-1)` with `a(0)=1`
-/

namespace A027932.P17766971854455852849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A027931 (n + 4) + a (n - 1)

end

end A027932.P17766971854455852849

namespace A027932

/-- `A027931(n+4)+a(n-1)` -/
def P17766971854455852849.Spec : Prop :=
  ∀ n, P17766971854455852849.a n = A027932 (n + 5)

end A027932

/-! ## A027932.P2756952930959493757

`∑[A027930(n+3)+a(n-1)]` with `a(0)=1`
-/

namespace A027932.P2756952930959493757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A027930 (n + 3) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027932.P2756952930959493757

namespace A027932

/-- `∑[A027930(n+3)+a(n-1)]` -/
def P2756952930959493757.Spec : Prop :=
  ∀ n, P2756952930959493757.a n = A027932 (n + 5)

end A027932

/-! ## A027932.P14468212080020114892

`A027971(n+5)-2*A027931(n+4)`
-/

namespace A027932.P14468212080020114892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027971 (n + 5) - 2 * A027931 (n + 4)

end

end A027932.P14468212080020114892

namespace A027932

/-- `A027971(n+5)-2*A027931(n+4)` -/
def P14468212080020114892.Spec : Prop :=
  ∀ n, P14468212080020114892.a n = A027932 (n + 5)

end A027932

/-! ## A027932.P10852389110602156871

`Δ[A027933(n+5)]`
-/

namespace A027932.P10852389110602156871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027933 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027932.P10852389110602156871

namespace A027932

/-- `Δ[A027933(n+5)]` -/
def P10852389110602156871.Spec : Prop :=
  ∀ n, P10852389110602156871.a n = A027932 (n + 5)

end A027932

/-! ## A027932.P8171269268322361309

`A027933(n+6)-A027933(n+5)`
-/

namespace A027932.P8171269268322361309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027933 (n + 6) - A027933 (n + 5)

end

end A027932.P8171269268322361309

namespace A027932

/-- `A027933(n+6)-A027933(n+5)` -/
def P8171269268322361309.Spec : Prop :=
  ∀ n, P8171269268322361309.a n = A027932 (n + 5)

end A027932

/-! ## A027932.P2952769356979752975

`A027948((n+4)²-∑[n+1])`
-/

namespace A027932.P2952769356979752975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027948 ((n + 4) ^ 2 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027932.P2952769356979752975

namespace A027932

/-- `A027948((n+4)²-∑[n+1])` -/
def P2952769356979752975.Spec : Prop :=
  ∀ n, P2952769356979752975.a n = A027932 (n + 5)

end A027932

/-! ## A027932.P5761811979752449113

`Δ[A027935(Δ[A023551(n+1)])]`
-/

namespace A027932.P5761811979752449113
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023551 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027935 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027932.P5761811979752449113

namespace A027932

/-- `Δ[A027935(Δ[A023551(n+1)])]` -/
def P5761811979752449113.Spec : Prop :=
  ∀ n, P5761811979752449113.a n = A027932 (n + 5)

end A027932

/-!
# A027933: a(n) = T(n, 2*n-10), T given by A027926.

The programs for A027933, the canonical program `A027933.P4317231577126558744` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027933 has offset 5).

The definition of A027933 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027933.P4317231577126558744

`∑{#}[5, C(n+5-#, 10-2*#)]`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027933

/-- `∑{#}[5, C(n+5-#, 10-2*#)]` -/
def P4317231577126558744.Spec : Prop :=
  ∀ n, (P4317231577126558744.a n : ℤ) = A027933 (n + 5)

theorem P4317231577126558744.correct : P4317231577126558744.Spec := by
  intro n
  simp only [A027933, Nat.add_sub_cancel]

end A027933

/-! ## A027933.P14597996548226630620

`ogf((1-9x+38x^2-97x^3+166x^4-197x^5+166x^6-97x^7+38x^8-9x^9+x^10)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))`
-/

namespace A027933.P14597996548226630620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -9, 38, -97, 166, -197, 166, -97, 38, -9, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] n

end

end A027933.P14597996548226630620

namespace A027933

/-- `ogf((1-9x+38x^2-97x^3+166x^4-197x^5+166x^6-97x^7+38x^8-9x^9+x^10)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))` -/
def P14597996548226630620.Spec : Prop :=
  ∀ n, P14597996548226630620.a n = A027933 (n + 5)

end A027933

/-! ## A027933.P2138915729023418697

`A027932(n+4)+a(n-1)` with `a(0)=1`
-/

namespace A027933.P2138915729023418697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A027932 (n + 4) + a (n - 1)

end

end A027933.P2138915729023418697

namespace A027933

/-- `A027932(n+4)+a(n-1)` -/
def P2138915729023418697.Spec : Prop :=
  ∀ n, P2138915729023418697.a n = A027933 (n + 5)

end A027933

/-! ## A027933.P8567307840901537347

`∑[A027932(round(sqrt(n²+1))+4)]`
-/

namespace A027933.P8567307840901537347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027932 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ)) + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027933.P8567307840901537347

namespace A027933

/-- `∑[A027932(round(sqrt(n²+1))+4)]` -/
def P8567307840901537347.Spec : Prop :=
  ∀ n, P8567307840901537347.a n = A027933 (n + 5)

end A027933

/-! ## A027933.P9998186669039536554

`∑[A027932(n+5)]+1-A027932(n+5)`
-/

namespace A027933.P9998186669039536554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027932 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A027932 (n + 5))

end

end A027933.P9998186669039536554

namespace A027933

/-- `∑[A027932(n+5)]+1-A027932(n+5)` -/
def P9998186669039536554.Spec : Prop :=
  ∀ n, P9998186669039536554.a n = A027933 (n + 5)

end A027933

/-! ## A027933.P2077533732917189343

`record[A027935(A055999(n))]`
-/

namespace A027933.P2077533732917189343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027935 (A055999 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027933.P2077533732917189343

namespace A027933

/-- `record[A027935(A055999(n))]` -/
def P2077533732917189343.Spec : Prop :=
  ∀ n, P2077533732917189343.a n = A027933 (n + 5)

end A027933

/-! ## A027933.P5586586011595696496

`A027935(A055999(n+3))`
-/

namespace A027933.P5586586011595696496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027935 (A055999 (n + 3)).toNat

end

end A027933.P5586586011595696496

namespace A027933

/-- `A027935(A055999(n+3))` -/
def P5586586011595696496.Spec : Prop :=
  ∀ n, P5586586011595696496.a n = A027933 (n + 5)

end A027933

/-!
# A027934: a(0)=0, a(1)=1, a(2)=2; for n > 2, a(n) = 3*a(n-1) - a(n-2) - 2*a(n-3).

The programs for A027934, the canonical program `A027934.P16798785412658734534` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027934 has offset 0).

The definition of A027934 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-a(n-2)-2*a(n-3)` (program `A027934.P16798785412658734534`, by `A027934.P16798785412658734534.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A027934.P3636363307615519330

`ogf((x-x^2)/(1-3x+x^2+2x^3))`
-/

namespace A027934.P3636363307615519330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1] [1, -3, 1, 2] n

end

end A027934.P3636363307615519330

namespace A027934

/-- `ogf((x-x^2)/(1-3x+x^2+2x^3))` -/
def P3636363307615519330.Spec : Prop :=
  ∀ n, P3636363307615519330.a n = A027934 n

/-- Found by the tactic `generating_function`. -/
theorem P3636363307615519330.correct : P3636363307615519330.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027934, Nat.add_sub_cancel, A027934.P3636363307615519330.a, A027934.P16798785412658734534.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A027934

/-! ## A027934.P16469788521893745442

`2^n-A000045(n+1)`
-/

namespace A027934.P16469788521893745442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A000045 (n + 1)

end

end A027934.P16469788521893745442

namespace A027934

/-- `2^n-A000045(n+1)` -/
def P16469788521893745442.Spec : Prop :=
  ∀ n, P16469788521893745442.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16469788521893745442.correct : P16469788521893745442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P16469788521893745442.a, A027934.P16798785412658734534.a] [A000045, A000045.P11838749114346432762.a]

end A027934

/-! ## A027934.P16495221682065647793

`4*a(n-2)+A000032(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A027934.P16495221682065647793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  4 * a (n - 2) + A000032 (n - 2)

end

end A027934.P16495221682065647793

namespace A027934

/-- `4*a(n-2)+A000032(n-2)` -/
def P16495221682065647793.Spec : Prop :=
  ∀ n, P16495221682065647793.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16495221682065647793.correct : P16495221682065647793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P16495221682065647793.a, A027934.P16798785412658734534.a] [A000032, A000032.P8352177345629330861.a]

end A027934

/-! ## A027934.P16798785412658734534

`3*a(n-1)-a(n-2)-2*a(n-3)` with `a(0)=0, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027934

/-- `3*a(n-1)-a(n-2)-2*a(n-3)` -/
def P16798785412658734534.Spec : Prop :=
  ∀ n, P16798785412658734534.a n = A027934 n

theorem P16798785412658734534.correct : P16798785412658734534.Spec := by
  intro n
  simp only [A027934]

end A027934

/-! ## A027934.P11402266226419247778

`2^n-∑[a(n-1)+a(n-2)]` with `a(0)=1, a(1)=0`
-/

namespace A027934.P11402266226419247778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A027934.P11402266226419247778

namespace A027934

/-- `2^n-∑[a(n-1)+a(n-2)]` -/
def P11402266226419247778.Spec : Prop :=
  ∀ n, P11402266226419247778.a n = A027934 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11402266226419247778.correct : P11402266226419247778.Spec := by
  sequence_tactic Tactics.keepers_merged [A027934] [A027934.P11402266226419247778.f1, A027934.P11402266226419247778.a, A027934.P16798785412658734534.a] []

end A027934

/-! ## A027934.P5029726924938137252

`a(n-1)+a(n-2)+2^(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A027934.P5029726924938137252
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (a (n - 2) + (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ))

end

end A027934.P5029726924938137252

namespace A027934

/-- `a(n-1)+a(n-2)+2^(n-2)` -/
def P5029726924938137252.Spec : Prop :=
  ∀ n, P5029726924938137252.a n = (A027934 n : ℚ)

end A027934

/-! ## A027934.P4159966555951659225

`abs(Δ[A100321(n)])`
-/

namespace A027934.P4159966555951659225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100321 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A027934.P4159966555951659225

namespace A027934

/-- `abs(Δ[A100321(n)])` -/
def P4159966555951659225.Spec : Prop :=
  ∀ n, P4159966555951659225.a n = A027934 n

end A027934

/-! ## A027934.P4295545857897508545

`2^n-∑[A212804(n)]`
-/

namespace A027934.P4295545857897508545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027934.P4295545857897508545

namespace A027934

/-- `2^n-∑[A212804(n)]` -/
def P4295545857897508545.Spec : Prop :=
  ∀ n, P4295545857897508545.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4295545857897508545.correct : P4295545857897508545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P4295545857897508545.f1, A027934.P4295545857897508545.a, A027934.P16798785412658734534.a] [A212804, A212804.P11720252403142705008.a]

end A027934

/-! ## A027934.P14259310976075611957

`A152163(n+3)+2^n`
-/

namespace A027934.P14259310976075611957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 (n + 3) + (2 ^ n : ℤ)

end

end A027934.P14259310976075611957

namespace A027934

/-- `A152163(n+3)+2^n` -/
def P14259310976075611957.Spec : Prop :=
  ∀ n, P14259310976075611957.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14259310976075611957.correct : P14259310976075611957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P14259310976075611957.a, A027934.P16798785412658734534.a] [A152163, A152163.P15912959983015136417.a]

end A027934

/-! ## A027934.P8391119833893655055

`2^n-A212804(n+2)`
-/

namespace A027934.P8391119833893655055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A212804 (n + 2)

end

end A027934.P8391119833893655055

namespace A027934

/-- `2^n-A212804(n+2)` -/
def P8391119833893655055.Spec : Prop :=
  ∀ n, P8391119833893655055.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8391119833893655055.correct : P8391119833893655055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P8391119833893655055.a, A027934.P16798785412658734534.a] [A212804, A212804.P11720252403142705008.a]

end A027934

/-! ## A027934.P5778682326283471460

`2^n-A324969(n+2)`
-/

namespace A027934.P5778682326283471460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A324969 (n + 2)

end

end A027934.P5778682326283471460

namespace A027934

/-- `2^n-A324969(n+2)` -/
def P5778682326283471460.Spec : Prop :=
  ∀ n, P5778682326283471460.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5778682326283471460.correct : P5778682326283471460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P5778682326283471460.a, A027934.P16798785412658734534.a] [A324969, A324969.P8796886275033153302.a]

end A027934

/-! ## A027934.P16202173724823042245

`2^n-(A001611(n+1)-1)`
-/

namespace A027934.P16202173724823042245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (A001611 (n + 1) - 1)

end

end A027934.P16202173724823042245

namespace A027934

/-- `2^n-(A001611(n+1)-1)` -/
def P16202173724823042245.Spec : Prop :=
  ∀ n, P16202173724823042245.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16202173724823042245.correct : P16202173724823042245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P16202173724823042245.a, A027934.P16798785412658734534.a] [A001611, A001611.P16593652898942925329.a, A000045, A000045.P11838749114346432762.a]

end A027934

/-! ## A027934.P16274765973142454735

`Δ[-A000045(n+2)]+2^n`
-/

namespace A027934.P16274765973142454735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A000045 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (2 ^ n : ℤ)

end

end A027934.P16274765973142454735

namespace A027934

/-- `Δ[-A000045(n+2)]+2^n` -/
def P16274765973142454735.Spec : Prop :=
  ∀ n, P16274765973142454735.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16274765973142454735.correct : P16274765973142454735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P16274765973142454735.f1, A027934.P16274765973142454735.a, A027934.P16798785412658734534.a] [A000045, A000045.P11838749114346432762.a]

end A027934

/-! ## A027934.P12648606605324508285

`A000045(n-2)+2*a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A027934.P12648606605324508285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A000045 (n - 2) + 2 * a (n - 1)

end

end A027934.P12648606605324508285

namespace A027934

/-- `A000045(n-2)+2*a(n-1)` -/
def P12648606605324508285.Spec : Prop :=
  ∀ n, P12648606605324508285.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12648606605324508285.correct : P12648606605324508285.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P12648606605324508285.a, A027934.P16798785412658734534.a] [A000045, A000045.P11838749114346432762.a]

end A027934

/-! ## A027934.P791814884383421094

`A094687(n)+A001045(n)`
-/

namespace A027934.P791814884383421094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094687 n + A001045 n

end

end A027934.P791814884383421094

namespace A027934

/-- `A094687(n)+A001045(n)` -/
def P791814884383421094.Spec : Prop :=
  ∀ n, P791814884383421094.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P791814884383421094.correct : P791814884383421094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P791814884383421094.a, A027934.P16798785412658734534.a] [A001045, A001045.P7867134490160464591.a, A094687, A094687.P12219025617833977127.a]

end A027934

/-! ## A027934.P17388082789501678354

`A006127(n)-A081659(n)`
-/

namespace A027934.P17388082789501678354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006127 n - A081659 n

end

end A027934.P17388082789501678354

namespace A027934

/-- `A006127(n)-A081659(n)` -/
def P17388082789501678354.Spec : Prop :=
  ∀ n, P17388082789501678354.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17388082789501678354.correct : P17388082789501678354.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P17388082789501678354.a, A027934.P16798785412658734534.a] [A006127, A006127.P13800088188431216723.a, A081659, A081659.P2520138309410164665.a, A000045, A000045.P11838749114346432762.a]

end A027934

/-! ## A027934.P5497945801030454230

`A088859(n)-A013655(n)`
-/

namespace A027934.P5497945801030454230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088859 n - A013655 n

end

end A027934.P5497945801030454230

namespace A027934

/-- `A088859(n)-A013655(n)` -/
def P5497945801030454230.Spec : Prop :=
  ∀ n, P5497945801030454230.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5497945801030454230.correct : P5497945801030454230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P5497945801030454230.a, A027934.P16798785412658734534.a] [A013655, A013655.P8111097168935384148.a, A088859, A088859.P599114576272960011.a]

end A027934

/-! ## A027934.P6232904507636992073

`A052531(n)-A052959(n)`
-/

namespace A027934.P6232904507636992073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052531 n - A052959 n

end

end A027934.P6232904507636992073

namespace A027934

/-- `A052531(n)-A052959(n)` -/
def P6232904507636992073.Spec : Prop :=
  ∀ n, P6232904507636992073.a n = A027934 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6232904507636992073.correct : P6232904507636992073.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027934] [A027934.P6232904507636992073.a, A027934.P16798785412658734534.a] [A052531, A052531.P18426066918128371194.a, A052959, A052959.P4550285908170391056.a]

end A027934

/-! ## A027934.P10300216334153911098

`A166920(n)-A074331(n)`
-/

namespace A027934.P10300216334153911098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166920 n - A074331 n

end

end A027934.P10300216334153911098

namespace A027934

/-- `A166920(n)-A074331(n)` -/
def P10300216334153911098.Spec : Prop :=
  ∀ n, P10300216334153911098.a n = A027934 n

end A027934

/-! ## A027934.P11610403211001638092

`∑[A011782(n)-A212804(n)]`
-/

namespace A027934.P11610403211001638092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027934.P11610403211001638092

namespace A027934

/-- `∑[A011782(n)-A212804(n)]` -/
def P11610403211001638092.Spec : Prop :=
  ∀ n, P11610403211001638092.a n = A027934 n

end A027934

/-!
# A027935: Triangular array T read by rows: T(n,k)=t(n,2k), t given by A027926; 0 <= k <= n, n >= 0.

The programs for A027935, the canonical program `A027935.P9693790868583329591` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027935 has offset 0).

The definition of A027935 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027935.P9693790868583329591

`T(n-1,k)+C(row(n), 2*(row(n)-col(n)))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027935

/-- `T(n-1,k)+C(row(n), 2*(row(n)-col(n)))` -/
def P9693790868583329591.Spec : Prop :=
  ∀ n, (P9693790868583329591.a n : ℤ) = A027935 n

theorem P9693790868583329591.correct : P9693790868583329591.Spec := by
  intro n
  simp only [A027935]

end A027935

/-! ## A027935.P12014756569298454535

`A098158(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A027935.P12014756569298454535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A098158 n + SequenceMachineLib.triUp a n

end

end A027935.P12014756569298454535

namespace A027935

/-- `A098158(n)+T(n-1,k)` -/
def P12014756569298454535.Spec : Prop :=
  ∀ n, P12014756569298454535.a n = A027935 n

end A027935

/-! ## A027935.P11938814846614500201

`A027926(A133280(n))`
-/

namespace A027935.P11938814846614500201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027926 (A133280 n).toNat

end

end A027935.P11938814846614500201

namespace A027935

/-- `A027926(A133280(n))` -/
def P11938814846614500201.Spec : Prop :=
  ∀ n, P11938814846614500201.a n = A027935 n

end A027935

/-! ## A027935.P14178104799954886994

`A055801(A185869(n+1))`
-/

namespace A027935.P14178104799954886994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055801 (A185869 (n + 1)).toNat

end

end A027935.P14178104799954886994

namespace A027935

/-- `A055801(A185869(n+1))` -/
def P14178104799954886994.Spec : Prop :=
  ∀ n, P14178104799954886994.a n = A027935 n

end A027935

/-! ## A027935.P11021980721486569206

`A137865(A185868(n+1))`
-/

namespace A027935.P11021980721486569206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137865 (A185868 (n + 1)).toNat

end

end A027935.P11021980721486569206

namespace A027935

/-- `A137865(A185868(n+1))` -/
def P11021980721486569206.Spec : Prop :=
  ∀ n, P11021980721486569206.a n = A027935 n

end A027935

/-!
# A027936: Distinct value of array T given by A027935.

The programs for A027936, the canonical program `A027936.P3710633929748079234` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027936 has offset 1).

The definition of A027936 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 141 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027936.P3710633929748079234

`lt[0, char[A210215(n+1)]]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027936

/-- `lt[0, char[A210215(n+1)]]` -/
def P3710633929748079234.Spec : Prop :=
  ∀ n, (P3710633929748079234.a n : ℤ) = A027936 (n + 1)

theorem P3710633929748079234.correct : P3710633929748079234.Spec := by
  intro n
  simp only [A027936, Nat.add_sub_cancel]

end A027936

/-! ## A027936.P6632723900331516467

`lt[0, char[A027935(n)]]`
-/

namespace A027936.P6632723900331516467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027935 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A027936.P6632723900331516467

namespace A027936

/-- `lt[0, char[A027935(n)]]` -/
def P6632723900331516467.Spec : Prop :=
  ∀ n, (P6632723900331516467.a n : ℤ) = A027936 (n + 1)

end A027936

/-! ## A027936.P13237831902260984141

`eq[1, char[A027935(n+1)]]`
-/

namespace A027936.P13237831902260984141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027935 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A027936.P13237831902260984141

namespace A027936

/-- `eq[1, char[A027935(n+1)]]` -/
def P13237831902260984141.Spec : Prop :=
  ∀ n, (P13237831902260984141.a n : ℤ) = A027936 (n + 1)

end A027936

/-! ## A027936.P18192565603201857511

`A000027(eq[1, char[A027935(n)]])`
-/

namespace A027936.P18192565603201857511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027935 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A027936.P18192565603201857511

namespace A027936

/-- `A000027(eq[1, char[A027935(n)]])` -/
def P18192565603201857511.Spec : Prop :=
  ∀ n, P18192565603201857511.a n = A027936 (n + 1)

end A027936

/-! ## A027936.P12015912592444195862

`eq[char[A027935(n)], A054977(n)]`
-/

namespace A027936.P12015912592444195862
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027935 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A027936.P12015912592444195862

namespace A027936

/-- `eq[char[A027935(n)], A054977(n)]` -/
def P12015912592444195862.Spec : Prop :=
  ∀ n, (P12015912592444195862.a n : ℤ) = A027936 (n + 1)

end A027936

/-!
# A027937: a(n) = T(2*n, n+1), T given by A027935.

The programs for A027937, the canonical program `A027937.P10977973690695847010` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027937 has offset 1).

The definition of A027937 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027937.P3771334937768724796

`ogf((1+2x-x^2)/(1-5x+8x^2-5x^3+x^4))`
-/

namespace A027937.P3771334937768724796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1] [1, -5, 8, -5, 1] n

end

end A027937.P3771334937768724796

namespace A027937

/-- `ogf((1+2x-x^2)/(1-5x+8x^2-5x^3+x^4))` -/
def P3771334937768724796.Spec : Prop :=
  ∀ n, P3771334937768724796.a n = A027937 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3771334937768724796.correct : P3771334937768724796.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027937, Nat.add_sub_cancel, A027937.P3771334937768724796.a, A027937.P10977973690695847010.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A027937

/-! ## A027937.P4363335005125416170

`A000045(2*(n+1)+3)-2*(n+2)`
-/

namespace A027937.P4363335005125416170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * (n + 1) + 3) - (2 * (n + 2) : ℤ)

end

end A027937.P4363335005125416170

namespace A027937

/-- `A000045(2*(n+1)+3)-2*(n+2)` -/
def P4363335005125416170.Spec : Prop :=
  ∀ n, P4363335005125416170.a n = A027937 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4363335005125416170.correct : P4363335005125416170.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027937] [A027937.P4363335005125416170.a, A027937.P10977973690695847010.a] [A000045, A000045.P11838749114346432762.a]

end A027937

/-! ## A027937.P10977973690695847010

`5*a(n-1)-8*a(n-2)+5*a(n-3)-a(n-4)` with `a(0)=1, a(1)=7, a(2)=26, a(3)=79`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027937

/-- `5*a(n-1)-8*a(n-2)+5*a(n-3)-a(n-4)` -/
def P10977973690695847010.Spec : Prop :=
  ∀ n, P10977973690695847010.a n = A027937 (n + 1)

theorem P10977973690695847010.correct : P10977973690695847010.Spec := by
  intro n
  simp only [A027937, Nat.add_sub_cancel]

end A027937

/-! ## A027937.P15500410701279928510

`∑[∑[ogf((1+2x-x^2)/(1-3x+x^2))]]`
-/

namespace A027937.P15500410701279928510
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1] [1, -3, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027937.P15500410701279928510

namespace A027937

/-- `∑[∑[ogf((1+2x-x^2)/(1-3x+x^2))]]` -/
def P15500410701279928510.Spec : Prop :=
  ∀ n, P15500410701279928510.a n = A027937 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15500410701279928510.correct : P15500410701279928510.Spec := by
  sequence_tactic Tactics.keepers_merged [A027937] [A027937.P15500410701279928510.f2, A027937.P15500410701279928510.f1, A027937.P15500410701279928510.a, A027937.P10977973690695847010.a] []

end A027937

/-! ## A027937.P4264133084982650523

`∑[ceil((a(n-1)+1)*ϕ²)]` with `a(0)=1`
-/

namespace A027937.P4264133084982650523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌈(f1 (n - 1) + 1 : ℝ) * Real.goldenRatio ^ 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027937.P4264133084982650523

namespace A027937

/-- `∑[ceil((a(n-1)+1)*ϕ²)]` -/
def P4264133084982650523.Spec : Prop :=
  ∀ n, P4264133084982650523.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P12387287870437738655

`∑[round(ϕ²*a(n-1))+3]` with `a(0)=1`
-/

namespace A027937.P12387287870437738655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 * (f1 (n - 1) : ℝ)) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027937.P12387287870437738655

namespace A027937

/-- `∑[round(ϕ²*a(n-1))+3]` -/
def P12387287870437738655.Spec : Prop :=
  ∀ n, P12387287870437738655.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P6469738350541254622

`∑[∑[floor(ϕ²*a(n-1))]]` with `a(0)=1, a(1)=5`
-/

namespace A027937.P6469738350541254622
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f2 =>
  ⌊Real.goldenRatio ^ 2 * (f2 (n - 1) : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027937.P6469738350541254622

namespace A027937

/-- `∑[∑[floor(ϕ²*a(n-1))]]` -/
def P6469738350541254622.Spec : Prop :=
  ∀ n, P6469738350541254622.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P16027481188241202341

`∑[∑[floor(ϕ*ϕ*a(n-1))]]` with `a(0)=1, a(1)=5`
-/

namespace A027937.P16027481188241202341
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f2 =>
  ⌊Real.goldenRatio * (Real.goldenRatio * (f2 (n - 1) : ℝ))⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027937.P16027481188241202341

namespace A027937

/-- `∑[∑[floor(ϕ*ϕ*a(n-1))]]` -/
def P16027481188241202341.Spec : Prop :=
  ∀ n, P16027481188241202341.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P10038889003887885136

`record[a(n-2)-(a(n-1)+n)]` with `a(0)=1, a(1)=1`
-/

namespace A027937.P10038889003887885136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) - (f1 (n - 1) + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027937.P10038889003887885136

namespace A027937

/-- `record[a(n-2)-(a(n-1)+n)]` -/
def P10038889003887885136.Spec : Prop :=
  ∀ n, P10038889003887885136.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P1091898052473421287

`record[a(n-2)-a(n-1)-n]` with `a(0)=1, a(1)=1`
-/

namespace A027937.P1091898052473421287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027937.P1091898052473421287

namespace A027937

/-- `record[a(n-2)-a(n-1)-n]` -/
def P1091898052473421287.Spec : Prop :=
  ∀ n, P1091898052473421287.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P824178942879345038

`floor(ϕ*(ϕ*a(n-1)+2*n+1))` with `a(0)=1`
-/

namespace A027937.P824178942879345038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊Real.goldenRatio * (Real.goldenRatio * (a (n - 1) : ℝ) + (2 * n + 1 : ℝ))⌋

end

end A027937.P824178942879345038

namespace A027937

/-- `floor(ϕ*(ϕ*a(n-1)+2*n+1))` -/
def P824178942879345038.Spec : Prop :=
  ∀ n, P824178942879345038.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P9030529650160792684

`A001924(Δ[n²])`
-/

namespace A027937.P9030529650160792684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A027937.P9030529650160792684

namespace A027937

/-- `A001924(Δ[n²])` -/
def P9030529650160792684.Spec : Prop :=
  ∀ n, P9030529650160792684.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P3972953926731381998

`∑[A249450(n+2)]`
-/

namespace A027937.P3972953926731381998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249450 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027937.P3972953926731381998

namespace A027937

/-- `∑[A249450(n+2)]` -/
def P3972953926731381998.Spec : Prop :=
  ∀ n, P3972953926731381998.a n = A027937 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3972953926731381998.correct : P3972953926731381998.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027937] [A027937.P3972953926731381998.f1, A027937.P3972953926731381998.a, A027937.P10977973690695847010.a] [A249450, A249450.P8410916202522237215.a, A000045, A000045.P11838749114346432762.a]

end A027937

/-! ## A027937.P2950292221389309008

`∑[A355019(4*n)]`
-/

namespace A027937.P2950292221389309008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355019 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027937.P2950292221389309008

namespace A027937

/-- `∑[A355019(4*n)]` -/
def P2950292221389309008.Spec : Prop :=
  ∀ n, P2950292221389309008.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P2941464200977435816

`record[A094967(n)-n]`
-/

namespace A027937.P2941464200977435816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094967 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027937.P2941464200977435816

namespace A027937

/-- `record[A094967(n)-n]` -/
def P2941464200977435816.Spec : Prop :=
  ∀ n, P2941464200977435816.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P14092085749889540948

`record[A097131(n)-n]`
-/

namespace A027937.P14092085749889540948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097131 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027937.P14092085749889540948

namespace A027937

/-- `record[A097131(n)-n]` -/
def P14092085749889540948.Spec : Prop :=
  ∀ n, P14092085749889540948.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P1442550890060621082

`record[A108362(n)-n]`
-/

namespace A027937.P1442550890060621082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108362 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027937.P1442550890060621082

namespace A027937

/-- `record[A108362(n)-n]` -/
def P1442550890060621082.Spec : Prop :=
  ∀ n, P1442550890060621082.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P5737177652992945563

`∑[A001911(Δ[n²])]`
-/

namespace A027937.P5737177652992945563
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027937.P5737177652992945563

namespace A027937

/-- `∑[A001911(Δ[n²])]` -/
def P5737177652992945563.Spec : Prop :=
  ∀ n, P5737177652992945563.a n = A027937 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P5737177652992945563.correct : P5737177652992945563.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A027937] [A027937.P5737177652992945563.f2, A027937.P5737177652992945563.f1, A027937.P5737177652992945563.a, A027937.P10977973690695847010.a] [A001911, A001911.P2299546665043418976.a, A000045, A000045.P11838749114346432762.a]

end A027937

/-! ## A027937.P1977134063972042520

`Δ[A344004(Δ[n²])]`
-/

namespace A027937.P1977134063972042520
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344004 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027937.P1977134063972042520

namespace A027937

/-- `Δ[A344004(Δ[n²])]` -/
def P1977134063972042520.Spec : Prop :=
  ∀ n, P1977134063972042520.a n = A027937 (n + 1)

end A027937

/-! ## A027937.P1348407456613021443

`∑[∑[A048575(n)]-1]`
-/

namespace A027937.P1348407456613021443
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048575 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027937.P1348407456613021443

namespace A027937

/-- `∑[∑[A048575(n)]-1]` -/
def P1348407456613021443.Spec : Prop :=
  ∀ n, P1348407456613021443.a n = A027937 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1348407456613021443.correct : P1348407456613021443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027937] [A027937.P1348407456613021443.f2, A027937.P1348407456613021443.f1, A027937.P1348407456613021443.a, A027937.P10977973690695847010.a] [A048575, A048575.P12938457523830492032.a]

end A027937

/-!
# A027938: a(n) = T(2n, n+2), T given by A027935.

The programs for A027938, the canonical program `A027938.P11325106550320492838` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027938 has offset 2).

The definition of A027938 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027938.P11325106550320492838

`A000045(2*(n+2)+5)-(4*(n+2)^3+6*(n+2)²+14*(n+2)+15)/3`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027938

/-- `A000045(2*(n+2)+5)-(4*(n+2)^3+6*(n+2)²+14*(n+2)+15)/3` -/
def P11325106550320492838.Spec : Prop :=
  ∀ n, P11325106550320492838.a n = (A027938 (n + 2) : ℚ)

end A027938

/-! ## A027938.P10383748166157725325

`ogf((1+9x-x^2-x^3)/(1-7x+19x^2-26x^3+19x^4-7x^5+x^6))`
-/

namespace A027938.P10383748166157725325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 9, -1, -1] [1, -7, 19, -26, 19, -7, 1] n

end

end A027938.P10383748166157725325

namespace A027938

/-- `ogf((1+9x-x^2-x^3)/(1-7x+19x^2-26x^3+19x^4-7x^5+x^6))` -/
def P10383748166157725325.Spec : Prop :=
  ∀ n, P10383748166157725325.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P2157139328720794464

`A014166(Δ[n²])`
-/

namespace A027938.P2157139328720794464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014166 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A027938.P2157139328720794464

namespace A027938

/-- `A014166(Δ[n²])` -/
def P2157139328720794464.Spec : Prop :=
  ∀ n, P2157139328720794464.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P12225925737255456348

`∑[A053808(2*n)]`
-/

namespace A027938.P12225925737255456348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053808 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027938.P12225925737255456348

namespace A027938

/-- `∑[A053808(2*n)]` -/
def P12225925737255456348.Spec : Prop :=
  ∀ n, P12225925737255456348.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P3039803803307734560

`∑[A163250(2*(n+1))]`
-/

namespace A027938.P3039803803307734560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163250 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027938.P3039803803307734560

namespace A027938

/-- `∑[A163250(2*(n+1))]` -/
def P3039803803307734560.Spec : Prop :=
  ∀ n, P3039803803307734560.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P8294470278658537135

`∑[∑[A023652(2*n+1)]]`
-/

namespace A027938.P8294470278658537135
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023652 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027938.P8294470278658537135

namespace A027938

/-- `∑[∑[A023652(2*n+1)]]` -/
def P8294470278658537135.Spec : Prop :=
  ∀ n, P8294470278658537135.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P18104671406918158703

`A053808(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A027938.P18104671406918158703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053808 (n + n) + a (n - 1)

end

end A027938.P18104671406918158703

namespace A027938

/-- `A053808(n+n)+a(n-1)` -/
def P18104671406918158703.Spec : Prop :=
  ∀ n, P18104671406918158703.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P7293609204301038421

`A027954(n+2)-A027949(n+2)`
-/

namespace A027938.P7293609204301038421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027954 (n + 2) - A027949 (n + 2)

end

end A027938.P7293609204301038421

namespace A027938

/-- `A027954(n+2)-A027949(n+2)` -/
def P7293609204301038421.Spec : Prop :=
  ∀ n, P7293609204301038421.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P9239619045309794718

`A053809(2*n)-A014166(2*n)`
-/

namespace A027938.P9239619045309794718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053809 (2 * n) - A014166 (2 * n)

end

end A027938.P9239619045309794718

namespace A027938

/-- `A053809(2*n)-A014166(2*n)` -/
def P9239619045309794718.Spec : Prop :=
  ∀ n, P9239619045309794718.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P9157149325558071267

`A014166(2*n)+A014162(2*n+1)`
-/

namespace A027938.P9157149325558071267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014166 (2 * n) + A014162 (2 * n + 1)

end

end A027938.P9157149325558071267

namespace A027938

/-- `A014166(2*n)+A014162(2*n+1)` -/
def P9157149325558071267.Spec : Prop :=
  ∀ n, P9157149325558071267.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P10269410267686822128

`A213586(2*n+1)-A000292(2*n)`
-/

namespace A027938.P10269410267686822128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213586 (2 * n + 1) - A000292 (2 * n)

end

end A027938.P10269410267686822128

namespace A027938

/-- `A213586(2*n+1)-A000292(2*n)` -/
def P10269410267686822128.Spec : Prop :=
  ∀ n, P10269410267686822128.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P7381098080347850993

`∑[A014162(2*n+1)+A014162(2*n)]`
-/

namespace A027938.P7381098080347850993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014162 (2 * n + 1) + A014162 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027938.P7381098080347850993

namespace A027938

/-- `∑[A014162(2*n+1)+A014162(2*n)]` -/
def P7381098080347850993.Spec : Prop :=
  ∀ n, P7381098080347850993.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P898196148057427193

`∑[∑[A001891(2*n+1)+A001891(2*n)]]`
-/

namespace A027938.P898196148057427193
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 (2 * n + 1) + A001891 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027938.P898196148057427193

namespace A027938

/-- `∑[∑[A001891(2*n+1)+A001891(2*n)]]` -/
def P898196148057427193.Spec : Prop :=
  ∀ n, P898196148057427193.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P5526046581195245253

`∑[∑[A192749(2*n+1)-A000071(2*(n+1))]]`
-/

namespace A027938.P5526046581195245253
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192749 (2 * n + 1) - A000071 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027938.P5526046581195245253

namespace A027938

/-- `∑[∑[A192749(2*n+1)-A000071(2*(n+1))]]` -/
def P5526046581195245253.Spec : Prop :=
  ∀ n, P5526046581195245253.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P12690834968076055313

`A014166(2*n+3)-A053808(2*(n+1))`
-/

namespace A027938.P12690834968076055313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014166 (2 * n + 3) - A053808 (2 * (n + 1))

end

end A027938.P12690834968076055313

namespace A027938

/-- `A014166(2*n+3)-A053808(2*(n+1))` -/
def P12690834968076055313.Spec : Prop :=
  ∀ n, P12690834968076055313.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P18130912068802141559

`A027964(2*n+5)-A053809(2*n+1)`
-/

namespace A027938.P18130912068802141559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027964 (2 * n + 5) - A053809 (2 * n + 1)

end

end A027938.P18130912068802141559

namespace A027938

/-- `A027964(2*n+5)-A053809(2*n+1)` -/
def P18130912068802141559.Spec : Prop :=
  ∀ n, P18130912068802141559.a n = A027938 (n + 2)

end A027938

/-! ## A027938.P3552519187119961318

`A053809(2*n+1)+A053739(2*n)-A053739(2*n+1)`
-/

namespace A027938.P3552519187119961318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053809 (2 * n + 1) + (A053739 (2 * n) - A053739 (2 * n + 1))

end

end A027938.P3552519187119961318

namespace A027938

/-- `A053809(2*n+1)+A053739(2*n)-A053739(2*n+1)` -/
def P3552519187119961318.Spec : Prop :=
  ∀ n, P3552519187119961318.a n = A027938 (n + 2)

end A027938

/-!
# A027939: a(n) = T(2*n, n+3), T given by A027935.

The programs for A027939, the canonical program `A027939.P16876942880471623526` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027939 has offset 3).

The definition of A027939 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027939.P16876942880471623526

`A000045(2*(n+3)+7)-(195+186*(n+3)+90*(n+3)²+35*(n+3)^3+4*(n+3)^5)/15`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027939

/-- `A000045(2*(n+3)+7)-(195+186*(n+3)+90*(n+3)²+35*(n+3)^3+4*(n+3)^5)/15` -/
def P16876942880471623526.Spec : Prop :=
  ∀ n, P16876942880471623526.a n = (A027939 (n + 3) : ℚ)

end A027939

/-! ## A027939.P14579550886142053779

`ogf((1+20x+20x^2-8x^3-x^4)/(1-9x+34x^2-71x^3+90x^4-71x^5+34x^6-9x^7+x^8))`
-/

namespace A027939.P14579550886142053779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 20, 20, -8, -1] [1, -9, 34, -71, 90, -71, 34, -9, 1] n

end

end A027939.P14579550886142053779

namespace A027939

/-- `ogf((1+20x+20x^2-8x^3-x^4)/(1-9x+34x^2-71x^3+90x^4-71x^5+34x^6-9x^7+x^8))` -/
def P14579550886142053779.Spec : Prop :=
  ∀ n, P14579550886142053779.a n = A027939 (n + 3)

end A027939

/-! ## A027939.P11937322755474473543

`A053295(2*n)`
-/

namespace A027939.P11937322755474473543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053295 (2 * n)

end

end A027939.P11937322755474473543

namespace A027939

/-- `A053295(2*n)` -/
def P11937322755474473543.Spec : Prop :=
  ∀ n, P11937322755474473543.a n = A027939 (n + 3)

end A027939

/-! ## A027939.P16062065625914469183

`∑[A054469(2*n)]`
-/

namespace A027939.P16062065625914469183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054469 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027939.P16062065625914469183

namespace A027939

/-- `∑[A054469(2*n)]` -/
def P16062065625914469183.Spec : Prop :=
  ∀ n, P16062065625914469183.a n = A027939 (n + 3)

end A027939

/-! ## A027939.P16224928415901806257

`record[A053295(n+1)^(n%2)]`
-/

namespace A027939.P16224928415901806257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053295 (n + 1) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027939.P16224928415901806257

namespace A027939

/-- `record[A053295(n+1)^(n%2)]` -/
def P16224928415901806257.Spec : Prop :=
  ∀ n, P16224928415901806257.a n = A027939 (n + 3)

end A027939

/-! ## A027939.P16592995064449857989

`A054469(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A027939.P16592995064449857989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A054469 (n + n) + a (n - 1)

end

end A027939.P16592995064449857989

namespace A027939

/-- `A054469(n+n)+a(n-1)` -/
def P16592995064449857989.Spec : Prop :=
  ∀ n, P16592995064449857989.a n = A027939 (n + 3)

end A027939

/-! ## A027939.P7639940254657736500

`record[A053295(A014681(n))]`
-/

namespace A027939.P7639940254657736500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053295 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027939.P7639940254657736500

namespace A027939

/-- `record[A053295(A014681(n))]` -/
def P7639940254657736500.Spec : Prop :=
  ∀ n, P7639940254657736500.a n = A027939 (n + 3)

end A027939

/-! ## A027939.P14700798206691739543

`record[gcd(A007814(n+1), A053295(n))]`
-/

namespace A027939.P14700798206691739543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007814 (n + 1)) (A053295 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027939.P14700798206691739543

namespace A027939

/-- `record[gcd(A007814(n+1), A053295(n))]` -/
def P14700798206691739543.Spec : Prop :=
  ∀ n, (P14700798206691739543.a n : ℤ) = A027939 (n + 3)

end A027939

/-! ## A027939.P10455411865882399065

`A027955(n+3)-A027950(n+3)`
-/

namespace A027939.P10455411865882399065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027955 (n + 3) - A027950 (n + 3)

end

end A027939.P10455411865882399065

namespace A027939

/-- `A027955(n+3)-A027950(n+3)` -/
def P10455411865882399065.Spec : Prop :=
  ∀ n, P10455411865882399065.a n = A027939 (n + 3)

end A027939

/-! ## A027939.P16292550118650639003

`record[A053295(A002264(A001281(n)))]`
-/

namespace A027939.P16292550118650639003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053295 (A002264 (A001281 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027939.P16292550118650639003

namespace A027939

/-- `record[A053295(A002264(A001281(n)))]` -/
def P16292550118650639003.Spec : Prop :=
  ∀ n, P16292550118650639003.a n = A027939 (n + 3)

end A027939

/-! ## A027939.P12308040232584916502

`record[A053295(A257684(A008458(n)))]`
-/

namespace A027939.P12308040232584916502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053295 (A257684 (A008458 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027939.P12308040232584916502

namespace A027939

/-- `record[A053295(A257684(A008458(n)))]` -/
def P12308040232584916502.Spec : Prop :=
  ∀ n, P12308040232584916502.a n = A027939 (n + 3)

end A027939

/-! ## A027939.P3020814513375943401

`A053296(2*n+1)-(A053739(2*n+1)+A053296(2*n))`
-/

namespace A027939.P3020814513375943401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053296 (2 * n + 1) - (A053739 (2 * n + 1) + A053296 (2 * n))

end

end A027939.P3020814513375943401

namespace A027939

/-- `A053296(2*n+1)-(A053739(2*n+1)+A053296(2*n))` -/
def P3020814513375943401.Spec : Prop :=
  ∀ n, P3020814513375943401.a n = A027939 (n + 3)

end A027939

/-!
# A027940: a(n) = T(2*n, n+4), T given by A027935.

The programs for A027940, the canonical program `A027940.P13075425299793639219` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027940 has offset 4).

The definition of A027940 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027940.P13075425299793639219

`ogf((1+35x+98x^2+14x^3-19x^4-x^5)/(1-11x+53x^2-148x^3+266x^4-322x^5+266x^6-148x^7+53x^8-11x^9+x^10))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027940

/-- `ogf((1+35x+98x^2+14x^3-19x^4-x^5)/(1-11x+53x^2-148x^3+266x^4-322x^5+266x^6-148x^7+53x^8-11x^9+x^10))` -/
def P13075425299793639219.Spec : Prop :=
  ∀ n, P13075425299793639219.a n = A027940 (n + 4)

theorem P13075425299793639219.correct : P13075425299793639219.Spec := by
  intro n
  simp only [A027940, Nat.add_sub_cancel]

end A027940

/-! ## A027940.P14742331233262133392

`A053308(2*n)`
-/

namespace A027940.P14742331233262133392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053308 (2 * n)

end

end A027940.P14742331233262133392

namespace A027940

/-- `A053308(2*n)` -/
def P14742331233262133392.Spec : Prop :=
  ∀ n, P14742331233262133392.a n = A027940 (n + 4)

end A027940

/-! ## A027940.P9863285009466220714

`record[A053308(and(n, n+1))]`
-/

namespace A027940.P9863285009466220714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053308 (Nat.land n (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027940.P9863285009466220714

namespace A027940

/-- `record[A053308(and(n, n+1))]` -/
def P9863285009466220714.Spec : Prop :=
  ∀ n, P9863285009466220714.a n = A027940 (n + 4)

end A027940

/-! ## A027940.P1054997096891936815

`record[A053308(n)/(-1)^n]`
-/

namespace A027940.P1054997096891936815
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053308 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027940.P1054997096891936815

namespace A027940

/-- `record[A053308(n)/(-1)^n]` -/
def P1054997096891936815.Spec : Prop :=
  ∀ n, P1054997096891936815.a n = (A027940 (n + 4) : ℚ)

end A027940

/-! ## A027940.P12346336506419642013

`record[A053308(C(n+n+2, 3)%(n+1))]`
-/

namespace A027940.P12346336506419642013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053308 (Nat.choose (n + (n + 2)) 3 % (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027940.P12346336506419642013

namespace A027940

/-- `record[A053308(C(n+n+2, 3)%(n+1))]` -/
def P12346336506419642013.Spec : Prop :=
  ∀ n, P12346336506419642013.a n = A027940 (n + 4)

end A027940

/-! ## A027940.P3156885401807633798

`record[gcd(A010673(n), A053308(n))]`
-/

namespace A027940.P3156885401807633798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010673 n) (A053308 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027940.P3156885401807633798

namespace A027940

/-- `record[gcd(A010673(n), A053308(n))]` -/
def P3156885401807633798.Spec : Prop :=
  ∀ n, (P3156885401807633798.a n : ℤ) = A027940 (n + 4)

end A027940

/-! ## A027940.P15431085762229095972

`record[A053308(A006257(1+n)-1)]`
-/

namespace A027940.P15431085762229095972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053308 (A006257 (1 + n) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027940.P15431085762229095972

namespace A027940

/-- `record[A053308(A006257(1+n)-1)]` -/
def P15431085762229095972.Spec : Prop :=
  ∀ n, P15431085762229095972.a n = A027940 (n + 4)

end A027940

/-! ## A027940.P13888229388179409165

`record[A053308(lcm(n, A010673(n+1)))]`
-/

namespace A027940.P13888229388179409165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053308 (Int.lcm (n : ℤ) (A010673 (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027940.P13888229388179409165

namespace A027940

/-- `record[A053308(lcm(n, A010673(n+1)))]` -/
def P13888229388179409165.Spec : Prop :=
  ∀ n, P13888229388179409165.a n = A027940 (n + 4)

end A027940

/-! ## A027940.P17291042351398091351

`record[A053308((A167614(n+1)-5)%(n+1))]`
-/

namespace A027940.P17291042351398091351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053308 (Int.tmod (A167614 (n + 1) - 5) (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027940.P17291042351398091351

namespace A027940

/-- `record[A053308((A167614(n+1)-5)%(n+1))]` -/
def P17291042351398091351.Spec : Prop :=
  ∀ n, P17291042351398091351.a n = A027940 (n + 4)

end A027940

/-! ## A027940.P13332286307253059952

`record[A053308(A052928(A028242(n)))]`
-/

namespace A027940.P13332286307253059952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053308 (A052928 (A028242 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027940.P13332286307253059952

namespace A027940

/-- `record[A053308(A052928(A028242(n)))]` -/
def P13332286307253059952.Spec : Prop :=
  ∀ n, P13332286307253059952.a n = A027940 (n + 4)

end A027940

/-! ## A027940.P17541975144424231585

`record[A053308(A052928(A000265(n+1)))]`
-/

namespace A027940.P17541975144424231585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053308 (A052928 (A000265 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027940.P17541975144424231585

namespace A027940

/-- `record[A053308(A052928(A000265(n+1)))]` -/
def P17541975144424231585.Spec : Prop :=
  ∀ n, P17541975144424231585.a n = A027940 (n + 4)

end A027940

/-! ## A027940.P2753530996101012552

`A053309(2*n+1)-(A053309(2*n)+A053296(2*n+1))`
-/

namespace A027940.P2753530996101012552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053309 (2 * n + 1) - (A053309 (2 * n) + A053296 (2 * n + 1))

end

end A027940.P2753530996101012552

namespace A027940

/-- `A053309(2*n+1)-(A053309(2*n)+A053296(2*n+1))` -/
def P2753530996101012552.Spec : Prop :=
  ∀ n, P2753530996101012552.a n = A027940 (n + 4)

end A027940

/-! ## A027940.P2410479634725651942

`record[A053308(A052928(n))²/A053308(n)]`
-/

namespace A027940.P2410479634725651942
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053308 (A052928 n).toNat ^ 2 : ℚ) / (A053308 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027940.P2410479634725651942

namespace A027940

/-- `record[A053308(A052928(n))²/A053308(n)]` -/
def P2410479634725651942.Spec : Prop :=
  ∀ n, P2410479634725651942.a n = (A027940 (n + 4) : ℚ)

end A027940

/-!
# A027941: a(n) = Fibonacci(2*n + 1) - 1.

The programs for A027941, the canonical program `A027941.P8226647174057246379` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027941 has offset 0).

The definition of A027941 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(2*n+1)-1` (program `A027941.P8226647174057246379`, by `A027941.P8226647174057246379.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A027941.P12012946435202783557

`ogf(x/(1-4x+4x^2-x^3))`
-/

namespace A027941.P12012946435202783557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -4, 4, -1] n

end

end A027941.P12012946435202783557

namespace A027941

/-- `ogf(x/(1-4x+4x^2-x^3))` -/
def P12012946435202783557.Spec : Prop :=
  ∀ n, P12012946435202783557.a n = A027941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12012946435202783557.correct : P12012946435202783557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027941] [A027941.P12012946435202783557.a, A027941.P8226647174057246379.a] [A000045, A000045.P11838749114346432762.a]

end A027941

/-! ## A027941.P9120053372006935795

`3*a(n-1)-a(n-2)+1` with `a(0)=0, a(1)=1`
-/

namespace A027941.P9120053372006935795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  3 * a (n - 1) - a (n - 2) + 1

end

end A027941.P9120053372006935795

namespace A027941

/-- `3*a(n-1)-a(n-2)+1` -/
def P9120053372006935795.Spec : Prop :=
  ∀ n, P9120053372006935795.a n = A027941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9120053372006935795.correct : P9120053372006935795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027941] [A027941.P9120053372006935795.a, A027941.P8226647174057246379.a] [A000045, A000045.P11838749114346432762.a]

end A027941

/-! ## A027941.P8226647174057246379

`A000045(2*n+1)-1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027941

/-- `A000045(2*n+1)-1` -/
def P8226647174057246379.Spec : Prop :=
  ∀ n, P8226647174057246379.a n = A027941 n

theorem P8226647174057246379.correct : P8226647174057246379.Spec := by
  intro n
  simp only [A027941]

end A027941

/-! ## A027941.P8546443229747704222

`∑{#}[n, C(n+1, #+1)*A000045(#)]`
-/

namespace A027941.P8546443229747704222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) (k + 1) : ℤ) * A000045 k

end

end A027941.P8546443229747704222

namespace A027941

/-- `∑{#}[n, C(n+1, #+1)*A000045(#)]` -/
def P8546443229747704222.Spec : Prop :=
  ∀ n, P8546443229747704222.a n = A027941 n

end A027941

/-! ## A027941.P8434892170945318565

`∑{#}[n-1, C(2*n-(#+1), #+1)]`
-/

namespace A027941.P8434892170945318565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (k + 1 : ℤ)).toNat (k + 1)

end

end A027941.P8434892170945318565

namespace A027941

/-- `∑{#}[n-1, C(2*n-(#+1), #+1)]` -/
def P8434892170945318565.Spec : Prop :=
  ∀ n, (P8434892170945318565.a n : ℤ) = A027941 n

end A027941

/-! ## A027941.P16359508122132131211

`∑[ogf(x/(1-3x+x^2))]`
-/

namespace A027941.P16359508122132131211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027941.P16359508122132131211

namespace A027941

/-- `∑[ogf(x/(1-3x+x^2))]` -/
def P16359508122132131211.Spec : Prop :=
  ∀ n, P16359508122132131211.a n = A027941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16359508122132131211.correct : P16359508122132131211.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027941] [A027941.P16359508122132131211.f1, A027941.P16359508122132131211.a, A027941.P8226647174057246379.a] [A000045, A000045.P11838749114346432762.a]

end A027941

/-! ## A027941.P7397039597606048216

`ceil(ϕ²*a(n-1))+1` with `a(0)=0`
-/

namespace A027941.P7397039597606048216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌈Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌉ + 1

end

end A027941.P7397039597606048216

namespace A027941

/-- `ceil(ϕ²*a(n-1))+1` -/
def P7397039597606048216.Spec : Prop :=
  ∀ n, P7397039597606048216.a n = A027941 n

end A027941

/-! ## A027941.P1150797689044268556

`∑[ceil(ϕ²*a(n-1))]` with `a(0)=0, a(1)=1`
-/

namespace A027941.P1150797689044268556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  ⌈Real.goldenRatio ^ 2 * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027941.P1150797689044268556

namespace A027941

/-- `∑[ceil(ϕ²*a(n-1))]` -/
def P1150797689044268556.Spec : Prop :=
  ∀ n, P1150797689044268556.a n = A027941 n

end A027941

/-! ## A027941.P3790061509746155736

`1-floor(a(n-1)/(ϕ-2))` with `a(0)=0`
-/

namespace A027941.P3790061509746155736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  1 - ⌊(a (n - 1) : ℝ) / (Real.goldenRatio - 2)⌋

end

end A027941.P3790061509746155736

namespace A027941

/-- `1-floor(a(n-1)/(ϕ-2))` -/
def P3790061509746155736.Spec : Prop :=
  ∀ n, P3790061509746155736.a n = A027941 n

end A027941

/-! ## A027941.P12613515506326837337

`floor(ϕ²*a(n-1))+2` with `a(0)=0, a(1)=1`
-/

namespace A027941.P12613515506326837337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ⌊Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌋ + 2

end

end A027941.P12613515506326837337

namespace A027941

/-- `floor(ϕ²*a(n-1))+2` -/
def P12613515506326837337.Spec : Prop :=
  ∀ n, P12613515506326837337.a n = A027941 n

end A027941

/-! ## A027941.P13354476267447002157

`∑[3*a(n-1)-a(n-2)]` with `a(0)=0, a(1)=1`
-/

namespace A027941.P13354476267447002157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  3 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027941.P13354476267447002157

namespace A027941

/-- `∑[3*a(n-1)-a(n-2)]` -/
def P13354476267447002157.Spec : Prop :=
  ∀ n, P13354476267447002157.a n = A027941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13354476267447002157.correct : P13354476267447002157.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027941] [A027941.P13354476267447002157.f1, A027941.P13354476267447002157.a, A027941.P8226647174057246379.a] [A000045, A000045.P11838749114346432762.a]

end A027941

/-! ## A027941.P12618530134324011173

`record[a(n-2)-(a(n-1)+1)]` with `a(0)=0, a(1)=0`
-/

namespace A027941.P12618530134324011173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 2) - (f1 (n - 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027941.P12618530134324011173

namespace A027941

/-- `record[a(n-2)-(a(n-1)+1)]` -/
def P12618530134324011173.Spec : Prop :=
  ∀ n, P12618530134324011173.a n = A027941 n

end A027941

/-! ## A027941.P14858466102294069610

`record[a(n-2)-1-a(n-1)]` with `a(0)=0, a(1)=0`
-/

namespace A027941.P14858466102294069610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 2) - 1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027941.P14858466102294069610

namespace A027941

/-- `record[a(n-2)-1-a(n-1)]` -/
def P14858466102294069610.Spec : Prop :=
  ∀ n, P14858466102294069610.a n = A027941 n

end A027941

/-! ## A027941.P11322284882742990415

`3*a(n-1)+1-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A027941.P11322284882742990415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  3 * a (n - 1) + 1 - a (n - 2)

end

end A027941.P11322284882742990415

namespace A027941

/-- `3*a(n-1)+1-a(n-2)` -/
def P11322284882742990415.Spec : Prop :=
  ∀ n, P11322284882742990415.a n = A027941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11322284882742990415.correct : P11322284882742990415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027941] [A027941.P11322284882742990415.a, A027941.P8226647174057246379.a] [A000045, A000045.P11838749114346432762.a]

end A027941

/-! ## A027941.P9917440433177943975

`1-(a(n-2)-3*a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A027941.P9917440433177943975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  1 - (a (n - 2) - 3 * a (n - 1))

end

end A027941.P9917440433177943975

namespace A027941

/-- `1-(a(n-2)-3*a(n-1))` -/
def P9917440433177943975.Spec : Prop :=
  ∀ n, P9917440433177943975.a n = A027941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9917440433177943975.correct : P9917440433177943975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027941] [A027941.P9917440433177943975.a, A027941.P8226647174057246379.a] [A000045, A000045.P11838749114346432762.a]

end A027941

/-! ## A027941.P6654605650669160700

`∑[a(n-1)+a(n-1)+a(n-1)-a(n-2)]` with `a(0)=0, a(1)=1`
-/

namespace A027941.P6654605650669160700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + (f1 (n - 1) - f1 (n - 2)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027941.P6654605650669160700

namespace A027941

/-- `∑[a(n-1)+a(n-1)+a(n-1)-a(n-2)]` -/
def P6654605650669160700.Spec : Prop :=
  ∀ n, P6654605650669160700.a n = A027941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6654605650669160700.correct : P6654605650669160700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027941] [A027941.P6654605650669160700.f1, A027941.P6654605650669160700.a, A027941.P8226647174057246379.a] [A000045, A000045.P11838749114346432762.a]

end A027941

/-! ## A027941.P1605869380210299821

`∑[a(n-1)-(a(n-2)-a(n-1)-a(n-1))]` with `a(0)=0, a(1)=1`
-/

namespace A027941.P1605869380210299821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) - (f1 (n - 2) - f1 (n - 1) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027941.P1605869380210299821

namespace A027941

/-- `∑[a(n-1)-(a(n-2)-a(n-1)-a(n-1))]` -/
def P1605869380210299821.Spec : Prop :=
  ∀ n, P1605869380210299821.a n = A027941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1605869380210299821.correct : P1605869380210299821.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027941] [A027941.P1605869380210299821.f1, A027941.P1605869380210299821.a, A027941.P8226647174057246379.a] [A000045, A000045.P11838749114346432762.a]

end A027941

/-! ## A027941.P1174074764647336545

`a(n-1)+1+a(n-1)+a(n-1)-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A027941.P1174074764647336545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + 1 + (a (n - 1) + (a (n - 1) - a (n - 2)))

end

end A027941.P1174074764647336545

namespace A027941

/-- `a(n-1)+1+a(n-1)+a(n-1)-a(n-2)` -/
def P1174074764647336545.Spec : Prop :=
  ∀ n, P1174074764647336545.a n = A027941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1174074764647336545.correct : P1174074764647336545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027941] [A027941.P1174074764647336545.a, A027941.P8226647174057246379.a] [A000045, A000045.P11838749114346432762.a]

end A027941

/-! ## A027941.P13091336223968703306

`1-(a(n-2)-a(n-1)-a(n-1)-a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A027941.P13091336223968703306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  1 - (a (n - 2) - a (n - 1) - a (n - 1) - a (n - 1))

end

end A027941.P13091336223968703306

namespace A027941

/-- `1-(a(n-2)-a(n-1)-a(n-1)-a(n-1))` -/
def P13091336223968703306.Spec : Prop :=
  ∀ n, P13091336223968703306.a n = A027941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13091336223968703306.correct : P13091336223968703306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027941] [A027941.P13091336223968703306.a, A027941.P8226647174057246379.a] [A000045, A000045.P11838749114346432762.a]

end A027941

/-! ## A027941.P9617664213656276227

`∑[A001906(n)]`
-/

namespace A027941.P9617664213656276227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027941.P9617664213656276227

namespace A027941

/-- `∑[A001906(n)]` -/
def P9617664213656276227.Spec : Prop :=
  ∀ n, P9617664213656276227.a n = A027941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9617664213656276227.correct : P9617664213656276227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027941] [A027941.P9617664213656276227.f1, A027941.P9617664213656276227.a, A027941.P8226647174057246379.a] [A000045, A000045.P11838749114346432762.a, A001906, A001906.P15149022156944616941.a]

end A027941

/-!
# A027942: a(n) = T(2n+1, n+2), T given by A027935.

The programs for A027942, the canonical program `A027942.P2674976076298566838` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027942 has offset 1).

The definition of A027942 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027942.P7759761374514410019

`ogf((1+5x-2x^2)/(1-6x+13x^2-13x^3+6x^4-x^5))`
-/

namespace A027942.P7759761374514410019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -2] [1, -6, 13, -13, 6, -1] n

end

end A027942.P7759761374514410019

namespace A027942

/-- `ogf((1+5x-2x^2)/(1-6x+13x^2-13x^3+6x^4-x^5))` -/
def P7759761374514410019.Spec : Prop :=
  ∀ n, P7759761374514410019.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P2674976076298566838

`A000045(2*(n+1)+5)-(2*(n+1)²+5*(n+1)+5)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027942

/-- `A000045(2*(n+1)+5)-(2*(n+1)²+5*(n+1)+5)` -/
def P2674976076298566838.Spec : Prop :=
  ∀ n, P2674976076298566838.a n = A027942 (n + 1)

theorem P2674976076298566838.correct : P2674976076298566838.Spec := by
  intro n
  simp only [A027942, Nat.add_sub_cancel]

end A027942

/-! ## A027942.P7178593209293820108

`A014162(Δ[n²])`
-/

namespace A027942.P7178593209293820108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014162 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A027942.P7178593209293820108

namespace A027942

/-- `A014162(Δ[n²])` -/
def P7178593209293820108.Spec : Prop :=
  ∀ n, P7178593209293820108.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P3655321244499278534

`∑[A001891(Δ[n²])]`
-/

namespace A027942.P3655321244499278534
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027942.P3655321244499278534

namespace A027942

/-- `∑[A001891(Δ[n²])]` -/
def P3655321244499278534.Spec : Prop :=
  ∀ n, P3655321244499278534.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P15189420505833294066

`∑[∑[A238374(4*n)]]`
-/

namespace A027942.P15189420505833294066
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238374 (4 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027942.P15189420505833294066

namespace A027942

/-- `∑[∑[A238374(4*n)]]` -/
def P15189420505833294066.Spec : Prop :=
  ∀ n, P15189420505833294066.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P13982647904874393756

`A116717(2*(n+1))-1`
-/

namespace A027942.P13982647904874393756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116717 (2 * (n + 1)) - 1

end

end A027942.P13982647904874393756

namespace A027942

/-- `A116717(2*(n+1))-1` -/
def P13982647904874393756.Spec : Prop :=
  ∀ n, P13982647904874393756.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P17573940352434339178

`∑[∑[A020712(2*n)-4]]`
-/

namespace A027942.P17573940352434339178
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020712 (2 * n) - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027942.P17573940352434339178

namespace A027942

/-- `∑[∑[A020712(2*n)-4]]` -/
def P17573940352434339178.Spec : Prop :=
  ∀ n, P17573940352434339178.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P6300160696850231866

`∑[∑[A157728(2*n+5)]]`
-/

namespace A027942.P6300160696850231866
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157728 (2 * n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027942.P6300160696850231866

namespace A027942

/-- `∑[∑[A157728(2*n+5)]]` -/
def P6300160696850231866.Spec : Prop :=
  ∀ n, P6300160696850231866.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P2241278010696610156

`∑[∑[A167616(2*n+5)+1]]`
-/

namespace A027942.P2241278010696610156
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167616 (2 * n + 5) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027942.P2241278010696610156

namespace A027942

/-- `∑[∑[A167616(2*n+5)+1]]` -/
def P2241278010696610156.Spec : Prop :=
  ∀ n, P2241278010696610156.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P6039641491309928624

`∑[∑[A006327(2*n+5)-1]]`
-/

namespace A027942.P6039641491309928624
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006327 (2 * n + 5) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027942.P6039641491309928624

namespace A027942

/-- `∑[∑[A006327(2*n+5)-1]]` -/
def P6039641491309928624.Spec : Prop :=
  ∀ n, P6039641491309928624.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P15810636263686292219

`∑[∑[A000045(2*n+5)-4]]`
-/

namespace A027942.P15810636263686292219
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n + 5) - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027942.P15810636263686292219

namespace A027942

/-- `∑[∑[A000045(2*n+5)-4]]` -/
def P15810636263686292219.Spec : Prop :=
  ∀ n, P15810636263686292219.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P11177525107970838371

`record[A014162(A026741(n+1))]`
-/

namespace A027942.P11177525107970838371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014162 (A026741 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027942.P11177525107970838371

namespace A027942

/-- `record[A014162(A026741(n+1))]` -/
def P11177525107970838371.Spec : Prop :=
  ∀ n, P11177525107970838371.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P181722675736576812

`A027949(n+2)-A027953(n+1)`
-/

namespace A027942.P181722675736576812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027949 (n + 2) - A027953 (n + 1)

end

end A027942.P181722675736576812

namespace A027942

/-- `A027949(n+2)-A027953(n+1)` -/
def P181722675736576812.Spec : Prop :=
  ∀ n, P181722675736576812.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P3485054643642427006

`A053808(2*n)-A014162(2*n)`
-/

namespace A027942.P3485054643642427006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053808 (2 * n) - A014162 (2 * n)

end

end A027942.P3485054643642427006

namespace A027942

/-- `A053808(2*n)-A014162(2*n)` -/
def P3485054643642427006.Spec : Prop :=
  ∀ n, P3485054643642427006.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P1856288747928136846

`A014162(2*n)+A001924(2*n+1)`
-/

namespace A027942.P1856288747928136846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014162 (2 * n) + A001924 (2 * n + 1)

end

end A027942.P1856288747928136846

namespace A027942

/-- `A014162(2*n)+A001924(2*n+1)` -/
def P1856288747928136846.Spec : Prop :=
  ∀ n, P1856288747928136846.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P8268649347788861109

`A193044(2*n)+A192956(2*n+1)`
-/

namespace A027942.P8268649347788861109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193044 (2 * n) + A192956 (2 * n + 1)

end

end A027942.P8268649347788861109

namespace A027942

/-- `A193044(2*n)+A192956(2*n+1)` -/
def P8268649347788861109.Spec : Prop :=
  ∀ n, P8268649347788861109.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P7271557455902009606

`A033937(2*n)-A000217(2*n+1)`
-/

namespace A027942.P7271557455902009606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033937 (2 * n) - A000217 (2 * n + 1)

end

end A027942.P7271557455902009606

namespace A027942

/-- `A033937(2*n)-A000217(2*n+1)` -/
def P7271557455902009606.Spec : Prop :=
  ∀ n, P7271557455902009606.a n = A027942 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P7271557455902009606.correct : P7271557455902009606.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A027942] [A027942.P7271557455902009606.a, A027942.P2674976076298566838.a] [A000045, A000045.P11838749114346432762.a, A000217, A000217.P10269402890581615239.a, A033937, A033937.P16657048820302200629.a]

end A027942

/-! ## A027942.P11943941460264806505

`∑[A001924(2*n+1)+A001924(2*n)]`
-/

namespace A027942.P11943941460264806505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 (2 * n + 1) + A001924 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027942.P11943941460264806505

namespace A027942

/-- `∑[A001924(2*n+1)+A001924(2*n)]` -/
def P11943941460264806505.Spec : Prop :=
  ∀ n, P11943941460264806505.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P12587374481134174181

`A344004(2*(n+1))+A344004(2*n+3)`
-/

namespace A027942.P12587374481134174181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344004 (2 * (n + 1)) + A344004 (2 * n + 3)

end

end A027942.P12587374481134174181

namespace A027942

/-- `A344004(2*(n+1))+A344004(2*n+3)` -/
def P12587374481134174181.Spec : Prop :=
  ∀ n, P12587374481134174181.a n = A027942 (n + 1)

end A027942

/-! ## A027942.P14458160139422083449

`A014166(2*n+1)-A014166(2*n)`
-/

namespace A027942.P14458160139422083449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014166 (2 * n + 1) - A014166 (2 * n)

end

end A027942.P14458160139422083449

namespace A027942

/-- `A014166(2*n+1)-A014166(2*n)` -/
def P14458160139422083449.Spec : Prop :=
  ∀ n, P14458160139422083449.a n = A027942 (n + 1)

end A027942

/-!
# A027943: a(n) = T(2*n+1, n+3), T given by A027935.

The programs for A027943, the canonical program `A027943.P14034172426639272714` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027943 has offset 2).

The definition of A027943 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027943.P14034172426639272714

`A000045(2*(n+2)+7)-(78+75*(n+2)+35*(n+2)²+12*(n+2)^3+4*(n+2)^4)/6`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027943

/-- `A000045(2*(n+2)+7)-(78+75*(n+2)+35*(n+2)²+12*(n+2)^3+4*(n+2)^4)/6` -/
def P14034172426639272714.Spec : Prop :=
  ∀ n, P14034172426639272714.a n = (A027943 (n + 2) : ℚ)

end A027943

/-! ## A027943.P13216911385171053869

`ogf((1+14x+5x^2-4x^3)/(1-8x+26x^2-45x^3+45x^4-26x^5+8x^6-x^7))`
-/

namespace A027943.P13216911385171053869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 14, 5, -4] [1, -8, 26, -45, 45, -26, 8, -1] n

end

end A027943.P13216911385171053869

namespace A027943

/-- `ogf((1+14x+5x^2-4x^3)/(1-8x+26x^2-45x^3+45x^4-26x^5+8x^6-x^7))` -/
def P13216911385171053869.Spec : Prop :=
  ∀ n, P13216911385171053869.a n = A027943 (n + 2)

end A027943

/-! ## A027943.P15039896504970132917

`∑{#}[n, C(2*(n+2)-#+1, 2*(n+2-#-2))]`
-/

namespace A027943.P15039896504970132917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose ((2 * (n + 2) : ℤ) - (k : ℤ) + 1).toNat (2 * ((n + 2 : ℤ) - (k : ℤ) - 2)).toNat

end

end A027943.P15039896504970132917

namespace A027943

/-- `∑{#}[n, C(2*(n+2)-#+1, 2*(n+2-#-2))]` -/
def P15039896504970132917.Spec : Prop :=
  ∀ n, (P15039896504970132917.a n : ℤ) = A027943 (n + 2)

end A027943

/-! ## A027943.P9509559934875000332

`A053739(2*n)`
-/

namespace A027943.P9509559934875000332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053739 (2 * n)

end

end A027943.P9509559934875000332

namespace A027943

/-- `A053739(2*n)` -/
def P9509559934875000332.Spec : Prop :=
  ∀ n, P9509559934875000332.a n = A027943 (n + 2)

end A027943

/-! ## A027943.P2758453919849776670

`∑[A053809(2*n)]`
-/

namespace A027943.P2758453919849776670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053809 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027943.P2758453919849776670

namespace A027943

/-- `∑[A053809(2*n)]` -/
def P2758453919849776670.Spec : Prop :=
  ∀ n, P2758453919849776670.a n = A027943 (n + 2)

end A027943

/-! ## A027943.P2641762158736206185

`∑[∑[A213586(2*n+1)]]`
-/

namespace A027943.P2641762158736206185
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213586 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027943.P2641762158736206185

namespace A027943

/-- `∑[∑[A213586(2*n+1)]]` -/
def P2641762158736206185.Spec : Prop :=
  ∀ n, P2641762158736206185.a n = A027943 (n + 2)

end A027943

/-! ## A027943.P2306726653449804424

`A053809(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A027943.P2306726653449804424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053809 (n + n) + a (n - 1)

end

end A027943.P2306726653449804424

namespace A027943

/-- `A053809(n+n)+a(n-1)` -/
def P2306726653449804424.Spec : Prop :=
  ∀ n, P2306726653449804424.a n = A027943 (n + 2)

end A027943

/-! ## A027943.P8604162013654479308

`record[A053739(A014681(n))]`
-/

namespace A027943.P8604162013654479308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053739 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027943.P8604162013654479308

namespace A027943

/-- `record[A053739(A014681(n))]` -/
def P8604162013654479308.Spec : Prop :=
  ∀ n, P8604162013654479308.a n = A027943 (n + 2)

end A027943

/-! ## A027943.P15869326986847327116

`A027950(n+3)-A027954(n+2)`
-/

namespace A027943.P15869326986847327116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027950 (n + 3) - A027954 (n + 2)

end

end A027943.P15869326986847327116

namespace A027943

/-- `A027950(n+3)-A027954(n+2)` -/
def P15869326986847327116.Spec : Prop :=
  ∀ n, P15869326986847327116.a n = A027943 (n + 2)

end A027943

/-! ## A027943.P8081390844533010416

`A027950(n+3)-A014166(2*(n+1))`
-/

namespace A027943.P8081390844533010416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027950 (n + 3) - A014166 (2 * (n + 1))

end

end A027943.P8081390844533010416

namespace A027943

/-- `A027950(n+3)-A014166(2*(n+1))` -/
def P8081390844533010416.Spec : Prop :=
  ∀ n, P8081390844533010416.a n = A027943 (n + 2)

end A027943

/-! ## A027943.P15655432055915512962

`∑[A014166(2*n+1)+A014166(2*n)]`
-/

namespace A027943.P15655432055915512962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014166 (2 * n + 1) + A014166 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027943.P15655432055915512962

namespace A027943

/-- `∑[A014166(2*n+1)+A014166(2*n)]` -/
def P15655432055915512962.Spec : Prop :=
  ∀ n, P15655432055915512962.a n = A027943 (n + 2)

end A027943

/-!
# A027944: a(n) = T(2n+1, n+4), T given by A027935.

The programs for A027944, the canonical program `A027944.P5041898512675585718` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027944 has offset 3).

The definition of A027944 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027944.P8845417901362647991

`ogf((1+27x+49x^2-7x^3-6x^4)/(1-10x+43x^2-105x^3+161x^4-161x^5+105x^6-43x^7+10x^8-x^9))`
-/

namespace A027944.P8845417901362647991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 27, 49, -7, -6] [1, -10, 43, -105, 161, -161, 105, -43, 10, -1] n

end

end A027944.P8845417901362647991

namespace A027944

/-- `ogf((1+27x+49x^2-7x^3-6x^4)/(1-10x+43x^2-105x^3+161x^4-161x^5+105x^6-43x^7+10x^8-x^9))` -/
def P8845417901362647991.Spec : Prop :=
  ∀ n, P8845417901362647991.a n = A027944 (n + 3)

end A027944

/-! ## A027944.P5041898512675585718

`∑{#}[n, C(2*(n+3)-#+1, 2*(n+3-#-3))]`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027944

/-- `∑{#}[n, C(2*(n+3)-#+1, 2*(n+3-#-3))]` -/
def P5041898512675585718.Spec : Prop :=
  ∀ n, (P5041898512675585718.a n : ℤ) = A027944 (n + 3)

theorem P5041898512675585718.correct : P5041898512675585718.Spec := by
  intro n
  simp only [A027944, Nat.add_sub_cancel]

end A027944

/-! ## A027944.P4242396060519287181

`A053296(2*n)`
-/

namespace A027944.P4242396060519287181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053296 (2 * n)

end

end A027944.P4242396060519287181

namespace A027944

/-- `A053296(2*n)` -/
def P4242396060519287181.Spec : Prop :=
  ∀ n, P4242396060519287181.a n = A027944 (n + 3)

end A027944

/-! ## A027944.P18208037187851705491

`∑[A054470(2*n)]`
-/

namespace A027944.P18208037187851705491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054470 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027944.P18208037187851705491

namespace A027944

/-- `∑[A054470(2*n)]` -/
def P18208037187851705491.Spec : Prop :=
  ∀ n, P18208037187851705491.a n = A027944 (n + 3)

end A027944

/-! ## A027944.P12517709139299216669

`record[A053296(n)^(-1)^n]`
-/

namespace A027944.P12517709139299216669
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053296 n : ℚ) ^ ((-1) ^ n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027944.P12517709139299216669

namespace A027944

/-- `record[A053296(n)^(-1)^n]` -/
def P12517709139299216669.Spec : Prop :=
  ∀ n, P12517709139299216669.a n = (A027944 (n + 3) : ℚ)

end A027944

/-! ## A027944.P11919243737834056516

`A054470(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A027944.P11919243737834056516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A054470 (n + n) + a (n - 1)

end

end A027944.P11919243737834056516

namespace A027944

/-- `A054470(n+n)+a(n-1)` -/
def P11919243737834056516.Spec : Prop :=
  ∀ n, P11919243737834056516.a n = A027944 (n + 3)

end A027944

/-! ## A027944.P5400487703653607807

`record[A053296(A014681(n))]`
-/

namespace A027944.P5400487703653607807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053296 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027944.P5400487703653607807

namespace A027944

/-- `record[A053296(A014681(n))]` -/
def P5400487703653607807.Spec : Prop :=
  ∀ n, P5400487703653607807.a n = A027944 (n + 3)

end A027944

/-! ## A027944.P5004174697148915837

`∑[A027955(n+2)+A027939(n+3)]-1`
-/

namespace A027944.P5004174697148915837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027955 (n + 2) + A027939 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A027944.P5004174697148915837

namespace A027944

/-- `∑[A027955(n+2)+A027939(n+3)]-1` -/
def P5004174697148915837.Spec : Prop :=
  ∀ n, P5004174697148915837.a n = A027944 (n + 3)

end A027944

/-! ## A027944.P985588034717081770

`record[A053296(A142150(A042948(n)))]`
-/

namespace A027944.P985588034717081770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053296 (A142150 (A042948 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027944.P985588034717081770

namespace A027944

/-- `record[A053296(A142150(A042948(n)))]` -/
def P985588034717081770.Spec : Prop :=
  ∀ n, P985588034717081770.a n = A027944 (n + 3)

end A027944

/-! ## A027944.P1943114070604516203

`A053308(2*n+1)-(A053308(2*n)+A053295(2*n+1))`
-/

namespace A027944.P1943114070604516203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053308 (2 * n + 1) - (A053308 (2 * n) + A053295 (2 * n + 1))

end

end A027944.P1943114070604516203

namespace A027944

/-- `A053308(2*n+1)-(A053308(2*n)+A053295(2*n+1))` -/
def P1943114070604516203.Spec : Prop :=
  ∀ n, P1943114070604516203.a n = A027944 (n + 3)

end A027944

/-!
# A027945: Greatest number in row n of array T given by A027935.

The programs for A027945, there is no canonical definition to state claims against.
-/

/-! ## A027945.P9541362988544010136

`A000005(n!)-A335808(n²)²`
-/

namespace A027945.P9541362988544010136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Nat.factorial n) - A335808 (n ^ 2) ^ 2

end

end A027945.P9541362988544010136

/-! ## A027945.P14072596854975036775

`A000005(n!)-A237768(n+1)²`
-/

namespace A027945.P14072596854975036775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Nat.factorial n) - A237768 (n + 1) ^ 2

end

end A027945.P14072596854975036775

/-! ## A027945.P12760645516028815495

`A000196(A107898(n+1)*A294159(n))`
-/

namespace A027945.P12760645516028815495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A107898 (n + 1) * A294159 n).toNat

end

end A027945.P12760645516028815495

/-!
# A027946: a(n) is the sum of the non-Fibonacci numbers in row n of array T given by A027935, computed as T(n,m) + T(n,m+1) + ... + T(n,n-1), where m = floor((n+2)/2).

The programs for A027946, the canonical program `A027946.P436754858099490355` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027946 has offset 0).

The definition of A027946 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027946.P436754858099490355

`ogf((4x^3-5x^4-2x^5+2x^6)/(1-3x-x^2+9x^3-5x^4-3x^5+2x^6))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027946

/-- `ogf((4x^3-5x^4-2x^5+2x^6)/(1-3x-x^2+9x^3-5x^4-3x^5+2x^6))` -/
def P436754858099490355.Spec : Prop :=
  ∀ n, P436754858099490355.a n = A027946 n

theorem P436754858099490355.correct : P436754858099490355.Spec := by
  intro n
  simp only [A027946]

end A027946

/-! ## A027946.P18359284671002825256

`A255047(n)-A001906(A008619(n))`
-/

namespace A027946.P18359284671002825256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n - A001906 (A008619 n).toNat

end

end A027946.P18359284671002825256

namespace A027946

/-- `A255047(n)-A001906(A008619(n))` -/
def P18359284671002825256.Spec : Prop :=
  ∀ n, P18359284671002825256.a n = A027946 n

end A027946

/-! ## A027946.P16824544268726185392

`A255047(n)-A109794(A052928(n))`
-/

namespace A027946.P16824544268726185392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n - A109794 (A052928 n).toNat

end

end A027946.P16824544268726185392

namespace A027946

/-- `A255047(n)-A109794(A052928(n))` -/
def P16824544268726185392.Spec : Prop :=
  ∀ n, P16824544268726185392.a n = A027946 n

end A027946

/-! ## A027946.P5179142395628552379

`A000225(A000007(n)+n)-A094966(n+1)`
-/

namespace A027946.P5179142395628552379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A000007 n + (n : ℤ)).toNat - A094966 (n + 1)

end

end A027946.P5179142395628552379

namespace A027946

/-- `A000225(A000007(n)+n)-A094966(n+1)` -/
def P5179142395628552379.Spec : Prop :=
  ∀ n, P5179142395628552379.a n = A027946 n

end A027946

/-! ## A027946.P7942764149582585271

`xor(A000225(n)+A000007(n), A094966(n+1))`
-/

namespace A027946.P7942764149582585271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000225 n + A000007 n) (A094966 (n + 1))

end

end A027946.P7942764149582585271

namespace A027946

/-- `xor(A000225(n)+A000007(n), A094966(n+1))` -/
def P7942764149582585271.Spec : Prop :=
  ∀ n, P7942764149582585271.a n = A027946 n

end A027946

/-! ## A027946.P16642754811917813525

`and(A000225(n+1)-A094966(n+1), A000225(n))`
-/

namespace A027946.P16642754811917813525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000225 (n + 1) - A094966 (n + 1)) (A000225 n)

end

end A027946.P16642754811917813525

namespace A027946

/-- `and(A000225(n+1)-A094966(n+1), A000225(n))` -/
def P16642754811917813525.Spec : Prop :=
  ∀ n, P16642754811917813525.a n = A027946 n

end A027946

/-!
# A027947: a(n) = Sum_{k=m..n} T(k,n-k), where m = floor((n+1)/2); a(n) is the n-th diagonal-sum of left justified array T given by A027935.

The programs for A027947, the canonical program `A027947.P16737674988158166657` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027947 has offset 0).

The definition of A027947 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027947.P12070362623681294722

`ogf((1+x)/(1-2x^2-x^3+x^4))`
-/

namespace A027947.P12070362623681294722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, 0, -2, -1, 1] n

end

end A027947.P12070362623681294722

namespace A027947

/-- `ogf((1+x)/(1-2x^2-x^3+x^4))` -/
def P12070362623681294722.Spec : Prop :=
  ∀ n, P12070362623681294722.a n = A027947 n

/-- Found by the tactic `generating_function`. -/
theorem P12070362623681294722.correct : P12070362623681294722.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027947, Nat.add_sub_cancel, A027947.P12070362623681294722.a, A027947.P16737674988158166657.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A027947

/-! ## A027947.P16737674988158166657

`2*a(n-2)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027947

/-- `2*a(n-2)+a(n-3)-a(n-4)` -/
def P16737674988158166657.Spec : Prop :=
  ∀ n, P16737674988158166657.a n = A027947 n

theorem P16737674988158166657.correct : P16737674988158166657.Spec := by
  intro n
  simp only [A027947]

end A027947

/-! ## A027947.P3315472721636081273

`∑[A017817(2*n)]`
-/

namespace A027947.P3315472721636081273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017817 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027947.P3315472721636081273

namespace A027947

/-- `∑[A017817(2*n)]` -/
def P3315472721636081273.Spec : Prop :=
  ∀ n, P3315472721636081273.a n = A027947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3315472721636081273.correct : P3315472721636081273.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027947] [A027947.P3315472721636081273.f1, A027947.P3315472721636081273.a, A027947.P16737674988158166657.a] [A017817, A017817.P4242853834404923870.a]

end A027947

/-! ## A027947.P17775331701963465752

`A079398((1+n)*2)`
-/

namespace A027947.P17775331701963465752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079398 ((1 + n) * 2)

end

end A027947.P17775331701963465752

namespace A027947

/-- `A079398((1+n)*2)` -/
def P17775331701963465752.Spec : Prop :=
  ∀ n, P17775331701963465752.a n = A027947 n

end A027947

/-! ## A027947.P16816661362604499371

`A122521(4*(n+1))`
-/

namespace A027947.P16816661362604499371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122521 (4 * (n + 1))

end

end A027947.P16816661362604499371

namespace A027947

/-- `A122521(4*(n+1))` -/
def P16816661362604499371.Spec : Prop :=
  ∀ n, P16816661362604499371.a n = A027947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16816661362604499371.correct : P16816661362604499371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027947] [A027947.P16816661362604499371.a, A027947.P16737674988158166657.a] [A122521, A122521.P7746566168653688867.a]

end A027947

/-! ## A027947.P2984635477254974816

`∑[A127838(2*(n+2)+1)]`
-/

namespace A027947.P2984635477254974816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127838 (2 * (n + 2) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027947.P2984635477254974816

namespace A027947

/-- `∑[A127838(2*(n+2)+1)]` -/
def P2984635477254974816.Spec : Prop :=
  ∀ n, P2984635477254974816.a n = A027947 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2984635477254974816.correct : P2984635477254974816.Spec := by
  sequence_tactic Tactics.window7_closers_references [A027947] [A027947.P2984635477254974816.f1, A027947.P2984635477254974816.a, A027947.P16737674988158166657.a] [A127838, A127838.P14786684091954905119.a]

end A027947

/-! ## A027947.P12523917940428296292

`A017817(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A027947.P12523917940428296292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A017817 (n + n) + a (n - 1)

end

end A027947.P12523917940428296292

namespace A027947

/-- `A017817(n+n)+a(n-1)` -/
def P12523917940428296292.Spec : Prop :=
  ∀ n, P12523917940428296292.a n = A027947 n

end A027947

/-! ## A027947.P6957669339215227139

`A062200(n-2)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A027947.P6957669339215227139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A062200 (n - 2) + a (n - 1)

end

end A027947.P6957669339215227139

namespace A027947

/-- `A062200(n-2)+a(n-1)` -/
def P6957669339215227139.Spec : Prop :=
  ∀ n, P6957669339215227139.a n = A027947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6957669339215227139.correct : P6957669339215227139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027947] [A027947.P6957669339215227139.a, A027947.P16737674988158166657.a] [A062200, A062200.P4781825540259619090.a]

end A027947

/-! ## A027947.P8852519084027399013

`A122514(n+1)+A122514(n)`
-/

namespace A027947.P8852519084027399013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122514 (n + 1) + A122514 n

end

end A027947.P8852519084027399013

namespace A027947

/-- `A122514(n+1)+A122514(n)` -/
def P8852519084027399013.Spec : Prop :=
  ∀ n, P8852519084027399013.a n = A027947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8852519084027399013.correct : P8852519084027399013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027947] [A027947.P8852519084027399013.a, A027947.P16737674988158166657.a] [A122514, A122514.P9485789262691883182.a]

end A027947

/-! ## A027947.P17841148674463006463

`A017817(2*n+1)+A017817(2*n+3)`
-/

namespace A027947.P17841148674463006463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017817 (2 * n + 1) + A017817 (2 * n + 3)

end

end A027947.P17841148674463006463

namespace A027947

/-- `A017817(2*n+1)+A017817(2*n+3)` -/
def P17841148674463006463.Spec : Prop :=
  ∀ n, P17841148674463006463.a n = A027947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17841148674463006463.correct : P17841148674463006463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027947] [A027947.P17841148674463006463.a, A027947.P16737674988158166657.a] [A017817, A017817.P4242853834404923870.a]

end A027947

/-! ## A027947.P1494320310580414302

`A123015(2*n+1)-A123015(2*n)`
-/

namespace A027947.P1494320310580414302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123015 (2 * n + 1) - A123015 (2 * n)

end

end A027947.P1494320310580414302

namespace A027947

/-- `A123015(2*n+1)-A123015(2*n)` -/
def P1494320310580414302.Spec : Prop :=
  ∀ n, P1494320310580414302.a n = A027947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1494320310580414302.correct : P1494320310580414302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027947] [A027947.P1494320310580414302.a, A027947.P16737674988158166657.a] [A123015, A123015.P12933470047903451631.a]

end A027947

/-! ## A027947.P2065519393099794436

`A164317(2*n+3)-A164317(2*(n+1))`
-/

namespace A027947.P2065519393099794436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164317 (2 * n + 3) - A164317 (2 * (n + 1))

end

end A027947.P2065519393099794436

namespace A027947

/-- `A164317(2*n+3)-A164317(2*(n+1))` -/
def P2065519393099794436.Spec : Prop :=
  ∀ n, P2065519393099794436.a n = A027947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2065519393099794436.correct : P2065519393099794436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027947] [A027947.P2065519393099794436.a, A027947.P16737674988158166657.a] [A164317, A164317.P8944403381546478943.a]

end A027947

/-!
# A027948: Triangular array T read by rows: T(n,k) = t(n,2k+1) for 0 <= k <= n, T(n,n)=1, t given by A027926, n >= 0.

The programs for A027948, the canonical program `A027948.P15342420274484552309` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027948 has offset 0).

The definition of A027948 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027948.P15342420274484552309

`A210216(A083920(n)+1)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A027948

/-- `A210216(A083920(n)+1)` -/
def P15342420274484552309.Spec : Prop :=
  ∀ n, P15342420274484552309.a n = A027948 n

theorem P15342420274484552309.correct : P15342420274484552309.Spec := by
  intro n
  simp only [A027948]

end A027948

/-! ## A027948.P10019049207945476773

`A027926(A001614(n+2)-2)`
-/

namespace A027948.P10019049207945476773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027926 (A001614 (n + 2) - 2).toNat

end

end A027948.P10019049207945476773

namespace A027948

/-- `A027926(A001614(n+2)-2)` -/
def P10019049207945476773.Spec : Prop :=
  ∀ n, P10019049207945476773.a n = A027948 n

end A027948

/-! ## A027948.P3454071025752681481

`A027926(∑[2-char[∑[n]]])`
-/

namespace A027948.P3454071025752681481
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027926 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A027948.P3454071025752681481

namespace A027948

/-- `A027926(∑[2-char[∑[n]]])` -/
def P3454071025752681481.Spec : Prop :=
  ∀ n, P3454071025752681481.a n = A027948 n

end A027948

/-! ## A027948.P5818963634361579927

`A055801(A185870(n+1))`
-/

namespace A027948.P5818963634361579927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055801 (A185870 (n + 1)).toNat

end

end A027948.P5818963634361579927

namespace A027948

/-- `A055801(A185870(n+1))` -/
def P5818963634361579927.Spec : Prop :=
  ∀ n, P5818963634361579927.a n = A027948 n

end A027948

/-! ## A027948.P9720291598723016646

`A135621(A111184(n))`
-/

namespace A027948.P9720291598723016646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135621 (A111184 n).toNat

end

end A027948.P9720291598723016646

namespace A027948

/-- `A135621(A111184(n))` -/
def P9720291598723016646.Spec : Prop :=
  ∀ n, P9720291598723016646.a n = A027948 n

end A027948

/-!
# A027949: a(n) = T(2n,n+1), T given by A027948.

The programs for A027949, the canonical program `A027949.P15482568513924351520` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027949 has offset 1).

The definition of A027949 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027949.P7675655231074563950

`ogf((1-2x+14x^2-14x^3+6x^4-x^5)/(1-6x+13x^2-13x^3+6x^4-x^5))`
-/

namespace A027949.P7675655231074563950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 14, -14, 6, -1] [1, -6, 13, -13, 6, -1] n

end

end A027949.P7675655231074563950

namespace A027949

/-- `ogf((1-2x+14x^2-14x^3+6x^4-x^5)/(1-6x+13x^2-13x^3+6x^4-x^5))` -/
def P7675655231074563950.Spec : Prop :=
  ∀ n, P7675655231074563950.a n = A027949 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7675655231074563950.correct : P7675655231074563950.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027949, Nat.add_sub_cancel, A027949.P7675655231074563950.a, A027949.P15482568513924351520.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A027949

/-! ## A027949.P15482568513924351520

`6*a(n-1)-13*a(n-2)+13*a(n-3)-6*a(n-4)+a(n-5)` with `a(0)=1, a(1)=4, a(2)=25, a(3)=97, a(4)=309, a(5)=894`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027949

/-- `6*a(n-1)-13*a(n-2)+13*a(n-3)-6*a(n-4)+a(n-5)` -/
def P15482568513924351520.Spec : Prop :=
  ∀ n, P15482568513924351520.a n = A027949 (n + 1)

theorem P15482568513924351520.correct : P15482568513924351520.Spec := by
  intro n
  simp only [A027949, Nat.add_sub_cancel]

end A027949

/-! ## A027949.P3093238435144268475

`A001891(2*n)+a(n-1)` with `a(0)=1, a(1)=4`
-/

namespace A027949.P3093238435144268475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  A001891 (2 * n) + a (n - 1)

end

end A027949.P3093238435144268475

namespace A027949

/-- `A001891(2*n)+a(n-1)` -/
def P3093238435144268475.Spec : Prop :=
  ∀ n, P3093238435144268475.a n = A027949 (n + 1)

end A027949

/-! ## A027949.P4610134690658144942

`A014162(n+1-(1-n)%(n+1))`
-/

namespace A027949.P4610134690658144942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014162 ((n + 1 : ℤ) - Int.tmod (1 - (n : ℤ)) (n + 1 : ℤ)).toNat

end

end A027949.P4610134690658144942

namespace A027949

/-- `A014162(n+1-(1-n)%(n+1))` -/
def P4610134690658144942.Spec : Prop :=
  ∀ n, P4610134690658144942.a n = A027949 (n + 1)

end A027949

/-! ## A027949.P10396712979450923653

`A014162(2*n)+1-A105812(n+1)²`
-/

namespace A027949.P10396712979450923653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014162 (2 * n) + (1 - A105812 (n + 1) ^ 2)

end

end A027949.P10396712979450923653

namespace A027949

/-- `A014162(2*n)+1-A105812(n+1)²` -/
def P10396712979450923653.Spec : Prop :=
  ∀ n, P10396712979450923653.a n = A027949 (n + 1)

end A027949

/-! ## A027949.P3163374273726105317

`A014162(2*n)+1-A105812(2*n+1)`
-/

namespace A027949.P3163374273726105317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014162 (2 * n) + (1 - A105812 (2 * n + 1))

end

end A027949.P3163374273726105317

namespace A027949

/-- `A014162(2*n)+1-A105812(2*n+1)` -/
def P3163374273726105317.Spec : Prop :=
  ∀ n, P3163374273726105317.a n = A027949 (n + 1)

end A027949

/-! ## A027949.P8403322920980544385

`A027948(A001844(n+1))`
-/

namespace A027949.P8403322920980544385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027948 (A001844 (n + 1)).toNat

end

end A027949.P8403322920980544385

namespace A027949

/-- `A027948(A001844(n+1))` -/
def P8403322920980544385.Spec : Prop :=
  ∀ n, P8403322920980544385.a n = A027949 (n + 1)

end A027949

/-! ## A027949.P302198550161389708

`A210216(A005893(n+1))`
-/

namespace A027949.P302198550161389708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210216 (A005893 (n + 1)).toNat

end

end A027949.P302198550161389708

namespace A027949

/-- `A210216(A005893(n+1))` -/
def P302198550161389708.Spec : Prop :=
  ∀ n, P302198550161389708.a n = A027949 (n + 1)

end A027949

/-!
# A027950: a(n) = T(2n,n+2), T given by A027948.

The programs for A027950, the canonical program `A027950.P10924115367291164868` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027950 has offset 2).

The definition of A027950 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027950.P10924115367291164868

`ogf((1-2x+41x^2-49x^3+44x^4-26x^5+8x^6-x^7)/(1-8x+26x^2-45x^3+45x^4-26x^5+8x^6-x^7))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027950

/-- `ogf((1-2x+41x^2-49x^3+44x^4-26x^5+8x^6-x^7)/(1-8x+26x^2-45x^3+45x^4-26x^5+8x^6-x^7))` -/
def P10924115367291164868.Spec : Prop :=
  ∀ n, P10924115367291164868.a n = A027950 (n + 2)

theorem P10924115367291164868.correct : P10924115367291164868.Spec := by
  intro n
  simp only [A027950, Nat.add_sub_cancel]

end A027950

/-! ## A027950.P325474681479628053

`A053739(record[lcm(2, n)/2])`
-/

namespace A027950.P325474681479628053
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053739 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A027950.P325474681479628053

namespace A027950

/-- `A053739(record[lcm(2, n)/2])` -/
def P325474681479628053.Spec : Prop :=
  ∀ n, P325474681479628053.a n = A027950 (n + 2)

end A027950

/-!
# A027951: a(n) = T(2n,n+3), T given by A027948.

The programs for A027951, the canonical program `A027951.P17283425367512113726` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027951 has offset 3).

The definition of A027951 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027951.P17283425367512113726

`ogf((1-2x+92x^2-84x^3+148x^4-162x^5+105x^6-43x^7+10x^8-x^9)/(1-10x+43x^2-105x^3+161x^4-161x^5+105x^6-43x^7+10x^8-x^9))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027951

/-- `ogf((1-2x+92x^2-84x^3+148x^4-162x^5+105x^6-43x^7+10x^8-x^9)/(1-10x+43x^2-105x^3+161x^4-161x^5+105x^6-43x^7+10x^8-x^9))` -/
def P17283425367512113726.Spec : Prop :=
  ∀ n, P17283425367512113726.a n = A027951 (n + 3)

theorem P17283425367512113726.correct : P17283425367512113726.Spec := by
  intro n
  simp only [A027951, Nat.add_sub_cancel]

end A027951

/-! ## A027951.P13385371042133120629

`A053296(n-(1-n)%(n+1))`
-/

namespace A027951.P13385371042133120629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053296 ((n : ℤ) - Int.tmod (1 - (n : ℤ)) (n + 1 : ℤ)).toNat

end

end A027951.P13385371042133120629

namespace A027951

/-- `A053296(n-(1-n)%(n+1))` -/
def P13385371042133120629.Spec : Prop :=
  ∀ n, P13385371042133120629.a n = A027951 (n + 3)

end A027951

/-! ## A027951.P1033178640995417843

`record[A053296(n)/A053296(A142150(n))]`
-/

namespace A027951.P1033178640995417843
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053296 n : ℚ) / (A053296 (A142150 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027951.P1033178640995417843

namespace A027951

/-- `record[A053296(n)/A053296(A142150(n))]` -/
def P1033178640995417843.Spec : Prop :=
  ∀ n, P1033178640995417843.a n = (A027951 (n + 3) : ℚ)

end A027951

/-!
# A027952: a(n) = T(2n,n+4), T given by A027948.

The programs for A027952, the canonical program `A027952.P15748276642782626835` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027952 has offset 4).

The definition of A027952 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027952.P15748276642782626835

`ogf((1-2x+175x^2-33x^3+408x^4-614x^5+587x^6-414x^7+201x^8-64x^9+12x^10-x^11)/(1-12x+64x^2-201x^3+414x^4-588x^5+588x^6-414x^7+201x^8-64x^9+12x^10-x^11))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027952

/-- `ogf((1-2x+175x^2-33x^3+408x^4-614x^5+587x^6-414x^7+201x^8-64x^9+12x^10-x^11)/(1-12x+64x^2-201x^3+414x^4-588x^5+588x^6-414x^7+201x^8-64x^9+12x^10-x^11))` -/
def P15748276642782626835.Spec : Prop :=
  ∀ n, P15748276642782626835.a n = A027952 (n + 4)

theorem P15748276642782626835.correct : P15748276642782626835.Spec := by
  intro n
  simp only [A027952, Nat.add_sub_cancel]

end A027952

/-! ## A027952.P14487123218290733274

`A053309(record[n*n%2])`
-/

namespace A027952.P14487123218290733274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053309 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A027952.P14487123218290733274

namespace A027952

/-- `A053309(record[n*n%2])` -/
def P14487123218290733274.Spec : Prop :=
  ∀ n, P14487123218290733274.a n = A027952 (n + 4)

end A027952

/-!
# A027953: a(0)=1, a(n) = Fibonacci(2n+4) - (2n+3).

The programs for A027953, the canonical program `A027953.P11596283523496830551` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027953 has offset 0).

The definition of A027953 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027953.P11596283523496830551

`ogf((1-2x+7x^2-5x^3+x^4)/(1-5x+8x^2-5x^3+x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027953

/-- `ogf((1-2x+7x^2-5x^3+x^4)/(1-5x+8x^2-5x^3+x^4))` -/
def P11596283523496830551.Spec : Prop :=
  ∀ n, P11596283523496830551.a n = A027953 n

theorem P11596283523496830551.correct : P11596283523496830551.Spec := by
  intro n
  simp only [A027953]

end A027953

/-! ## A027953.P17543101972948348523

`record[1-(a(n-1)-a(n-2)+n)]` with `a(0)=1, a(1)=1`
-/

namespace A027953.P17543101972948348523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  1 - (f1 (n - 1) - f1 (n - 2) + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027953.P17543101972948348523

namespace A027953

/-- `record[1-(a(n-1)-a(n-2)+n)]` -/
def P17543101972948348523.Spec : Prop :=
  ∀ n, P17543101972948348523.a n = A027953 n

end A027953

/-! ## A027953.P11941183893018074352

`record[A355020(n)-n]`
-/

namespace A027953.P11941183893018074352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355020 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027953.P11941183893018074352

namespace A027953

/-- `record[A355020(n)-n]` -/
def P11941183893018074352.Spec : Prop :=
  ∀ n, P11941183893018074352.a n = A027953 n

end A027953

/-! ## A027953.P5129157106450170304

`record[A360705(n)-n]`
-/

namespace A027953.P5129157106450170304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360705 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027953.P5129157106450170304

namespace A027953

/-- `record[A360705(n)-n]` -/
def P5129157106450170304.Spec : Prop :=
  ∀ n, P5129157106450170304.a n = A027953 n

end A027953

/-! ## A027953.P4903205789971769395

`record[A065220(2*n)+1]`
-/

namespace A027953.P4903205789971769395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065220 (2 * n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027953.P4903205789971769395

namespace A027953

/-- `record[A065220(2*n)+1]` -/
def P4903205789971769395.Spec : Prop :=
  ∀ n, P4903205789971769395.a n = A027953 n

end A027953

/-! ## A027953.P13835694225715754549

`record[A054452(n)+1-n]`
-/

namespace A027953.P13835694225715754549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054452 n + (1 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027953.P13835694225715754549

namespace A027953

/-- `record[A054452(n)+1-n]` -/
def P13835694225715754549.Spec : Prop :=
  ∀ n, P13835694225715754549.a n = A027953 n

end A027953

/-! ## A027953.P8094842046321330115

`record[1-(A119282(n)+n)]`
-/

namespace A027953.P8094842046321330115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A119282 n + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027953.P8094842046321330115

namespace A027953

/-- `record[1-(A119282(n)+n)]` -/
def P8094842046321330115.Spec : Prop :=
  ∀ n, P8094842046321330115.a n = A027953 n

end A027953

/-! ## A027953.P17701196309601214475

`record[A055588(n)-2*n]`
-/

namespace A027953.P17701196309601214475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055588 n - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027953.P17701196309601214475

namespace A027953

/-- `record[A055588(n)-2*n]` -/
def P17701196309601214475.Spec : Prop :=
  ∀ n, P17701196309601214475.a n = A027953 n

end A027953

/-! ## A027953.P16373210192808948402

`record[∑[A001519(n)]-n-n]`
-/

namespace A027953.P16373210192808948402
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027953.P16373210192808948402

namespace A027953

/-- `record[∑[A001519(n)]-n-n]` -/
def P16373210192808948402.Spec : Prop :=
  ∀ n, P16373210192808948402.a n = A027953 n

end A027953

/-! ## A027953.P1832248139619795825

`record[A001611(2*n)-2*n]`
-/

namespace A027953.P1832248139619795825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (2 * n) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027953.P1832248139619795825

namespace A027953

/-- `record[A001611(2*n)-2*n]` -/
def P1832248139619795825.Spec : Prop :=
  ∀ n, P1832248139619795825.a n = A027953 n

end A027953

/-! ## A027953.P16593764758355874939

`record[A000045(2*n)+1-2*n]`
-/

namespace A027953.P16593764758355874939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) + (1 - (2 * n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027953.P16593764758355874939

namespace A027953

/-- `record[A000045(2*n)+1-2*n]` -/
def P16593764758355874939.Spec : Prop :=
  ∀ n, P16593764758355874939.a n = A027953 n

end A027953

/-! ## A027953.P3087670990429091511

`record[(-1)^n*A000045(n)-(n-1)]`
-/

namespace A027953.P3087670990429091511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A000045 n - ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027953.P3087670990429091511

namespace A027953

/-- `record[(-1)^n*A000045(n)-(n-1)]` -/
def P3087670990429091511.Spec : Prop :=
  ∀ n, P3087670990429091511.a n = A027953 n

end A027953

/-! ## A027953.P11183685672097535994

`A001924(A004277(n))`
-/

namespace A027953.P11183685672097535994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 (A004277 n).toNat

end

end A027953.P11183685672097535994

namespace A027953

/-- `A001924(A004277(n))` -/
def P11183685672097535994.Spec : Prop :=
  ∀ n, P11183685672097535994.a n = A027953 n

end A027953

/-! ## A027953.P3464771394922969682

`record[A088305(n)-A004273(n)]`
-/

namespace A027953.P3464771394922969682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 n - A004273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027953.P3464771394922969682

namespace A027953

/-- `record[A088305(n)-A004273(n)]` -/
def P3464771394922969682.Spec : Prop :=
  ∀ n, P3464771394922969682.a n = A027953 n

end A027953

/-! ## A027953.P15418084131879879291

`A294152(n+1)+A088305(n)`
-/

namespace A027953.P15418084131879879291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294152 (n + 1) + A088305 n

end

end A027953.P15418084131879879291

namespace A027953

/-- `A294152(n+1)+A088305(n)` -/
def P15418084131879879291.Spec : Prop :=
  ∀ n, P15418084131879879291.a n = A027953 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15418084131879879291.correct : P15418084131879879291.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027953, Nat.add_sub_cancel, A027953.P15418084131879879291.a, A027953.P11596283523496830551.a, A088305, A088305.P15158109030213123408.a, A294152, A294152.P3234085941456159962.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -2, 7, -5, 1] [1, -5, 8, -5, 1] [1] [1, -5, 8, -5, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A027953

/-! ## A027953.P9677747321343916937

`A001924(2*n)+A000007(n)`
-/

namespace A027953.P9677747321343916937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001924 (2 * n) + A000007 n

end

end A027953.P9677747321343916937

namespace A027953

/-- `A001924(2*n)+A000007(n)` -/
def P9677747321343916937.Spec : Prop :=
  ∀ n, P9677747321343916937.a n = A027953 n

end A027953

/-! ## A027953.P5140999500683083756

`A179865(n+1)+A152895(n+1)`
-/

namespace A027953.P5140999500683083756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179865 (n + 1) + A152895 (n + 1)

end

end A027953.P5140999500683083756

namespace A027953

/-- `A179865(n+1)+A152895(n+1)` -/
def P5140999500683083756.Spec : Prop :=
  ∀ n, P5140999500683083756.a n = A027953 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5140999500683083756.correct : P5140999500683083756.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027953, Nat.add_sub_cancel, A027953.P5140999500683083756.a, A027953.P11596283523496830551.a, A152895, A152895.P879316683197725997.a, A179865, A179865.P16204913461718269987.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, -2, 7, -5, 1] [1, -5, 8, -5, 1] [1, -6, 13, -13, 6, -1] [1, -11, 51, -131, 206, -206, 131, -51, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, -2, 3, -1] [1, -3, 3, -1] [1, -8, 24, -34, 24, -8, 1] [1, -11, 51, -131, 206, -206, 131, -51, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A027953

/-! ## A027953.P3374743647142112143

`A114580((n+1)²+1)`
-/

namespace A027953.P3374743647142112143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114580 ((n + 1) ^ 2 + 1)

end

end A027953.P3374743647142112143

namespace A027953

/-- `A114580((n+1)²+1)` -/
def P3374743647142112143.Spec : Prop :=
  ∀ n, P3374743647142112143.a n = A027953 n

end A027953

/-!
# A027954: a(n) = T(2n+1, n+2), T given by A027948.

The programs for A027954, the canonical program `A027954.P3896672179378768640` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027954 has offset 1).

The definition of A027954 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027954.P3896672179378768640

`ogf((1-2x+25x^2-29x^3+19x^4-7x^5+x^6)/(1-7x+19x^2-26x^3+19x^4-7x^5+x^6))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027954

/-- `ogf((1-2x+25x^2-29x^3+19x^4-7x^5+x^6)/(1-7x+19x^2-26x^3+19x^4-7x^5+x^6))` -/
def P3896672179378768640.Spec : Prop :=
  ∀ n, P3896672179378768640.a n = A027954 (n + 1)

theorem P3896672179378768640.correct : P3896672179378768640.Spec := by
  intro n
  simp only [A027954, Nat.add_sub_cancel]

end A027954

/-! ## A027954.P9362262370411816582

`A014166(round(sqrt(n²+1))+n)`
-/

namespace A027954.P9362262370411816582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014166 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ)) + (n : ℤ)).toNat

end

end A027954.P9362262370411816582

namespace A027954

/-- `A014166(round(sqrt(n²+1))+n)` -/
def P9362262370411816582.Spec : Prop :=
  ∀ n, P9362262370411816582.a n = A027954 (n + 1)

end A027954

/-! ## A027954.P11355676143309747501

`record[A014166(A006257(n)+1)]`
-/

namespace A027954.P11355676143309747501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014166 (A006257 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027954.P11355676143309747501

namespace A027954

/-- `record[A014166(A006257(n)+1)]` -/
def P11355676143309747501.Spec : Prop :=
  ∀ n, P11355676143309747501.a n = A027954 (n + 1)

end A027954

/-! ## A027954.P12281042313091988116

`A014166(2*n)-(A057427(n)-1)`
-/

namespace A027954.P12281042313091988116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014166 (2 * n) - (A057427 n - 1)

end

end A027954.P12281042313091988116

namespace A027954

/-- `A014166(2*n)-(A057427(n)-1)` -/
def P12281042313091988116.Spec : Prop :=
  ∀ n, P12281042313091988116.a n = A027954 (n + 1)

end A027954

/-! ## A027954.P3048568600040432483

`A014166(2*n)+A000038(n)/2`
-/

namespace A027954.P3048568600040432483
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014166 (2 * n) : ℚ) + (A000038 n : ℚ) / 2

end

end A027954.P3048568600040432483

namespace A027954

/-- `A014166(2*n)+A000038(n)/2` -/
def P3048568600040432483.Spec : Prop :=
  ∀ n, P3048568600040432483.a n = (A027954 (n + 1) : ℚ)

end A027954

/-! ## A027954.P1444113713500748867

`A014166(2*n)+A010051(3*(n+1))`
-/

namespace A027954.P1444113713500748867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014166 (2 * n) + A010051 (3 * (n + 1))

end

end A027954.P1444113713500748867

namespace A027954

/-- `A014166(2*n)+A010051(3*(n+1))` -/
def P1444113713500748867.Spec : Prop :=
  ∀ n, P1444113713500748867.a n = A027954 (n + 1)

end A027954

/-! ## A027954.P4234410126836810958

`A354034(A002061(2*n+1))+A014166(2*n)`
-/

namespace A027954.P4234410126836810958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354034 (A002061 (2 * n + 1)).toNat + A014166 (2 * n)

end

end A027954.P4234410126836810958

namespace A027954

/-- `A354034(A002061(2*n+1))+A014166(2*n)` -/
def P4234410126836810958.Spec : Prop :=
  ∀ n, P4234410126836810958.a n = A027954 (n + 1)

end A027954

/-! ## A027954.P12460704315592794520

`A210216(A097080(n+2))`
-/

namespace A027954.P12460704315592794520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210216 (A097080 (n + 2)).toNat

end

end A027954.P12460704315592794520

namespace A027954

/-- `A210216(A097080(n+2))` -/
def P12460704315592794520.Spec : Prop :=
  ∀ n, P12460704315592794520.a n = A027954 (n + 1)

end A027954

/-! ## A027954.P12635443805465766660

`A049084(A069894(n))+A014166(2*n)`
-/

namespace A027954.P12635443805465766660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (A069894 n).toNat + A014166 (2 * n)

end

end A027954.P12635443805465766660

namespace A027954

/-- `A049084(A069894(n))+A014166(2*n)` -/
def P12635443805465766660.Spec : Prop :=
  ∀ n, P12635443805465766660.a n = A027954 (n + 1)

end A027954

/-!
# A027955: a(n) = T(2n+1, n+3), T given by A027948.

The programs for A027955, the canonical program `A027955.P14368415723775064524` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027955 has offset 2).

The definition of A027955 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027955.P14368415723775064524

`ogf((1-2x+63x^2-70x^3+85x^4-71x^5+34x^6-9x^7+x^8)/(1-9x+34x^2-71x^3+90x^4-71x^5+34x^6-9x^7+x^8))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027955

/-- `ogf((1-2x+63x^2-70x^3+85x^4-71x^5+34x^6-9x^7+x^8)/(1-9x+34x^2-71x^3+90x^4-71x^5+34x^6-9x^7+x^8))` -/
def P14368415723775064524.Spec : Prop :=
  ∀ n, P14368415723775064524.a n = A027955 (n + 2)

theorem P14368415723775064524.correct : P14368415723775064524.Spec := by
  intro n
  simp only [A027955, Nat.add_sub_cancel]

end A027955

/-! ## A027955.P8045204671862506783

`record[A053295(n)^(n%2)]`
-/

namespace A027955.P8045204671862506783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053295 n ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027955.P8045204671862506783

namespace A027955

/-- `record[A053295(n)^(n%2)]` -/
def P8045204671862506783.Spec : Prop :=
  ∀ n, P8045204671862506783.a n = A027955 (n + 2)

end A027955

/-! ## A027955.P11893493600567343976

`A053295(eq[n, n*gcd(2, n)])`
-/

namespace A027955.P11893493600567343976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053295 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A027955.P11893493600567343976

namespace A027955

/-- `A053295(eq[n, n*gcd(2, n)])` -/
def P11893493600567343976.Spec : Prop :=
  ∀ n, P11893493600567343976.a n = A027955 (n + 2)

end A027955

/-! ## A027955.P14878586630950992323

`record[gcd(A007814(n+2), A053295(n))]`
-/

namespace A027955.P14878586630950992323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007814 (n + 2)) (A053295 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027955.P14878586630950992323

namespace A027955

/-- `record[gcd(A007814(n+2), A053295(n))]` -/
def P14878586630950992323.Spec : Prop :=
  ∀ n, (P14878586630950992323.a n : ℤ) = A027955 (n + 2)

end A027955

/-!
# A027956: a(n) = T(2n+1, n+4), T given by A027948.

The programs for A027956, the canonical program `A027956.P15828116614853378952` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027956 has offset 3).

The definition of A027956 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027956.P15828116614853378952

`ogf((1-2x+129x^2-78x^3+246x^4-329x^5+266x^6-148x^7+53x^8-11x^9+x^10)/(1-11x+53x^2-148x^3+266x^4-322x^5+266x^6-148x^7+53x^8-11x^9+x^10))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027956

/-- `ogf((1-2x+129x^2-78x^3+246x^4-329x^5+266x^6-148x^7+53x^8-11x^9+x^10)/(1-11x+53x^2-148x^3+266x^4-322x^5+266x^6-148x^7+53x^8-11x^9+x^10))` -/
def P15828116614853378952.Spec : Prop :=
  ∀ n, P15828116614853378952.a n = A027956 (n + 3)

theorem P15828116614853378952.correct : P15828116614853378952.Spec := by
  intro n
  simp only [A027956, Nat.add_sub_cancel]

end A027956

/-! ## A027956.P10499782025491709337

`A053308(record[n*n%2])`
-/

namespace A027956.P10499782025491709337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053308 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A027956.P10499782025491709337

namespace A027956

/-- `A053308(record[n*n%2])` -/
def P10499782025491709337.Spec : Prop :=
  ∀ n, P10499782025491709337.a n = A027956 (n + 3)

end A027956

/-! ## A027956.P11666320715881333998

`record[A053308(or(1, n)%(n+1))]`
-/

namespace A027956.P11666320715881333998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053308 (Nat.lor 1 n % (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027956.P11666320715881333998

namespace A027956

/-- `record[A053308(or(1, n)%(n+1))]` -/
def P11666320715881333998.Spec : Prop :=
  ∀ n, P11666320715881333998.a n = A027956 (n + 3)

end A027956

/-!
# A027957: a(n) = greatest number in row n of array T given by A027948.

The programs for A027957, there is no canonical definition to state claims against.
-/

/-! ## A027957.P17575897845212575553

`A096601(or(A002378(n), A144001(n+2)))`
-/

namespace A027957.P17575897845212575553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096601 (Int.lor (A002378 n) (A144001 (n + 2))).toNat

end

end A027957.P17575897845212575553

/-! ## A027957.P17655074922795843391

`A086013(n)+A003056(A014535(3*n+1))`
-/

namespace A027957.P17655074922795843391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086013 n + A003056 (A014535 (3 * n + 1)).toNat

end

end A027957.P17655074922795843391

/-!
# A027958: a(n) = T(n,m) + T(n,m+1) + ... + T(n,n), where m = floor((n+2)/2), T given by A027948.

The programs for A027958, the canonical program `A027958.P13284680437385059280` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027958 has offset 1).

The definition of A027958 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027958.P1337254447230207123

`ogf((1-x-2x^2+x^3+6x^4-2x^6)/(1-2x-4x^2+8x^3+4x^4-8x^5-x^6+2x^7))`
-/

namespace A027958.P1337254447230207123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -2, 1, 6, 0, -2] [1, -2, -4, 8, 4, -8, -1, 2] n

end

end A027958.P1337254447230207123

namespace A027958

/-- `ogf((1-x-2x^2+x^3+6x^4-2x^6)/(1-2x-4x^2+8x^3+4x^4-8x^5-x^6+2x^7))` -/
def P1337254447230207123.Spec : Prop :=
  ∀ n, P1337254447230207123.a n = A027958 (n + 1)

end A027958

/-! ## A027958.P13284680437385059280

`(3+(-1)^(n+1)+2^(n+2)-(-1)^(n+1)*A000045(n+2)-A000045(n+5))/2`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027958

/-- `(3+(-1)^(n+1)+2^(n+2)-(-1)^(n+1)*A000045(n+2)-A000045(n+5))/2` -/
def P13284680437385059280.Spec : Prop :=
  ∀ n, P13284680437385059280.a n = (A027958 (n + 1) : ℚ)

end A027958

/-! ## A027958.P14156817934296809103

`A000079(n+1)-A226538(A014601(n))`
-/

namespace A027958.P14156817934296809103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - A226538 (A014601 n).toNat

end

end A027958.P14156817934296809103

namespace A027958

/-- `A000079(n+1)-A226538(A014601(n))` -/
def P14156817934296809103.Spec : Prop :=
  ∀ n, P14156817934296809103.a n = A027958 (n + 1)

end A027958

/-! ## A027958.P3642520471609636117

`A011782(n+2)-A226538(A014601(n))`
-/

namespace A027958.P3642520471609636117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 2) - A226538 (A014601 n).toNat

end

end A027958.P3642520471609636117

namespace A027958

/-- `A011782(n+2)-A226538(A014601(n))` -/
def P3642520471609636117.Spec : Prop :=
  ∀ n, P3642520471609636117.a n = A027958 (n + 1)

end A027958

/-! ## A027958.P1470057513011160218

`A131577(n+2)-A226538(A014601(n))`
-/

namespace A027958.P1470057513011160218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (n + 2) - A226538 (A014601 n).toNat

end

end A027958.P1470057513011160218

namespace A027958

/-- `A131577(n+2)-A226538(A014601(n))` -/
def P1470057513011160218.Spec : Prop :=
  ∀ n, P1470057513011160218.a n = A027958 (n + 1)

end A027958

/-! ## A027958.P4190987345774942277

`A166444(n+3)-A226538(A014601(n))`
-/

namespace A027958.P4190987345774942277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 (n + 3) - A226538 (A014601 n).toNat

end

end A027958.P4190987345774942277

namespace A027958

/-- `A166444(n+3)-A226538(A014601(n))` -/
def P4190987345774942277.Spec : Prop :=
  ∀ n, P4190987345774942277.a n = A027958 (n + 1)

end A027958

/-! ## A027958.P14997695750906121003

`2*A000079(n)-A226538(A014601(n))`
-/

namespace A027958.P14997695750906121003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000079 n - A226538 (A014601 n).toNat

end

end A027958.P14997695750906121003

namespace A027958

/-- `2*A000079(n)-A226538(A014601(n))` -/
def P14997695750906121003.Spec : Prop :=
  ∀ n, P14997695750906121003.a n = A027958 (n + 1)

end A027958

/-!
# A027959: a(n) = Sum_{k=m..n} T(k,n-k), where m = floor((n+1)/2); a(n) is the n-th diagonal-sum of left justified array T given by A027948.

The programs for A027959, the canonical program `A027959.P3404195364708109400` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027959 has offset 1).

The definition of A027959 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027959.P16597840197850229823

`ogf((1+x-x^2-x^3+x^4)/(1-3x^2-x^3+3x^4+x^5-x^6))`
-/

namespace A027959.P16597840197850229823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, -1, 1] [1, 0, -3, -1, 3, 1, -1] n

end

end A027959.P16597840197850229823

namespace A027959

/-- `ogf((1+x-x^2-x^3+x^4)/(1-3x^2-x^3+3x^4+x^5-x^6))` -/
def P16597840197850229823.Spec : Prop :=
  ∀ n, P16597840197850229823.a n = A027959 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16597840197850229823.correct : P16597840197850229823.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027959, Nat.add_sub_cancel, A027959.P16597840197850229823.a, A027959.P3404195364708109400.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A027959

/-! ## A027959.P3404195364708109400

`3*a(n-2)+a(n-3)-3*a(n-4)-a(n-5)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=7`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027959

/-- `3*a(n-2)+a(n-3)-3*a(n-4)-a(n-5)+a(n-6)` -/
def P3404195364708109400.Spec : Prop :=
  ∀ n, P3404195364708109400.a n = A027959 (n + 1)

theorem P3404195364708109400.correct : P3404195364708109400.Spec := by
  intro n
  simp only [A027959, Nat.add_sub_cancel]

end A027959

/-! ## A027959.P16018605126575844247

`A079398(2*n)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A027959.P16018605126575844247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A079398 (2 * n) + a (n - 2)

end

end A027959.P16018605126575844247

namespace A027959

/-- `A079398(2*n)+a(n-2)` -/
def P16018605126575844247.Spec : Prop :=
  ∀ n, P16018605126575844247.a n = A027959 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16018605126575844247.correct : P16018605126575844247.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027959] [A027959.P16018605126575844247.a, A027959.P3404195364708109400.a] [A079398, A079398.P2434766597343284975.a]

end A027959

/-! ## A027959.P7470401488550904097

`∑[A027947(n-1)-a(n-1)]` with `a(0)=1`
-/

namespace A027959.P7470401488550904097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A027947 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027959.P7470401488550904097

namespace A027959

/-- `∑[A027947(n-1)-a(n-1)]` -/
def P7470401488550904097.Spec : Prop :=
  ∀ n, P7470401488550904097.a n = A027959 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7470401488550904097.correct : P7470401488550904097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027959] [A027959.P7470401488550904097.f1, A027959.P7470401488550904097.a, A027959.P3404195364708109400.a] [A027947, A027947.P16737674988158166657.a]

end A027959

/-! ## A027959.P9635580473817396406

`∑[A122514(n)+A033999(n)]`
-/

namespace A027959.P9635580473817396406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122514 n + A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027959.P9635580473817396406

namespace A027959

/-- `∑[A122514(n)+A033999(n)]` -/
def P9635580473817396406.Spec : Prop :=
  ∀ n, P9635580473817396406.a n = A027959 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9635580473817396406.correct : P9635580473817396406.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027959] [A027959.P9635580473817396406.f1, A027959.P9635580473817396406.a, A027959.P3404195364708109400.a] [A033999, A033999.P17703899380244199787.a, A122514, A122514.P9485789262691883182.a]

end A027959

/-! ## A027959.P12485153113370202759

`∑[A033999(n)+A017817(2*n+1)]`
-/

namespace A027959.P12485153113370202759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n + A017817 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027959.P12485153113370202759

namespace A027959

/-- `∑[A033999(n)+A017817(2*n+1)]` -/
def P12485153113370202759.Spec : Prop :=
  ∀ n, P12485153113370202759.a n = A027959 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12485153113370202759.correct : P12485153113370202759.Spec := by
  sequence_tactic Tactics.window7_closers_references [A027959] [A027959.P12485153113370202759.f1, A027959.P12485153113370202759.a, A027959.P3404195364708109400.a] [A017817, A017817.P4242853834404923870.a, A033999, A033999.P17703899380244199787.a]

end A027959

/-! ## A027959.P3365255154060275971

`A122521(record[6-xor(3, -n)])-A000035(n)`
-/

namespace A027959.P3365255154060275971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - Int.xor 3 (-(n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122521 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - A000035 n

end

end A027959.P3365255154060275971

namespace A027959

/-- `A122521(record[6-xor(3, -n)])-A000035(n)` -/
def P3365255154060275971.Spec : Prop :=
  ∀ n, P3365255154060275971.a n = A027959 (n + 1)

end A027959

/-! ## A027959.P13893229986950355779

`A000035(n+1)+∑[A017817(2*n+1)]`
-/

namespace A027959.P13893229986950355779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017817 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027959.P13893229986950355779

namespace A027959

/-- `A000035(n+1)+∑[A017817(2*n+1)]` -/
def P13893229986950355779.Spec : Prop :=
  ∀ n, P13893229986950355779.a n = A027959 (n + 1)

end A027959

/-!
# A027961: a(n) = Lucas(n+2) - 3.

The programs for A027961, the canonical program `A027961.P13202310482480175231` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027961 has offset 1).

The definition of A027961 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000032(n+3)-3` (program `A027961.P13202310482480175231`, by `A027961.P13202310482480175231.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A027961.P15656287999089951912

`ogf((1+2x)/(1-2x+x^3))`
-/

namespace A027961.P15656287999089951912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -2, 0, 1] n

end

end A027961.P15656287999089951912

namespace A027961

/-- `ogf((1+2x)/(1-2x+x^3))` -/
def P15656287999089951912.Spec : Prop :=
  ∀ n, P15656287999089951912.a n = A027961 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15656287999089951912.correct : P15656287999089951912.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027961] [A027961.P15656287999089951912.a, A027961.P13202310482480175231.a] [A000032, A000032.P8352177345629330861.a]

end A027961

/-! ## A027961.P14284898692789304593

`a(n-1)+a(n-2)+3` with `a(0)=1, a(1)=4`
-/

namespace A027961.P14284898692789304593
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 1) + a (n - 2) + 3

end

end A027961.P14284898692789304593

namespace A027961

/-- `a(n-1)+a(n-2)+3` -/
def P14284898692789304593.Spec : Prop :=
  ∀ n, (P14284898692789304593.a n : ℤ) = A027961 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14284898692789304593.correct : P14284898692789304593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027961] [A027961.P14284898692789304593.a, A027961.P13202310482480175231.a] [A000032, A000032.P8352177345629330861.a]

end A027961

/-! ## A027961.P2834360512512457337

`2*a(n-1)-a(n-3)` with `a(0)=1, a(1)=4, a(2)=8`
-/

namespace A027961.P2834360512512457337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 8] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A027961.P2834360512512457337

namespace A027961

/-- `2*a(n-1)-a(n-3)` -/
def P2834360512512457337.Spec : Prop :=
  ∀ n, P2834360512512457337.a n = A027961 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2834360512512457337.correct : P2834360512512457337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027961] [A027961.P2834360512512457337.a, A027961.P13202310482480175231.a] [A000032, A000032.P8352177345629330861.a]

end A027961

/-! ## A027961.P13202310482480175231

`A000032(n+3)-3`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027961

/-- `A000032(n+3)-3` -/
def P13202310482480175231.Spec : Prop :=
  ∀ n, P13202310482480175231.a n = A027961 (n + 1)

theorem P13202310482480175231.correct : P13202310482480175231.Spec := by
  intro n
  simp only [A027961, Nat.add_sub_cancel]

end A027961

/-! ## A027961.P11238929340888070707

`A000204(n+3)-3`
-/

namespace A027961.P11238929340888070707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 3) - 3

end

end A027961.P11238929340888070707

namespace A027961

/-- `A000204(n+3)-3` -/
def P11238929340888070707.Spec : Prop :=
  ∀ n, P11238929340888070707.a n = A027961 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11238929340888070707.correct : P11238929340888070707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027961] [A027961.P11238929340888070707.a, A027961.P13202310482480175231.a] [A000032, A000032.P8352177345629330861.a, A000204, A000204.P16665566879852712575.a]

end A027961

/-! ## A027961.P2632593210344301781

`A000045(n+4)+A000045(n+2)-3`
-/

namespace A027961.P2632593210344301781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 4) + A000045 (n + 2) - 3

end

end A027961.P2632593210344301781

namespace A027961

/-- `A000045(n+4)+A000045(n+2)-3` -/
def P2632593210344301781.Spec : Prop :=
  ∀ n, P2632593210344301781.a n = A027961 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2632593210344301781.correct : P2632593210344301781.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027961] [A027961.P2632593210344301781.a, A027961.P13202310482480175231.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A027961

/-! ## A027961.P10340133880152106284

`floor(∑[ϕ^(n+1)])`
-/

namespace A027961.P10340133880152106284
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A027961.P10340133880152106284

namespace A027961

/-- `floor(∑[ϕ^(n+1)])` -/
def P10340133880152106284.Spec : Prop :=
  ∀ n, P10340133880152106284.a n = A027961 (n + 1)

end A027961

/-! ## A027961.P11164508137272749406

`ceil(tan(5)+ϕ^(n+3))`
-/

namespace A027961.P11164508137272749406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tan (5 : ℝ) + Real.goldenRatio ^ (n + 3)⌉

end

end A027961.P11164508137272749406

namespace A027961

/-- `ceil(tan(5)+ϕ^(n+3))` -/
def P11164508137272749406.Spec : Prop :=
  ∀ n, P11164508137272749406.a n = A027961 (n + 1)

end A027961

/-! ## A027961.P16278217596068345054

`ceil(ϕ^(n+3)-sinh(2))`
-/

namespace A027961.P16278217596068345054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio ^ (n + 3) - Real.sinh (2 : ℝ)⌉

end

end A027961.P16278217596068345054

namespace A027961

/-- `ceil(ϕ^(n+3)-sinh(2))` -/
def P16278217596068345054.Spec : Prop :=
  ∀ n, P16278217596068345054.a n = A027961 (n + 1)

end A027961

/-! ## A027961.P13210431962465075874

`ceil(cot(6)+ϕ^(n+3))`
-/

namespace A027961.P13210431962465075874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cot (6 : ℝ) + Real.goldenRatio ^ (n + 3)⌉

end

end A027961.P13210431962465075874

namespace A027961

/-- `ceil(cot(6)+ϕ^(n+3))` -/
def P13210431962465075874.Spec : Prop :=
  ∀ n, P13210431962465075874.a n = A027961 (n + 1)

end A027961

/-! ## A027961.P16201541398878123166

`round(ϕ*a(n-1))+2` with `a(0)=1`
-/

namespace A027961.P16201541398878123166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ)) + 2

end

end A027961.P16201541398878123166

namespace A027961

/-- `round(ϕ*a(n-1))+2` -/
def P16201541398878123166.Spec : Prop :=
  ∀ n, P16201541398878123166.a n = A027961 (n + 1)

end A027961

/-! ## A027961.P10904322067168449679

`2-round(-(ϕ*a(n-1)))` with `a(0)=1`
-/

namespace A027961.P10904322067168449679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 - SequenceMachineLib.roundAway (-(Real.goldenRatio * (a (n - 1) : ℝ)))

end

end A027961.P10904322067168449679

namespace A027961

/-- `2-round(-(ϕ*a(n-1)))` -/
def P10904322067168449679.Spec : Prop :=
  ∀ n, P10904322067168449679.a n = A027961 (n + 1)

end A027961

/-! ## A027961.P2834435322609225612

`floor(ϕ*∑[ϕ*a(n-1)])` with `a(0)=1`
-/

namespace A027961.P2834435322609225612
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1] fun n f1 =>
  Real.goldenRatio * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (∑ j ∈ Finset.range (n + 1), f1 j)⌋

end

end A027961.P2834435322609225612

namespace A027961

/-- `floor(ϕ*∑[ϕ*a(n-1)])` -/
def P2834435322609225612.Spec : Prop :=
  ∀ n, P2834435322609225612.a n = A027961 (n + 1)

end A027961

/-! ## A027961.P1319193493325062980

`∑[a(n-1)+a(n-2)]` with `a(0)=1, a(1)=3`
-/

namespace A027961.P1319193493325062980
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027961.P1319193493325062980

namespace A027961

/-- `∑[a(n-1)+a(n-2)]` -/
def P1319193493325062980.Spec : Prop :=
  ∀ n, (P1319193493325062980.a n : ℤ) = A027961 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1319193493325062980.correct : P1319193493325062980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027961] [A027961.P1319193493325062980.f1, A027961.P1319193493325062980.a, A027961.P13202310482480175231.a] [A000032, A000032.P8352177345629330861.a]

end A027961

/-! ## A027961.P8462398673072348185

`round(ϕ^C(n+3, n+2))-3`
-/

namespace A027961.P8462398673072348185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ Nat.choose (n + 3) (n + 2)) - 3

end

end A027961.P8462398673072348185

namespace A027961

/-- `round(ϕ^C(n+3, n+2))-3` -/
def P8462398673072348185.Spec : Prop :=
  ∀ n, P8462398673072348185.a n = A027961 (n + 1)

end A027961

/-! ## A027961.P8765048446908397432

`round(a(n-1)+ϕ^(n+1))` with `a(0)=1`
-/

namespace A027961.P8765048446908397432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℝ) + Real.goldenRatio ^ (n + 1))

end

end A027961.P8765048446908397432

namespace A027961

/-- `round(a(n-1)+ϕ^(n+1))` -/
def P8765048446908397432.Spec : Prop :=
  ∀ n, P8765048446908397432.a n = A027961 (n + 1)

end A027961

/-! ## A027961.P10562464348940615794

`ceil(∑[ϕ^((n+1)%(2*n+1))])`
-/

namespace A027961.P10562464348940615794
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ ((n + 1) % (2 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A027961.P10562464348940615794

namespace A027961

/-- `ceil(∑[ϕ^((n+1)%(2*n+1))])` -/
def P10562464348940615794.Spec : Prop :=
  ∀ n, P10562464348940615794.a n = A027961 (n + 1)

end A027961

/-! ## A027961.P18207658060921953781

`4-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A027961.P18207658060921953781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 - (1 - a (n - 1) - a (n - 2))

end

end A027961.P18207658060921953781

namespace A027961

/-- `4-floor(1-a(n-1)-a(n-2))` -/
def P18207658060921953781.Spec : Prop :=
  ∀ n, P18207658060921953781.a n = A027961 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18207658060921953781.correct : P18207658060921953781.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027961] [A027961.P18207658060921953781.a, A027961.P13202310482480175231.a] [A000032, A000032.P8352177345629330861.a]

end A027961

/-! ## A027961.P16121386685726228293

`∑[a(n-1)-(a(n-3)-a(n-1))]` with `a(0)=1, a(1)=3, a(2)=4`
-/

namespace A027961.P16121386685726228293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 4] fun n f1 =>
  f1 (n - 1) - (f1 (n - 3) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027961.P16121386685726228293

namespace A027961

/-- `∑[a(n-1)-(a(n-3)-a(n-1))]` -/
def P16121386685726228293.Spec : Prop :=
  ∀ n, P16121386685726228293.a n = A027961 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16121386685726228293.correct : P16121386685726228293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027961] [A027961.P16121386685726228293.f1, A027961.P16121386685726228293.a, A027961.P13202310482480175231.a] [A000032, A000032.P8352177345629330861.a]

end A027961

/-! ## A027961.P17597968842404702067

`4-((1-a(n-1))%a(n-1)-a(n-2))` with `a(0)=1, a(1)=4`
-/

namespace A027961.P17597968842404702067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 - (Int.tmod (1 - a (n - 1)) (a (n - 1)) - a (n - 2))

end

end A027961.P17597968842404702067

namespace A027961

/-- `4-((1-a(n-1))%a(n-1)-a(n-2))` -/
def P17597968842404702067.Spec : Prop :=
  ∀ n, P17597968842404702067.a n = A027961 (n + 1)

end A027961

/-!
# A027963: T(n,n+3), T given by A027960.

The programs for A027963, the canonical program `A027963.P16211324344790606270` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027963 has offset 3).

The definition of A027963 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027963.P16211324344790606270

`A000032(n+7)-(3*(n+3)²+5*(n+3)+14)/2`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027963

/-- `A000032(n+7)-(3*(n+3)²+5*(n+3)+14)/2` -/
def P16211324344790606270.Spec : Prop :=
  ∀ n, P16211324344790606270.a n = (A027963 (n + 3) : ℚ)

end A027963

/-! ## A027963.P5077046267484441819

`A000045(n+8)+A000045(n+6)-(3*(n+3)²+5*(n+3)+14)/2`
-/

namespace A027963.P5077046267484441819
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 8) + A000045 (n + 6) : ℚ) - (3 * (n + 3) ^ 2 + 5 * (n + 3) + 14 : ℚ) / 2

end

end A027963.P5077046267484441819

namespace A027963

/-- `A000045(n+8)+A000045(n+6)-(3*(n+3)²+5*(n+3)+14)/2` -/
def P5077046267484441819.Spec : Prop :=
  ∀ n, P5077046267484441819.a n = (A027963 (n + 3) : ℚ)

end A027963

/-! ## A027963.P2013928381049196696

`ogf((1+2x)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A027963.P2013928381049196696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -4, 5, -1, -2, 1] n

end

end A027963.P2013928381049196696

namespace A027963

/-- `ogf((1+2x)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P2013928381049196696.Spec : Prop :=
  ∀ n, P2013928381049196696.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P3056450203315128877

`∑[∑[ogf((1+2x)/(1-2x+x^3))]]`
-/

namespace A027963.P3056450203315128877
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -2, 0, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P3056450203315128877

namespace A027963

/-- `∑[∑[ogf((1+2x)/(1-2x+x^3))]]` -/
def P3056450203315128877.Spec : Prop :=
  ∀ n, P3056450203315128877.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P650075073565367189

`∑[∑[∑[a(n-1)+a(n-2)]]]` with `a(0)=1, a(1)=3`
-/

namespace A027963.P650075073565367189
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f3 =>
  f3 (n - 1) + f3 (n - 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P650075073565367189

namespace A027963

/-- `∑[∑[∑[a(n-1)+a(n-2)]]]` -/
def P650075073565367189.Spec : Prop :=
  ∀ n, (P650075073565367189.a n : ℤ) = A027963 (n + 3)

end A027963

/-! ## A027963.P10548261475507596918

`∑[A023537(n+1)]`
-/

namespace A027963.P10548261475507596918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023537 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P10548261475507596918

namespace A027963

/-- `∑[A023537(n+1)]` -/
def P10548261475507596918.Spec : Prop :=
  ∀ n, P10548261475507596918.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P233102591695591896

`∑[∑[A027961(n+1)]]`
-/

namespace A027963.P233102591695591896
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027961 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P233102591695591896

namespace A027963

/-- `∑[∑[A027961(n+1)]]` -/
def P233102591695591896.Spec : Prop :=
  ∀ n, P233102591695591896.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P6075231436565490737

`∑[∑[∑[A000032(n+1)]]]`
-/

namespace A027963.P6075231436565490737
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P6075231436565490737

namespace A027963

/-- `∑[∑[∑[A000032(n+1)]]]` -/
def P6075231436565490737.Spec : Prop :=
  ∀ n, P6075231436565490737.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P4464688044050541628

`∑[∑[∑[A000204(n+1)]]]`
-/

namespace A027963.P4464688044050541628
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P4464688044050541628

namespace A027963

/-- `∑[∑[∑[A000204(n+1)]]]` -/
def P4464688044050541628.Spec : Prop :=
  ∀ n, P4464688044050541628.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P1357840994357096665

`∑[∑[∑[A001610(n)+1]]]`
-/

namespace A027963.P1357840994357096665
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P1357840994357096665

namespace A027963

/-- `∑[∑[∑[A001610(n)+1]]]` -/
def P1357840994357096665.Spec : Prop :=
  ∀ n, P1357840994357096665.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P5117425764330719003

`∑[∑[∑[A329723(n+3)]]]`
-/

namespace A027963.P5117425764330719003
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329723 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P5117425764330719003

namespace A027963

/-- `∑[∑[∑[A329723(n+3)]]]` -/
def P5117425764330719003.Spec : Prop :=
  ∀ n, P5117425764330719003.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P7191538776689726773

`∑[∑[∑[A090244(2*n)]]]`
-/

namespace A027963.P7191538776689726773
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090244 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P7191538776689726773

namespace A027963

/-- `∑[∑[∑[A090244(2*n)]]]` -/
def P7191538776689726773.Spec : Prop :=
  ∀ n, P7191538776689726773.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P13333749840350549297

`∑[∑[A206417(n+1)+1]]`
-/

namespace A027963.P13333749840350549297
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206417 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P13333749840350549297

namespace A027963

/-- `∑[∑[A206417(n+1)+1]]` -/
def P13333749840350549297.Spec : Prop :=
  ∀ n, P13333749840350549297.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P10297882306081761928

`∑[∑[A014739(n+1)-1]]`
-/

namespace A027963.P10297882306081761928
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014739 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P10297882306081761928

namespace A027963

/-- `∑[∑[A014739(n+1)-1]]` -/
def P10297882306081761928.Spec : Prop :=
  ∀ n, P10297882306081761928.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P3935967342458618842

`∑[A192978(n)+(n+1)²]`
-/

namespace A027963.P3935967342458618842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192978 n + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P3935967342458618842

namespace A027963

/-- `∑[A192978(n)+(n+1)²]` -/
def P3935967342458618842.Spec : Prop :=
  ∀ n, P3935967342458618842.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P11551876304313983446

`∑[∑[A066982(n+2)+n]]`
-/

namespace A027963.P11551876304313983446
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066982 (n + 2) + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P11551876304313983446

namespace A027963

/-- `∑[∑[A066982(n+2)+n]]` -/
def P11551876304313983446.Spec : Prop :=
  ∀ n, P11551876304313983446.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P1020576241662606930

`∑[∑[∑[record[A000032(n)]]-1]]`
-/

namespace A027963.P1020576241662606930
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f4 (SequenceMachineLib.nth (fun j => ∀ l < j, f4 l < f4 j) n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P1020576241662606930

namespace A027963

/-- `∑[∑[∑[record[A000032(n)]]-1]]` -/
def P1020576241662606930.Spec : Prop :=
  ∀ n, P1020576241662606930.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P3515855705787662709

`∑[A023550(n+1)-(n+1)]`
-/

namespace A027963.P3515855705787662709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023550 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P3515855705787662709

namespace A027963

/-- `∑[A023550(n+1)-(n+1)]` -/
def P3515855705787662709.Spec : Prop :=
  ∀ n, P3515855705787662709.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P7922081923982705723

`∑[A027181(n+1)-(n+2)]`
-/

namespace A027963.P7922081923982705723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027181 (n + 1) - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P7922081923982705723

namespace A027963

/-- `∑[A027181(n+1)-(n+2)]` -/
def P7922081923982705723.Spec : Prop :=
  ∀ n, P7922081923982705723.a n = A027963 (n + 3)

end A027963

/-! ## A027963.P5100132282625468639

`∑[∑[∑[A000211(n+1)-2]]]`
-/

namespace A027963.P5100132282625468639
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000211 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027963.P5100132282625468639

namespace A027963

/-- `∑[∑[∑[A000211(n+1)-2]]]` -/
def P5100132282625468639.Spec : Prop :=
  ∀ n, P5100132282625468639.a n = A027963 (n + 3)

end A027963

/-!
# A027964: T(n,n+4), T given by A027960.

The programs for A027964, the canonical program `A027964.P3827288448520221100` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027964 has offset 4).

The definition of A027964 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027964.P3827288448520221100

`ogf((1+2x)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027964

/-- `ogf((1+2x)/(1-5x+9x^2-6x^3-x^4+3x^5-x^6))` -/
def P3827288448520221100.Spec : Prop :=
  ∀ n, P3827288448520221100.a n = A027964 (n + 4)

theorem P3827288448520221100.correct : P3827288448520221100.Spec := by
  intro n
  simp only [A027964, Nat.add_sub_cancel]

end A027964

/-! ## A027964.P416230988842967154

`∑[∑[∑[ogf((1+2x)/(1-2x+x^3))]]]`
-/

namespace A027964.P416230988842967154
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -2, 0, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027964.P416230988842967154

namespace A027964

/-- `∑[∑[∑[ogf((1+2x)/(1-2x+x^3))]]]` -/
def P416230988842967154.Spec : Prop :=
  ∀ n, P416230988842967154.a n = A027964 (n + 4)

end A027964

/-! ## A027964.P4648428431722420487

`∑[∑[∑[∑[a(n-1)+a(n-2)]]]]` with `a(0)=1, a(1)=3`
-/

namespace A027964.P4648428431722420487
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f4 =>
  f4 (n - 1) + f4 (n - 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027964.P4648428431722420487

namespace A027964

/-- `∑[∑[∑[∑[a(n-1)+a(n-2)]]]]` -/
def P4648428431722420487.Spec : Prop :=
  ∀ n, (P4648428431722420487.a n : ℤ) = A027964 (n + 4)

end A027964

/-! ## A027964.P7351199870556428184

`∑[A027963(n+3)]`
-/

namespace A027964.P7351199870556428184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027963 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027964.P7351199870556428184

namespace A027964

/-- `∑[A027963(n+3)]` -/
def P7351199870556428184.Spec : Prop :=
  ∀ n, P7351199870556428184.a n = A027964 (n + 4)

end A027964

/-! ## A027964.P13496406926747755777

`∑[∑[A023537(1+n)]]`
-/

namespace A027964.P13496406926747755777
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023537 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027964.P13496406926747755777

namespace A027964

/-- `∑[∑[A023537(1+n)]]` -/
def P13496406926747755777.Spec : Prop :=
  ∀ n, P13496406926747755777.a n = A027964 (n + 4)

end A027964

/-! ## A027964.P11356321833423614581

`∑[∑[∑[A027961(n+1)]]]`
-/

namespace A027964.P11356321833423614581
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027964.P11356321833423614581

namespace A027964

/-- `∑[∑[∑[A027961(n+1)]]]` -/
def P11356321833423614581.Spec : Prop :=
  ∀ n, P11356321833423614581.a n = A027964 (n + 4)

end A027964

/-! ## A027964.P235414239779642226

`∑[∑[∑[∑[A000032(n+1)]]]]`
-/

namespace A027964.P235414239779642226
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027964.P235414239779642226

namespace A027964

/-- `∑[∑[∑[∑[A000032(n+1)]]]]` -/
def P235414239779642226.Spec : Prop :=
  ∀ n, P235414239779642226.a n = A027964 (n + 4)

end A027964

/-! ## A027964.P16601359331828973212

`A053809(n)+A014166(n)`
-/

namespace A027964.P16601359331828973212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053809 n + A014166 n

end

end A027964.P16601359331828973212

namespace A027964

/-- `A053809(n)+A014166(n)` -/
def P16601359331828973212.Spec : Prop :=
  ∀ n, P16601359331828973212.a n = A027964 (n + 4)

end A027964

/-! ## A027964.P7125558897398724594

`A014166(n+1)+2*A014166(n)`
-/

namespace A027964.P7125558897398724594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014166 (n + 1) + 2 * A014166 n

end

end A027964.P7125558897398724594

namespace A027964

/-- `A014166(n+1)+2*A014166(n)` -/
def P7125558897398724594.Spec : Prop :=
  ∀ n, P7125558897398724594.a n = A027964 (n + 4)

end A027964

/-! ## A027964.P17959864899404495985

`(A213570(n+1)+A053808(n))/2`
-/

namespace A027964.P17959864899404495985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213570 (n + 1) + A053808 n : ℚ) / 2

end

end A027964.P17959864899404495985

namespace A027964

/-- `(A213570(n+1)+A053808(n))/2` -/
def P17959864899404495985.Spec : Prop :=
  ∀ n, P17959864899404495985.a n = (A027964 (n + 4) : ℚ)

end A027964

/-! ## A027964.P14521599992895255196

`∪[A027017(n+1), A027001(n+2)]`
-/

namespace A027964.P14521599992895255196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027017 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027001 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A027964.P14521599992895255196

namespace A027964

/-- `∪[A027017(n+1), A027001(n+2)]` -/
def P14521599992895255196.Spec : Prop :=
  ∀ n, (P14521599992895255196.a n : ℤ) = A027964 (n + 4)

end A027964

/-! ## A027964.P5611089989788869123

`A053298(n+1)-(A053298(n)+A027963(n+4))`
-/

namespace A027964.P5611089989788869123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053298 (n + 1) - (A053298 n + A027963 (n + 4))

end

end A027964.P5611089989788869123

namespace A027964

/-- `A053298(n+1)-(A053298(n)+A027963(n+4))` -/
def P5611089989788869123.Spec : Prop :=
  ∀ n, P5611089989788869123.a n = A027964 (n + 4)

end A027964

/-! ## A027964.P5755092538436488844

`∑[∑[record[A104793(n+1)]]]`
-/

namespace A027964.P5755092538436488844
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027964.P5755092538436488844

namespace A027964

/-- `∑[∑[record[A104793(n+1)]]]` -/
def P5755092538436488844.Spec : Prop :=
  ∀ n, P5755092538436488844.a n = A027964 (n + 4)

end A027964

/-! ## A027964.P2834939705490157846

`∑[∑[A104793(A000124(n))]]`
-/

namespace A027964.P2834939705490157846
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104793 (A000124 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027964.P2834939705490157846

namespace A027964

/-- `∑[∑[A104793(A000124(n))]]` -/
def P2834939705490157846.Spec : Prop :=
  ∀ n, P2834939705490157846.a n = A027964 (n + 4)

end A027964

/-!
# A027965: T(n, 2*n-3), T given by A027960.

The programs for A027965, the canonical program `A027965.P18296804649105090244` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027965 has offset 2).

The definition of A027965 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027965.P6353717517513187934

`ogf((3-5x+5x^2-2x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A027965.P6353717517513187934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -5, 5, -2] [1, -4, 6, -4, 1] n

end

end A027965.P6353717517513187934

namespace A027965

/-- `ogf((3-5x+5x^2-2x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P6353717517513187934.Spec : Prop :=
  ∀ n, P6353717517513187934.a n = A027965 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6353717517513187934.correct : P6353717517513187934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027965] [A027965.P6353717517513187934.a, A027965.P18296804649105090244.a] [A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a]

end A027965

/-! ## A027965.P8344392198782464039

`(18-10*(n+2)+3*(n+2)²+(n+2)^3)/6`
-/

namespace A027965.P8344392198782464039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (18 - (10 * (n + 2) : ℤ) + (3 * (n + 2) ^ 2 : ℤ) + ((n + 2) ^ 3 : ℤ) : ℚ) / 6

end

end A027965.P8344392198782464039

namespace A027965

/-- `(18-10*(n+2)+3*(n+2)²+(n+2)^3)/6` -/
def P8344392198782464039.Spec : Prop :=
  ∀ n, P8344392198782464039.a n = (A027965 (n + 2) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8344392198782464039.correct : P8344392198782464039.Spec := by
  intro n
  simp only [A027965, Nat.add_sub_cancel, A027965.P8344392198782464039.a, A027965.P18296804649105090244.a, A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027965

/-! ## A027965.P8864870197020047859

`A074742(n+1)`
-/

namespace A027965.P8864870197020047859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074742 (n + 1)

end

end A027965.P8864870197020047859

namespace A027965

/-- `A074742(n+1)` -/
def P8864870197020047859.Spec : Prop :=
  ∀ n, P8864870197020047859.a n = A027965 (n + 2)

end A027965

/-! ## A027965.P18296804649105090244

`A008778(n)+2`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A027965

/-- `A008778(n)+2` -/
def P18296804649105090244.Spec : Prop :=
  ∀ n, P18296804649105090244.a n = A027965 (n + 2)

theorem P18296804649105090244.correct : P18296804649105090244.Spec := by
  intro n
  simp only [A027965, Nat.add_sub_cancel]

end A027965

/-! ## A027965.P17034367121621403065

`Δ[C(n+4, 4)-n²]`
-/

namespace A027965.P17034367121621403065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 4) 4 : ℤ) - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027965.P17034367121621403065

namespace A027965

/-- `Δ[C(n+4, 4)-n²]` -/
def P17034367121621403065.Spec : Prop :=
  ∀ n, P17034367121621403065.a n = A027965 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P17034367121621403065.correct : P17034367121621403065.Spec := by
  intro n
  simp only [A027965, Nat.add_sub_cancel, A027965.P17034367121621403065.f1, A027965.P17034367121621403065.a, A027965.P18296804649105090244.a, A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027965

/-! ## A027965.P15344776511268734582

`abs(2*n+1-C(n+4, 3))`
-/

namespace A027965.P15344776511268734582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n + 1 : ℤ) - (Nat.choose (n + 4) 3 : ℤ)|

end

end A027965.P15344776511268734582

namespace A027965

/-- `abs(2*n+1-C(n+4, 3))` -/
def P15344776511268734582.Spec : Prop :=
  ∀ n, P15344776511268734582.a n = A027965 (n + 2)

end A027965

/-! ## A027965.P16626580799131389035

`a(n-2)+n*(n+4)` with `a(0)=3, a(1)=7`
-/

namespace A027965.P16626580799131389035
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 7] fun n a =>
  a (n - 2) + n * (n + 4)

end

end A027965.P16626580799131389035

namespace A027965

/-- `a(n-2)+n*(n+4)` -/
def P16626580799131389035.Spec : Prop :=
  ∀ n, (P16626580799131389035.a n : ℤ) = A027965 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16626580799131389035.correct : P16626580799131389035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027965] [A027965.P16626580799131389035.a, A027965.P18296804649105090244.a] [A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a]

end A027965

/-! ## A027965.P1324085088292162983

`record[C(n+2, 3)-2*n+3]`
-/

namespace A027965.P1324085088292162983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) 3 : ℤ) - (2 * n : ℤ) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027965.P1324085088292162983

namespace A027965

/-- `record[C(n+2, 3)-2*n+3]` -/
def P1324085088292162983.Spec : Prop :=
  ∀ n, P1324085088292162983.a n = A027965 (n + 2)

end A027965

/-! ## A027965.P10487497132879923092

`a(n-1)+C(n+3, 2)-2` with `a(0)=3`
-/

namespace A027965.P10487497132879923092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + (Nat.choose (n + 3) 2 : ℤ) - 2

end

end A027965.P10487497132879923092

namespace A027965

/-- `a(n-1)+C(n+3, 2)-2` -/
def P10487497132879923092.Spec : Prop :=
  ∀ n, P10487497132879923092.a n = A027965 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10487497132879923092.correct : P10487497132879923092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027965] [A027965.P10487497132879923092.a, A027965.P18296804649105090244.a] [A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a]

end A027965

/-! ## A027965.P8439295787920150425

`∑[∑[2*a(n-1)-n]]` with `a(0)=3, a(1)=1, a(2)=4`
-/

namespace A027965.P8439295787920150425
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1, 4] fun n f2 =>
  2 * f2 (n - 1) - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027965.P8439295787920150425

namespace A027965

/-- `∑[∑[2*a(n-1)-n]]` -/
def P8439295787920150425.Spec : Prop :=
  ∀ n, P8439295787920150425.a n = A027965 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8439295787920150425.correct : P8439295787920150425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027965] [A027965.P8439295787920150425.f2, A027965.P8439295787920150425.f1, A027965.P8439295787920150425.a, A027965.P18296804649105090244.a] [A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a]

end A027965

/-! ## A027965.P7644670518582740612

`∑[∑[floor(a(n-1)²/n)]]` with `a(0)=3, a(1)=1, a(2)=4`
-/

namespace A027965.P7644670518582740612
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1, 4] fun n f2 =>
  ⌊(f2 (n - 1) ^ 2 : ℚ) / (n : ℚ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027965.P7644670518582740612

namespace A027965

/-- `∑[∑[floor(a(n-1)²/n)]]` -/
def P7644670518582740612.Spec : Prop :=
  ∀ n, P7644670518582740612.a n = A027965 (n + 2)

end A027965

/-! ## A027965.P11339065400474364577

`∑[∑[a((n+1)%n)+n+1]]` with `a(0)=3, a(1)=1`
-/

namespace A027965.P11339065400474364577
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  f2 ((n + 1) % n) + (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027965.P11339065400474364577

namespace A027965

/-- `∑[∑[a((n+1)%n)+n+1]]` -/
def P11339065400474364577.Spec : Prop :=
  ∀ n, (P11339065400474364577.a n : ℤ) = A027965 (n + 2)

end A027965

/-! ## A027965.P5393628884033585702

`C(n, 3)+4*C(n, 2)+4*n+3`
-/

namespace A027965.P5393628884033585702
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3 + 4 * Nat.choose n 2 + 4 * n + 3

end

end A027965.P5393628884033585702

namespace A027965

/-- `C(n, 3)+4*C(n, 2)+4*n+3` -/
def P5393628884033585702.Spec : Prop :=
  ∀ n, (P5393628884033585702.a n : ℤ) = A027965 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P5393628884033585702.correct : P5393628884033585702.Spec := by
  intro n
  simp only [A027965, Nat.add_sub_cancel, A027965.P5393628884033585702.a, A027965.P18296804649105090244.a, A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027965

/-! ## A027965.P3997623968919932641

`∑[∑[a(n-1)-(n-a(n-1))]]` with `a(0)=3, a(1)=1, a(2)=4`
-/

namespace A027965.P3997623968919932641
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1, 4] fun n f2 =>
  f2 (n - 1) - ((n : ℤ) - f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027965.P3997623968919932641

namespace A027965

/-- `∑[∑[a(n-1)-(n-a(n-1))]]` -/
def P3997623968919932641.Spec : Prop :=
  ∀ n, P3997623968919932641.a n = A027965 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3997623968919932641.correct : P3997623968919932641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027965] [A027965.P3997623968919932641.f2, A027965.P3997623968919932641.f1, A027965.P3997623968919932641.a, A027965.P18296804649105090244.a] [A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a]

end A027965

/-! ## A027965.P10737532324207585900

`A027378(n)+2+n`
-/

namespace A027965.P10737532324207585900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027378 n + 2 + (n : ℤ)

end

end A027965.P10737532324207585900

namespace A027965

/-- `A027378(n)+2+n` -/
def P10737532324207585900.Spec : Prop :=
  ∀ n, P10737532324207585900.a n = A027965 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10737532324207585900.correct : P10737532324207585900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027965] [A027965.P10737532324207585900.a, A027965.P18296804649105090244.a] [A008778, A008778.P5727098079324999072.a, A027378, A027378.P7818968417345167528.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a]

end A027965

/-! ## A027965.P14049878718418904557

`A005286(n)+2-n`
-/

namespace A027965.P14049878718418904557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005286 n + (2 - (n : ℤ))

end

end A027965.P14049878718418904557

namespace A027965

/-- `A005286(n)+2-n` -/
def P14049878718418904557.Spec : Prop :=
  ∀ n, P14049878718418904557.a n = A027965 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14049878718418904557.correct : P14049878718418904557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027965] [A027965.P14049878718418904557.a, A027965.P18296804649105090244.a] [A005286, A005286.P17547056377097703813.a, A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a]

end A027965

/-! ## A027965.P1205910293186110458

`A006503(n)+3+n`
-/

namespace A027965.P1205910293186110458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006503 n + 3 + (n : ℤ)

end

end A027965.P1205910293186110458

namespace A027965

/-- `A006503(n)+3+n` -/
def P1205910293186110458.Spec : Prop :=
  ∀ n, P1205910293186110458.a n = A027965 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1205910293186110458.correct : P1205910293186110458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027965] [A027965.P1205910293186110458.a, A027965.P18296804649105090244.a] [A006503, A006503.P12448017910382800998.a, A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a]

end A027965

/-! ## A027965.P4921585008787333525

`A005586(n)+3-n`
-/

namespace A027965.P4921585008787333525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005586 n + (3 - (n : ℤ))

end

end A027965.P4921585008787333525

namespace A027965

/-- `A005586(n)+3-n` -/
def P4921585008787333525.Spec : Prop :=
  ∀ n, P4921585008787333525.a n = A027965 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4921585008787333525.correct : P4921585008787333525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027965] [A027965.P4921585008787333525.a, A027965.P18296804649105090244.a] [A005586, A005586.P9208734561395852364.a, A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a]

end A027965

/-! ## A027965.P10607304610942240651

`A062748(n)-2*n`
-/

namespace A027965.P10607304610942240651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062748 n - (2 * n : ℤ)

end

end A027965.P10607304610942240651

namespace A027965

/-- `A062748(n)-2*n` -/
def P10607304610942240651.Spec : Prop :=
  ∀ n, P10607304610942240651.a n = A027965 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P10607304610942240651.correct : P10607304610942240651.Spec := by
  intro n
  simp only [A027965, Nat.add_sub_cancel, A027965.P10607304610942240651.a, A027965.P18296804649105090244.a, A008778, A008778.P5727098079324999072.a, A062748, A062748.P14956383250975312494.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027965

/-!
# A027966: T(n, 2*n-4), T given by A027960.

The programs for A027966, the canonical program `A027966.P5583253834184854086` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027966 has offset 2).

The definition of A027966 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027966.P5583253834184854086

`ogf((1-x+x^2+x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027966

/-- `ogf((1-x+x^2+x^3-x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P5583253834184854086.Spec : Prop :=
  ∀ n, P5583253834184854086.a n = A027966 (n + 2)

theorem P5583253834184854086.correct : P5583253834184854086.Spec := by
  intro n
  simp only [A027966, Nat.add_sub_cancel]

end A027966

/-! ## A027966.P3081451567528536180

`((n+2)^4+2*(n+2)^3-25*(n+2)²+94*(n+2)-96)/24`
-/

namespace A027966.P3081451567528536180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 4 + 2 * (n + 2) ^ 3 : ℤ) - (25 * (n + 2) ^ 2 : ℤ) + (94 * (n + 2) : ℤ) - 96 : ℚ) / 24

end

end A027966.P3081451567528536180

namespace A027966

/-- `((n+2)^4+2*(n+2)^3-25*(n+2)²+94*(n+2)-96)/24` -/
def P3081451567528536180.Spec : Prop :=
  ∀ n, P3081451567528536180.a n = (A027966 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3081451567528536180.correct : P3081451567528536180.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027966, Nat.add_sub_cancel, A027966.P3081451567528536180.a, A027966.P5583253834184854086.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A027966

/-! ## A027966.P15916014992526173819

`C(4+n, 4)-n²`
-/

namespace A027966.P15916014992526173819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (4 + n) 4 : ℤ) - (n ^ 2 : ℤ)

end

end A027966.P15916014992526173819

namespace A027966

/-- `C(4+n, 4)-n²` -/
def P15916014992526173819.Spec : Prop :=
  ∀ n, P15916014992526173819.a n = A027966 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P15916014992526173819.correct : P15916014992526173819.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027966, Nat.add_sub_cancel, A027966.P15916014992526173819.a, A027966.P5583253834184854086.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A027966

/-! ## A027966.P13667056569354582468

`abs(C(n+4, 4)-n*n)`
-/

namespace A027966.P13667056569354582468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.choose (n + 4) 4 : ℤ) - (n * n : ℤ)|

end

end A027966.P13667056569354582468

namespace A027966

/-- `abs(C(n+4, 4)-n*n)` -/
def P13667056569354582468.Spec : Prop :=
  ∀ n, P13667056569354582468.a n = A027966 (n + 2)

end A027966

/-! ## A027966.P5528393867730050663

`∑[C(n+3, 3)]-n*n`
-/

namespace A027966.P5528393867730050663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n * n : ℤ)

end

end A027966.P5528393867730050663

namespace A027966

/-- `∑[C(n+3, 3)]-n*n` -/
def P5528393867730050663.Spec : Prop :=
  ∀ n, P5528393867730050663.a n = A027966 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P5528393867730050663.correct : P5528393867730050663.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027966, Nat.add_sub_cancel, A027966.P5528393867730050663.f1, A027966.P5528393867730050663.a, A027966.P5583253834184854086.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A027966

/-! ## A027966.P968306053425500694

`∑[∑[floor(∑[n+1]-atan(n))]]`
-/

namespace A027966.P968306053425500694
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℝ) - Real.arctan (n : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027966.P968306053425500694

namespace A027966

/-- `∑[∑[floor(∑[n+1]-atan(n))]]` -/
def P968306053425500694.Spec : Prop :=
  ∀ n, P968306053425500694.a n = A027966 (n + 2)

end A027966

/-! ## A027966.P13524589863243565888

`∑[∑[∑[n+1]-ceil(atan(n))]]`
-/

namespace A027966.P13524589863243565888
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) - ⌈Real.arctan (n : ℝ)⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027966.P13524589863243565888

namespace A027966

/-- `∑[∑[∑[n+1]-ceil(atan(n))]]` -/
def P13524589863243565888.Spec : Prop :=
  ∀ n, P13524589863243565888.a n = A027966 (n + 2)

end A027966

/-! ## A027966.P5698899778900566306

`∑[∑[∑[a(n-1)+1]]]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4`
-/

namespace A027966.P5698899778900566306
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 4] fun n f3 =>
  f3 (n - 1) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027966.P5698899778900566306

namespace A027966

/-- `∑[∑[∑[a(n-1)+1]]]` -/
def P5698899778900566306.Spec : Prop :=
  ∀ n, (P5698899778900566306.a n : ℤ) = A027966 (n + 2)

end A027966

/-! ## A027966.P7208762581114963407

`∑[A074742(n)]-1`
-/

namespace A027966.P7208762581114963407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074742 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A027966.P7208762581114963407

namespace A027966

/-- `∑[A074742(n)]-1` -/
def P7208762581114963407.Spec : Prop :=
  ∀ n, P7208762581114963407.a n = A027966 (n + 2)

end A027966

/-! ## A027966.P16916983792909635231

`A368881(n)+2*n`
-/

namespace A027966.P16916983792909635231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368881 n + (2 * n : ℤ)

end

end A027966.P16916983792909635231

namespace A027966

/-- `A368881(n)+2*n` -/
def P16916983792909635231.Spec : Prop :=
  ∀ n, P16916983792909635231.a n = A027966 (n + 2)

end A027966

/-! ## A027966.P3481575453624196191

`∑[A116721(n+1)+n]`
-/

namespace A027966.P3481575453624196191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116721 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027966.P3481575453624196191

namespace A027966

/-- `∑[A116721(n+1)+n]` -/
def P3481575453624196191.Spec : Prop :=
  ∀ n, P3481575453624196191.a n = A027966 (n + 2)

/-- Found by the tactic `common_recurrence`. -/
theorem P3481575453624196191.correct : P3481575453624196191.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027966, Nat.add_sub_cancel, A027966.P3481575453624196191.f1, A027966.P3481575453624196191.a, A027966.P5583253834184854086.a, A116721, A116721.P7080034720775740217.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 1, 1, -1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A027966

/-! ## A027966.P15638502777403075796

`∑[A121968(n+1)]+n`
-/

namespace A027966.P15638502777403075796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121968 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A027966.P15638502777403075796

namespace A027966

/-- `∑[A121968(n+1)]+n` -/
def P15638502777403075796.Spec : Prop :=
  ∀ n, P15638502777403075796.a n = A027966 (n + 2)

end A027966

/-! ## A027966.P642535170284393485

`∑[A000292(n+1)]-n²`
-/

namespace A027966.P642535170284393485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n ^ 2 : ℤ)

end

end A027966.P642535170284393485

namespace A027966

/-- `∑[A000292(n+1)]-n²` -/
def P642535170284393485.Spec : Prop :=
  ∀ n, P642535170284393485.a n = A027966 (n + 2)

end A027966

/-! ## A027966.P12011868699772114784

`∑[A089071(n+1)+∑[∑[n]]]`
-/

namespace A027966.P12011868699772114784
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089071 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027966.P12011868699772114784

namespace A027966

/-- `∑[A089071(n+1)+∑[∑[n]]]` -/
def P12011868699772114784.Spec : Prop :=
  ∀ n, P12011868699772114784.a n = A027966 (n + 2)

end A027966

/-! ## A027966.P14578879639645914851

`A027965(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A027966.P14578879639645914851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A027965 (n + 1) + a (n - 1)

end

end A027966.P14578879639645914851

namespace A027966

/-- `A027965(n+1)+a(n-1)` -/
def P14578879639645914851.Spec : Prop :=
  ∀ n, P14578879639645914851.a n = A027966 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14578879639645914851.correct : P14578879639645914851.Spec := by
  sequence_tactic Tactics.window7_closers_references [A027966] [A027966.P14578879639645914851.a, A027966.P5583253834184854086.a] [A027965, A027965.P18296804649105090244.a, A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a]

end A027966

/-! ## A027966.P9663526603450248387

`∑[∑[∑[n+1]]-A004277(n)+1]`
-/

namespace A027966.P9663526603450248387
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A004277 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027966.P9663526603450248387

namespace A027966

/-- `∑[∑[∑[n+1]]-A004277(n)+1]` -/
def P9663526603450248387.Spec : Prop :=
  ∀ n, P9663526603450248387.a n = A027966 (n + 2)

end A027966

/-! ## A027966.P9217950953593666426

`A055417(n)+A006003(n)`
-/

namespace A027966.P9217950953593666426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055417 n + A006003 n

end

end A027966.P9217950953593666426

namespace A027966

/-- `A055417(n)+A006003(n)` -/
def P9217950953593666426.Spec : Prop :=
  ∀ n, P9217950953593666426.a n = A027966 (n + 2)

end A027966

/-! ## A027966.P11206349002879628634

`A229183(n)+A000127(n+1)`
-/

namespace A027966.P11206349002879628634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229183 n + A000127 (n + 1)

end

end A027966.P11206349002879628634

namespace A027966

/-- `A229183(n)+A000127(n+1)` -/
def P11206349002879628634.Spec : Prop :=
  ∀ n, P11206349002879628634.a n = A027966 (n + 2)

end A027966

/-! ## A027966.P6901920102143293272

`A318054(n)+A081490(n+1)`
-/

namespace A027966.P6901920102143293272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318054 n + A081490 (n + 1)

end

end A027966.P6901920102143293272

namespace A027966

/-- `A318054(n)+A081490(n+1)` -/
def P6901920102143293272.Spec : Prop :=
  ∀ n, P6901920102143293272.a n = A027966 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6901920102143293272.correct : P6901920102143293272.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027966] [A027966.P6901920102143293272.a, A027966.P5583253834184854086.a] [A081490, A081490.P11668450467010834476.a, A318054, A318054.P2618741877506832120.a]

end A027966

/-! ## A027966.P1469767070108928509

`A033547(n)+A027927(n+2)`
-/

namespace A027966.P1469767070108928509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033547 n + A027927 (n + 2)

end

end A027966.P1469767070108928509

namespace A027966

/-- `A033547(n)+A027927(n+2)` -/
def P1469767070108928509.Spec : Prop :=
  ∀ n, P1469767070108928509.a n = A027966 (n + 2)

end A027966

/-!
# A027967: T(n, 2*n-5), T given by A027960.

The programs for A027967, the canonical program `A027967.P15852356503345677630` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027967 has offset 3).

The definition of A027967 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027967.P15852356503345677630

`ogf((3-11x+21x^2-19x^3+9x^4-2x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027967

/-- `ogf((3-11x+21x^2-19x^3+9x^4-2x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P15852356503345677630.Spec : Prop :=
  ∀ n, P15852356503345677630.a n = A027967 (n + 3)

theorem P15852356503345677630.correct : P15852356503345677630.Spec := by
  intro n
  simp only [A027967, Nat.add_sub_cancel]

end A027967

/-! ## A027967.P7774733045436123357

`(840-736*(n+3)+300*(n+3)²-45*(n+3)^3+(n+3)^5)/120`
-/

namespace A027967.P7774733045436123357
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (840 - (736 * (n + 3) : ℤ) + (300 * (n + 3) ^ 2 : ℤ) - (45 * (n + 3) ^ 3 : ℤ) + ((n + 3) ^ 5 : ℤ) : ℚ) / 120

end

end A027967.P7774733045436123357

namespace A027967

/-- `(840-736*(n+3)+300*(n+3)²-45*(n+3)^3+(n+3)^5)/120` -/
def P7774733045436123357.Spec : Prop :=
  ∀ n, P7774733045436123357.a n = (A027967 (n + 3) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7774733045436123357.correct : P7774733045436123357.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027967, Nat.add_sub_cancel, A027967.P7774733045436123357.a, A027967.P15852356503345677630.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A027967

/-! ## A027967.P104101127440164331

`∑[C(n+4, 4)-n²]+2`
-/

namespace A027967.P104101127440164331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 4) 4 : ℤ) - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A027967.P104101127440164331

namespace A027967

/-- `∑[C(n+4, 4)-n²]+2` -/
def P104101127440164331.Spec : Prop :=
  ∀ n, P104101127440164331.a n = A027967 (n + 3)

end A027967

/-! ## A027967.P15555356250194490236

`∑[A027966(n+2)]+2`
-/

namespace A027967.P15555356250194490236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027966 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A027967.P15555356250194490236

namespace A027967

/-- `∑[A027966(n+2)]+2` -/
def P15555356250194490236.Spec : Prop :=
  ∀ n, P15555356250194490236.a n = A027967 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15555356250194490236.correct : P15555356250194490236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027967] [A027967.P15555356250194490236.f1, A027967.P15555356250194490236.a, A027967.P15852356503345677630.a] [A027966, A027966.P5583253834184854086.a]

end A027967

/-! ## A027967.P8400262790613406398

`∑[∑[A116721(n+1)+n]+1]+1-n`
-/

namespace A027967.P8400262790613406398
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116721 (n + 1) + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1 - (n : ℤ)

end

end A027967.P8400262790613406398

namespace A027967

/-- `∑[∑[A116721(n+1)+n]+1]+1-n` -/
def P8400262790613406398.Spec : Prop :=
  ∀ n, P8400262790613406398.a n = A027967 (n + 3)

end A027967

/-! ## A027967.P17092383217195753480

`A051745(n+1)-A000330(n)-(n-1)`
-/

namespace A027967.P17092383217195753480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051745 (n + 1) - A000330 n - ((n : ℤ) - 1)

end

end A027967.P17092383217195753480

namespace A027967

/-- `A051745(n+1)-A000330(n)-(n-1)` -/
def P17092383217195753480.Spec : Prop :=
  ∀ n, P17092383217195753480.a n = A027967 (n + 3)

end A027967

/-! ## A027967.P16704901622083204958

`Δ[A027968(n+3)]`
-/

namespace A027967.P16704901622083204958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027968 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027967.P16704901622083204958

namespace A027967

/-- `Δ[A027968(n+3)]` -/
def P16704901622083204958.Spec : Prop :=
  ∀ n, P16704901622083204958.a n = A027967 (n + 3)

/-- Found by the tactic `common_recurrence`. -/
theorem P16704901622083204958.correct : P16704901622083204958.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027967, Nat.add_sub_cancel, A027967.P16704901622083204958.f1, A027967.P16704901622083204958.a, A027967.P15852356503345677630.a, A027968, A027968.P11723151736348106558.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [3, -11, 21, -19, 9, -2] [1, -6, 15, -20, 15, -6, 1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 3 = m by omega, show m + 4 - 3 = m + 1 by omega, show m + 5 - 3 = m + 2 by omega, show m + 6 - 3 = m + 3 by omega, show m + 7 - 3 = m + 4 by omega, show m + 8 - 3 = m + 5 by omega, show m + 9 - 3 = m + 6 by omega, show m + 10 - 3 = m + 7 by omega, show m + 11 - 3 = m + 8 by omega, show m + 12 - 3 = m + 9 by omega, show m + 13 - 3 = m + 10 by omega, show m + 14 - 3 = m + 11 by omega, show m + 15 - 3 = m + 12 by omega, show m + 16 - 3 = m + 13 by omega, show m + 17 - 3 = m + 14 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [1, -3, 4, 1, -4, 3, -1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -6, 15, -20, 15, -6, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, -3, 4, 1, -4, 3, -1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -6, 15, -20, 15, -6, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A027967

/-! ## A027967.P12809026005690978116

`A027968(n+4)-A027968(n+3)`
-/

namespace A027967.P12809026005690978116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027968 (n + 4) - A027968 (n + 3)

end

end A027967.P12809026005690978116

namespace A027967

/-- `A027968(n+4)-A027968(n+3)` -/
def P12809026005690978116.Spec : Prop :=
  ∀ n, P12809026005690978116.a n = A027967 (n + 3)

/-- Found by the tactic `common_recurrence`. -/
theorem P12809026005690978116.correct : P12809026005690978116.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027967, Nat.add_sub_cancel, A027967.P12809026005690978116.a, A027967.P15852356503345677630.a, A027968, A027968.P11723151736348106558.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [3, -11, 21, -19, 9, -2] [1, -6, 15, -20, 15, -6, 1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 3 = m by omega, show m + 4 - 3 = m + 1 by omega, show m + 5 - 3 = m + 2 by omega, show m + 6 - 3 = m + 3 by omega, show m + 7 - 3 = m + 4 by omega, show m + 8 - 3 = m + 5 by omega, show m + 9 - 3 = m + 6 by omega, show m + 10 - 3 = m + 7 by omega, show m + 11 - 3 = m + 8 by omega, show m + 12 - 3 = m + 9 by omega, show m + 13 - 3 = m + 10 by omega, show m + 14 - 3 = m + 11 by omega, show m + 15 - 3 = m + 12 by omega, show m + 16 - 3 = m + 13 by omega, show m + 17 - 3 = m + 14 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [1, -3, 4, 1, -4, 3, -1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -6, 15, -20, 15, -6, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, -3, 4, 1, -4, 3, -1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -6, 15, -20, 15, -6, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A027967

/-! ## A027967.P8653506473288238906

`A000127(n+1)+A154322(n+1)+A000292(n)`
-/

namespace A027967.P8653506473288238906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000127 (n + 1) + (A154322 (n + 1) + A000292 n)

end

end A027967.P8653506473288238906

namespace A027967

/-- `A000127(n+1)+A154322(n+1)+A000292(n)` -/
def P8653506473288238906.Spec : Prop :=
  ∀ n, P8653506473288238906.a n = A027967 (n + 3)

end A027967

/-! ## A027967.P2246333685352075933

`A179257(n+1)+A116701(n+2)`
-/

namespace A027967.P2246333685352075933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179257 (n + 1) + A116701 (n + 2)

end

end A027967.P2246333685352075933

namespace A027967

/-- `A179257(n+1)+A116701(n+2)` -/
def P2246333685352075933.Spec : Prop :=
  ∀ n, P2246333685352075933.a n = A027967 (n + 3)

end A027967

/-! ## A027967.P10020541151545170434

`∑[A227259(A065033(2*n))+n]`
-/

namespace A027967.P10020541151545170434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227259 (A065033 (2 * n)).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027967.P10020541151545170434

namespace A027967

/-- `∑[A227259(A065033(2*n))+n]` -/
def P10020541151545170434.Spec : Prop :=
  ∀ n, P10020541151545170434.a n = A027967 (n + 3)

end A027967

/-! ## A027967.P15439020346628076888

`A057703(n+1)+A000124(A000124(n))`
-/

namespace A027967.P15439020346628076888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057703 (n + 1) + A000124 (A000124 n).toNat

end

end A027967.P15439020346628076888

namespace A027967

/-- `A057703(n+1)+A000124(A000124(n))` -/
def P15439020346628076888.Spec : Prop :=
  ∀ n, P15439020346628076888.a n = A027967 (n + 3)

end A027967

/-! ## A027967.P4546118235962681718

`A027011(∑[n+3]+1)`
-/

namespace A027967.P4546118235962681718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027011 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A027967.P4546118235962681718

namespace A027967

/-- `A027011(∑[n+3]+1)` -/
def P4546118235962681718.Spec : Prop :=
  ∀ n, P4546118235962681718.a n = A027967 (n + 3)

end A027967

/-!
# A027968: a(n) = T(n, 2*n-6), T given by A027960.

The programs for A027968, the canonical program `A027968.P11723151736348106558` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027968 has offset 3).

The definition of A027968 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027968.P11723151736348106558

`ogf((1-3x+4x^2+x^3-4x^4+3x^5-x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027968

/-- `ogf((1-3x+4x^2+x^3-4x^4+3x^5-x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P11723151736348106558.Spec : Prop :=
  ∀ n, P11723151736348106558.a n = A027968 (n + 3)

theorem P11723151736348106558.correct : P11723151736348106558.Spec := by
  intro n
  simp only [A027968, Nat.add_sub_cancel]

end A027968

/-! ## A027968.P9996318138673400809

`A027967(n+2)+a(n-1)` with `a(0)=1`
-/

namespace A027968.P9996318138673400809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A027967 (n + 2) + a (n - 1)

end

end A027968.P9996318138673400809

namespace A027968

/-- `A027967(n+2)+a(n-1)` -/
def P9996318138673400809.Spec : Prop :=
  ∀ n, P9996318138673400809.a n = A027968 (n + 3)

end A027968

/-! ## A027968.P3766887164482049556

`∑[A027967(n+3)]+1-A027967(n+3)`
-/

namespace A027968.P3766887164482049556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027967 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A027967 (n + 3))

end

end A027968.P3766887164482049556

namespace A027968

/-- `∑[A027967(n+3)]+1-A027967(n+3)` -/
def P3766887164482049556.Spec : Prop :=
  ∀ n, P3766887164482049556.a n = A027968 (n + 3)

end A027968

/-! ## A027968.P10205614397579951564

`Δ[A027969(n+4)]-A027967(n+3)`
-/

namespace A027968.P10205614397579951564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027969 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A027967 (n + 3)

end

end A027968.P10205614397579951564

namespace A027968

/-- `Δ[A027969(n+4)]-A027967(n+3)` -/
def P10205614397579951564.Spec : Prop :=
  ∀ n, P10205614397579951564.a n = A027968 (n + 3)

end A027968

/-! ## A027968.P3176313708293525772

`A027969(n+5)-(A027969(n+4)+A027967(n+3))`
-/

namespace A027968.P3176313708293525772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027969 (n + 5) - (A027969 (n + 4) + A027967 (n + 3))

end

end A027968.P3176313708293525772

namespace A027968

/-- `A027969(n+5)-(A027969(n+4)+A027967(n+3))` -/
def P3176313708293525772.Spec : Prop :=
  ∀ n, P3176313708293525772.a n = A027968 (n + 3)

end A027968

/-! ## A027968.P7908590629652359078

`A057703(n+1)+A004006(n)+A000579(n+4)`
-/

namespace A027968.P7908590629652359078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057703 (n + 1) + (A004006 n + A000579 (n + 4))

end

end A027968.P7908590629652359078

namespace A027968

/-- `A057703(n+1)+A004006(n)+A000579(n+4)` -/
def P7908590629652359078.Spec : Prop :=
  ∀ n, P7908590629652359078.a n = A027968 (n + 3)

end A027968

/-! ## A027968.P3813809535877249149

`2*A055806(2*(n+4))-A055806(2*n+7)`
-/

namespace A027968.P3813809535877249149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055806 (2 * (n + 4)) - A055806 (2 * n + 7)

end

end A027968.P3813809535877249149

namespace A027968

/-- `2*A055806(2*(n+4))-A055806(2*n+7)` -/
def P3813809535877249149.Spec : Prop :=
  ∀ n, P3813809535877249149.a n = A027968 (n + 3)

end A027968

/-! ## A027968.P7889896392718072568

`∑[A027011(A034856(n+1))]-2`
-/

namespace A027968.P7889896392718072568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027011 (A034856 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A027968.P7889896392718072568

namespace A027968

/-- `∑[A027011(A034856(n+1))]-2` -/
def P7889896392718072568.Spec : Prop :=
  ∀ n, P7889896392718072568.a n = A027968 (n + 3)

end A027968

/-! ## A027968.P17211732017851156742

`∑[A027011(A055998(n)+1)]-2`
-/

namespace A027968.P17211732017851156742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027011 (A055998 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A027968.P17211732017851156742

namespace A027968

/-- `∑[A027011(A055998(n)+1)]-2` -/
def P17211732017851156742.Spec : Prop :=
  ∀ n, P17211732017851156742.a n = A027968 (n + 3)

end A027968

/-! ## A027968.P10080404958168257054

`A026998(∑[n+3]+n+3)`
-/

namespace A027968.P10080404958168257054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026998 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A027968.P10080404958168257054

namespace A027968

/-- `A026998(∑[n+3]+n+3)` -/
def P10080404958168257054.Spec : Prop :=
  ∀ n, P10080404958168257054.a n = A027968 (n + 3)

end A027968

/-!
# A027969: a(n) = T(n, 2*n-7), T given by A027960.

The programs for A027969, the canonical program `A027969.P12403276729934962692` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027969 has offset 4).

The definition of A027969 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027969.P12403276729934962692

`ogf((3-17x+46x^2-69x^3+66x^4-39x^5+13x^6-2x^7)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027969

/-- `ogf((3-17x+46x^2-69x^3+66x^4-39x^5+13x^6-2x^7)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P12403276729934962692.Spec : Prop :=
  ∀ n, P12403276729934962692.a n = A027969 (n + 4)

theorem P12403276729934962692.correct : P12403276729934962692.Spec := by
  intro n
  simp only [A027969, Nat.add_sub_cancel]

end A027969

/-! ## A027969.P4311928240023189760

`∑[A027968(n+3)]+2`
-/

namespace A027969.P4311928240023189760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027968 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A027969.P4311928240023189760

namespace A027969

/-- `∑[A027968(n+3)]+2` -/
def P4311928240023189760.Spec : Prop :=
  ∀ n, P4311928240023189760.a n = A027969 (n + 4)

end A027969

/-! ## A027969.P9851362640931532689

`A027930(n+4)+2*A027929(n+3)`
-/

namespace A027969.P9851362640931532689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027930 (n + 4) + 2 * A027929 (n + 3)

end

end A027969.P9851362640931532689

namespace A027969

/-- `A027930(n+4)+2*A027929(n+3)` -/
def P9851362640931532689.Spec : Prop :=
  ∀ n, P9851362640931532689.a n = A027969 (n + 4)

end A027969

/-! ## A027969.P14987294621923673163

`∑[∑[A027967(n+3)]+1-A027967(n+3)]+2`
-/

namespace A027969.P14987294621923673163
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027967 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (1 - A027967 (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A027969.P14987294621923673163

namespace A027969

/-- `∑[∑[A027967(n+3)]+1-A027967(n+3)]+2` -/
def P14987294621923673163.Spec : Prop :=
  ∀ n, P14987294621923673163.a n = A027969 (n + 4)

end A027969

/-! ## A027969.P17621722231176634843

`Δ[A027970(n+4)]`
-/

namespace A027969.P17621722231176634843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027970 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027969.P17621722231176634843

namespace A027969

/-- `Δ[A027970(n+4)]` -/
def P17621722231176634843.Spec : Prop :=
  ∀ n, P17621722231176634843.a n = A027969 (n + 4)

end A027969

/-! ## A027969.P7021257275223614102

`A027970(n+5)-A027970(n+4)`
-/

namespace A027969.P7021257275223614102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027970 (n + 5) - A027970 (n + 4)

end

end A027969.P7021257275223614102

namespace A027969

/-- `A027970(n+5)-A027970(n+4)` -/
def P7021257275223614102.Spec : Prop :=
  ∀ n, P7021257275223614102.a n = A027969 (n + 4)

end A027969

/-! ## A027969.P225038764082930462

`A027011(A055998(n+2))`
-/

namespace A027969.P225038764082930462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027011 (A055998 (n + 2)).toNat

end

end A027969.P225038764082930462

namespace A027969

/-- `A027011(A055998(n+2))` -/
def P225038764082930462.Spec : Prop :=
  ∀ n, P225038764082930462.a n = A027969 (n + 4)

end A027969

/-!
# A027970: a(n) = T(n, 2*n-8), T given by A027960.

The programs for A027970, the canonical program `A027970.P12496253697234682399` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027970 has offset 4).

The definition of A027970 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027970.P12496253697234682399

`ogf((1-5x+11x^2-10x^3+x^4+10x^5-11x^6+5x^7-x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027970

/-- `ogf((1-5x+11x^2-10x^3+x^4+10x^5-11x^6+5x^7-x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P12496253697234682399.Spec : Prop :=
  ∀ n, P12496253697234682399.a n = A027970 (n + 4)

theorem P12496253697234682399.correct : P12496253697234682399.Spec := by
  intro n
  simp only [A027970, Nat.add_sub_cancel]

end A027970

/-! ## A027970.P1629718102284868813

`A027969(n+3)+a(n-1)` with `a(0)=1`
-/

namespace A027970.P1629718102284868813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A027969 (n + 3) + a (n - 1)

end

end A027970.P1629718102284868813

namespace A027970

/-- `A027969(n+3)+a(n-1)` -/
def P1629718102284868813.Spec : Prop :=
  ∀ n, P1629718102284868813.a n = A027970 (n + 4)

end A027970

/-! ## A027970.P515294769672135727

`∑[A027969(n+4)]+1-A027969(n+4)`
-/

namespace A027970.P515294769672135727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027969 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A027969 (n + 4))

end

end A027970.P515294769672135727

namespace A027970

/-- `∑[A027969(n+4)]+1-A027969(n+4)` -/
def P515294769672135727.Spec : Prop :=
  ∀ n, P515294769672135727.a n = A027970 (n + 4)

end A027970

/-! ## A027970.P4351883500794747570

`Δ[A027971(n+5)]-A027969(n+4)`
-/

namespace A027970.P4351883500794747570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027971 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A027969 (n + 4)

end

end A027970.P4351883500794747570

namespace A027970

/-- `Δ[A027971(n+5)]-A027969(n+4)` -/
def P4351883500794747570.Spec : Prop :=
  ∀ n, P4351883500794747570.a n = A027970 (n + 4)

end A027970

/-! ## A027970.P9004180866760786456

`A027971(n+6)-(A027971(n+5)+A027969(n+4))`
-/

namespace A027970.P9004180866760786456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027971 (n + 6) - (A027971 (n + 5) + A027969 (n + 4))

end

end A027970.P9004180866760786456

namespace A027970

/-- `A027971(n+6)-(A027971(n+5)+A027969(n+4))` -/
def P9004180866760786456.Spec : Prop :=
  ∀ n, P9004180866760786456.a n = A027970 (n + 4)

end A027970

/-! ## A027970.P11580102249493363025

`Δ[A027971(n+5)]-(A027930(n+4)+2*A027929(n+3))`
-/

namespace A027970.P11580102249493363025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027971 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A027930 (n + 4) + 2 * A027929 (n + 3))

end

end A027970.P11580102249493363025

namespace A027970

/-- `Δ[A027971(n+5)]-(A027930(n+4)+2*A027929(n+3))` -/
def P11580102249493363025.Spec : Prop :=
  ∀ n, P11580102249493363025.a n = A027970 (n + 4)

end A027970

/-! ## A027970.P6251929468978027306

`A026998(A034856(n+3)+n+2)`
-/

namespace A027970.P6251929468978027306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026998 (A034856 (n + 3) + (n + 2 : ℤ)).toNat

end

end A027970.P6251929468978027306

namespace A027970

/-- `A026998(A034856(n+3)+n+2)` -/
def P6251929468978027306.Spec : Prop :=
  ∀ n, P6251929468978027306.a n = A027970 (n + 4)

end A027970

/-! ## A027970.P14172001815797895065

`∑[A027960((n+4)²-8)]`
-/

namespace A027970.P14172001815797895065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027960 ((n + 4) ^ 2 - 8)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027970.P14172001815797895065

namespace A027970

/-- `∑[A027960((n+4)²-8)]` -/
def P14172001815797895065.Spec : Prop :=
  ∀ n, P14172001815797895065.a n = A027970 (n + 4)

end A027970

/-! ## A027970.P1167439788275079464

`A027960((n+5)²-9)`
-/

namespace A027970.P1167439788275079464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027960 ((n + 5) ^ 2 - 9)

end

end A027970.P1167439788275079464

namespace A027970

/-- `A027960((n+5)²-9)` -/
def P1167439788275079464.Spec : Prop :=
  ∀ n, P1167439788275079464.a n = A027970 (n + 4)

end A027970

/-!
# A027971: T(n, 2n-9), T given by A027960.

The programs for A027971, the canonical program `A027971.P4774960834441128108` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027971 has offset 5).

The definition of A027971 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027971.P4774960834441128108

`ogf((3-23x+83x^2-178x^3+253x^4-242x^5+157x^6-67x^7+17x^8-2x^9)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027971

/-- `ogf((3-23x+83x^2-178x^3+253x^4-242x^5+157x^6-67x^7+17x^8-2x^9)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P4774960834441128108.Spec : Prop :=
  ∀ n, P4774960834441128108.a n = A027971 (n + 5)

theorem P4774960834441128108.correct : P4774960834441128108.Spec := by
  intro n
  simp only [A027971, Nat.add_sub_cancel]

end A027971

/-! ## A027971.P8211496866207368338

`∑[A027970(4+n)]+2`
-/

namespace A027971.P8211496866207368338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027970 (4 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A027971.P8211496866207368338

namespace A027971

/-- `∑[A027970(4+n)]+2` -/
def P8211496866207368338.Spec : Prop :=
  ∀ n, P8211496866207368338.a n = A027971 (n + 5)

end A027971

/-! ## A027971.P8996436636795335704

`∑[A027969(n+3)+a(n-1)]` with `a(0)=3, a(1)=4`
-/

namespace A027971.P8996436636795335704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 4] fun n f1 =>
  A027969 (n + 3) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027971.P8996436636795335704

namespace A027971

/-- `∑[A027969(n+3)+a(n-1)]` -/
def P8996436636795335704.Spec : Prop :=
  ∀ n, P8996436636795335704.a n = A027971 (n + 5)

end A027971

/-! ## A027971.P493147081326579398

`A027932(n+5)+2*A027931(n+4)`
-/

namespace A027971.P493147081326579398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027932 (n + 5) + 2 * A027931 (n + 4)

end

end A027971.P493147081326579398

namespace A027971

/-- `A027932(n+5)+2*A027931(n+4)` -/
def P493147081326579398.Spec : Prop :=
  ∀ n, P493147081326579398.a n = A027971 (n + 5)

end A027971

/-! ## A027971.P9212024626681985208

`Δ[A027972(n+5)]`
-/

namespace A027971.P9212024626681985208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027972 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027971.P9212024626681985208

namespace A027971

/-- `Δ[A027972(n+5)]` -/
def P9212024626681985208.Spec : Prop :=
  ∀ n, P9212024626681985208.a n = A027971 (n + 5)

end A027971

/-! ## A027971.P9809061909666330266

`A027972(n+6)-A027972(n+5)`
-/

namespace A027971.P9809061909666330266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027972 (n + 6) - A027972 (n + 5)

end

end A027971.P9809061909666330266

namespace A027971

/-- `A027972(n+6)-A027972(n+5)` -/
def P9809061909666330266.Spec : Prop :=
  ∀ n, P9809061909666330266.a n = A027971 (n + 5)

end A027971

/-! ## A027971.P15710769776955428751

`A027011(A046691(n+3))`
-/

namespace A027971.P15710769776955428751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027011 (A046691 (n + 3)).toNat

end

end A027971.P15710769776955428751

namespace A027971

/-- `A027011(A046691(n+3))` -/
def P15710769776955428751.Spec : Prop :=
  ∀ n, P15710769776955428751.a n = A027971 (n + 5)

end A027971

/-!
# A027972: T(n, 2n-10), T given by A027960.

The programs for A027972, the canonical program `A027972.P12263907447212978662` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027972 has offset 5).

The definition of A027972 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027972.P12263907447212978662

`ogf((1-7x+22x^2-37x^3+32x^4+x^5-32x^6+37x^7-22x^8+7x^9-x^10)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027972

/-- `ogf((1-7x+22x^2-37x^3+32x^4+x^5-32x^6+37x^7-22x^8+7x^9-x^10)/(1-11x+55x^2-165x^3+330x^4-462x^5+462x^6-330x^7+165x^8-55x^9+11x^10-x^11))` -/
def P12263907447212978662.Spec : Prop :=
  ∀ n, P12263907447212978662.a n = A027972 (n + 5)

theorem P12263907447212978662.correct : P12263907447212978662.Spec := by
  intro n
  simp only [A027972, Nat.add_sub_cancel]

end A027972

/-! ## A027972.P3797829496454005148

`A027971(n+4)+a(n-1)` with `a(0)=1`
-/

namespace A027972.P3797829496454005148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A027971 (n + 4) + a (n - 1)

end

end A027972.P3797829496454005148

namespace A027972

/-- `A027971(n+4)+a(n-1)` -/
def P3797829496454005148.Spec : Prop :=
  ∀ n, P3797829496454005148.a n = A027972 (n + 5)

end A027972

/-! ## A027972.P12576658988907518100

`∑[A027971(n^floor(atan(n))+4)]-2`
-/

namespace A027972.P12576658988907518100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027971 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ) + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A027972.P12576658988907518100

namespace A027972

/-- `∑[A027971(n^floor(atan(n))+4)]-2` -/
def P12576658988907518100.Spec : Prop :=
  ∀ n, P12576658988907518100.a n = A027972 (n + 5)

end A027972

/-! ## A027972.P4096219829336082551

`∑[A027971(round(sqrt(n²+1))+4)]-2`
-/

namespace A027972.P4096219829336082551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027971 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ)) + 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A027972.P4096219829336082551

namespace A027972

/-- `∑[A027971(round(sqrt(n²+1))+4)]-2` -/
def P4096219829336082551.Spec : Prop :=
  ∀ n, P4096219829336082551.a n = A027972 (n + 5)

end A027972

/-! ## A027972.P448454359745534088

`∑[A027971(n+5)-A027970(n+4)]-1`
-/

namespace A027972.P448454359745534088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027971 (n + 5) - A027970 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A027972.P448454359745534088

namespace A027972

/-- `∑[A027971(n+5)-A027970(n+4)]-1` -/
def P448454359745534088.Spec : Prop :=
  ∀ n, P448454359745534088.a n = A027972 (n + 5)

end A027972

/-! ## A027972.P18337708741522043110

`A026998(A161680(n+7)-6)`
-/

namespace A027972.P18337708741522043110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026998 (A161680 (n + 7) - 6).toNat

end

end A027972.P18337708741522043110

namespace A027972

/-- `A026998(A161680(n+7)-6)` -/
def P18337708741522043110.Spec : Prop :=
  ∀ n, P18337708741522043110.a n = A027972 (n + 5)

end A027972

/-! ## A027972.P2846441963871982407

`A027960(A104675(n+2)+n+1)`
-/

namespace A027972.P2846441963871982407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027960 (A104675 (n + 2) + (n + 1 : ℤ)).toNat

end

end A027972.P2846441963871982407

namespace A027972

/-- `A027960(A104675(n+2)+n+1)` -/
def P2846441963871982407.Spec : Prop :=
  ∀ n, P2846441963871982407.a n = A027972 (n + 5)

end A027972

/-!
# A027973: a(n) = T(n,n) + T(n,n+1) + ... + T(n,2n), T given by A027960.

The programs for A027973, the canonical program `A027973.P9190684312944023140` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027973 has offset 0).

The definition of A027973 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027973.P8415443318859442847

`ogf((1+x-2x^2)/(1-3x+x^2+2x^3))`
-/

namespace A027973.P8415443318859442847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -2] [1, -3, 1, 2] n

end

end A027973.P8415443318859442847

namespace A027973

/-- `ogf((1+x-2x^2)/(1-3x+x^2+2x^3))` -/
def P8415443318859442847.Spec : Prop :=
  ∀ n, P8415443318859442847.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8415443318859442847.correct : P8415443318859442847.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P8415443318859442847.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a]

end A027973

/-! ## A027973.P9190684312944023140

`2^(n+2)-A000032(n+2)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027973

/-- `2^(n+2)-A000032(n+2)` -/
def P9190684312944023140.Spec : Prop :=
  ∀ n, P9190684312944023140.a n = A027973 n

theorem P9190684312944023140.correct : P9190684312944023140.Spec := by
  intro n
  simp only [A027973]

end A027973

/-! ## A027973.P7871686082966006587

`2^(n+2)+A000045(n)-A000045(n+4)`
-/

namespace A027973.P7871686082966006587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) + A000045 n - A000045 (n + 4)

end

end A027973.P7871686082966006587

namespace A027973

/-- `2^(n+2)+A000045(n)-A000045(n+4)` -/
def P7871686082966006587.Spec : Prop :=
  ∀ n, P7871686082966006587.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7871686082966006587.correct : P7871686082966006587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P7871686082966006587.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A027973

/-! ## A027973.P2386611751696211680

`round(2^(n+2)-ϕ^(n+2))`
-/

namespace A027973.P2386611751696211680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 ^ (n + 2) : ℝ) - Real.goldenRatio ^ (n + 2))

end

end A027973.P2386611751696211680

namespace A027973

/-- `round(2^(n+2)-ϕ^(n+2))` -/
def P2386611751696211680.Spec : Prop :=
  ∀ n, P2386611751696211680.a n = A027973 n

end A027973

/-! ## A027973.P17157778531911406182

`2^n+a(n-1)+a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A027973.P17157778531911406182
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  2 ^ n + (a (n - 1) + a (n - 2))

end

end A027973.P17157778531911406182

namespace A027973

/-- `2^n+a(n-1)+a(n-2)` -/
def P17157778531911406182.Spec : Prop :=
  ∀ n, (P17157778531911406182.a n : ℤ) = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17157778531911406182.correct : P17157778531911406182.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P17157778531911406182.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a]

end A027973

/-! ## A027973.P8418175860252330546

`2^(n+1)-A227200(n+1)`
-/

namespace A027973.P8418175860252330546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A227200 (n + 1)

end

end A027973.P8418175860252330546

namespace A027973

/-- `2^(n+1)-A227200(n+1)` -/
def P8418175860252330546.Spec : Prop :=
  ∀ n, P8418175860252330546.a n = A027973 n

/-- Found by the tactic `unfold_references`. -/
theorem P8418175860252330546.correct : P8418175860252330546.Spec := by
  intro n
  simp only [A027973, Nat.add_sub_cancel, A027973.P8418175860252330546.a, A027973.P9190684312944023140.a, A000032, A000032.P8352177345629330861.a, A227200, A227200.P9264526407839763535.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A027973

/-! ## A027973.P9162213147273907361

`2^(n+2)-A000204(n+2)`
-/

namespace A027973.P9162213147273907361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) - A000204 (n + 2)

end

end A027973.P9162213147273907361

namespace A027973

/-- `2^(n+2)-A000204(n+2)` -/
def P9162213147273907361.Spec : Prop :=
  ∀ n, P9162213147273907361.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9162213147273907361.correct : P9162213147273907361.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P9162213147273907361.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a, A000204, A000204.P16665566879852712575.a]

end A027973

/-! ## A027973.P573801241454028078

`2^(n+2)-A169985(n+2)`
-/

namespace A027973.P573801241454028078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) - A169985 (n + 2)

end

end A027973.P573801241454028078

namespace A027973

/-- `2^(n+2)-A169985(n+2)` -/
def P573801241454028078.Spec : Prop :=
  ∀ n, P573801241454028078.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P573801241454028078.correct : P573801241454028078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P573801241454028078.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a, A169985, A169985.P6149354836751180711.a]

end A027973

/-! ## A027973.P15132874481122778021

`2^(n+2)-A254729(n+3)`
-/

namespace A027973.P15132874481122778021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 2) : ℤ) - A254729 (n + 3)

end

end A027973.P15132874481122778021

namespace A027973

/-- `2^(n+2)-A254729(n+3)` -/
def P15132874481122778021.Spec : Prop :=
  ∀ n, P15132874481122778021.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15132874481122778021.correct : P15132874481122778021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P15132874481122778021.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a, A254729, A254729.P5806604136523306291.a]

end A027973

/-! ## A027973.P11724789231983308911

`Δ[A000032(n)]+2*a(n-1)` with `a(0)=1`
-/

namespace A027973.P11724789231983308911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n + 2 * a (n - 1)

end

end A027973.P11724789231983308911

namespace A027973

/-- `Δ[A000032(n)]+2*a(n-1)` -/
def P11724789231983308911.Spec : Prop :=
  ∀ n, P11724789231983308911.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11724789231983308911.correct : P11724789231983308911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P11724789231983308911.f1, A027973.P11724789231983308911.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a]

end A027973

/-! ## A027973.P9967371258158438643

`A000032(n-1)+2*a(n-1)` with `a(0)=1`
-/

namespace A027973.P9967371258158438643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000032 (n - 1) + 2 * a (n - 1)

end

end A027973.P9967371258158438643

namespace A027973

/-- `A000032(n-1)+2*a(n-1)` -/
def P9967371258158438643.Spec : Prop :=
  ∀ n, P9967371258158438643.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9967371258158438643.correct : P9967371258158438643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P9967371258158438643.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a]

end A027973

/-! ## A027973.P1424097198914000665

`Δ[-A000032(n+3)]+2^(n+2)`
-/

namespace A027973.P1424097198914000665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A000032 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (2 ^ (n + 2) : ℤ)

end

end A027973.P1424097198914000665

namespace A027973

/-- `Δ[-A000032(n+3)]+2^(n+2)` -/
def P1424097198914000665.Spec : Prop :=
  ∀ n, P1424097198914000665.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1424097198914000665.correct : P1424097198914000665.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P1424097198914000665.f1, A027973.P1424097198914000665.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a]

end A027973

/-! ## A027973.P12703525694471904211

`A104004(n)+A027934(n)`
-/

namespace A027973.P12703525694471904211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104004 n + A027934 n

end

end A027973.P12703525694471904211

namespace A027973

/-- `A104004(n)+A027934(n)` -/
def P12703525694471904211.Spec : Prop :=
  ∀ n, P12703525694471904211.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12703525694471904211.correct : P12703525694471904211.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P12703525694471904211.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a, A027934, A027934.P16798785412658734534.a, A104004, A104004.P7340394545924989123.a]

end A027973

/-! ## A027973.P13148458984946217736

`A175657(n)+A008466(n)`
-/

namespace A027973.P13148458984946217736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175657 n + A008466 n

end

end A027973.P13148458984946217736

namespace A027973

/-- `A175657(n)+A008466(n)` -/
def P13148458984946217736.Spec : Prop :=
  ∀ n, P13148458984946217736.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13148458984946217736.correct : P13148458984946217736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P13148458984946217736.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a, A008466, A008466.P13225017953189168160.a, A175657, A175657.P3585163308065695257.a, A000045, A000045.P11838749114346432762.a]

end A027973

/-! ## A027973.P13410258594515414305

`A175661(n)-A000045(n)`
-/

namespace A027973.P13410258594515414305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175661 n - A000045 n

end

end A027973.P13410258594515414305

namespace A027973

/-- `A175661(n)-A000045(n)` -/
def P13410258594515414305.Spec : Prop :=
  ∀ n, P13410258594515414305.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13410258594515414305.correct : P13410258594515414305.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P13410258594515414305.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A175661, A175661.P8072801347838773586.a]

end A027973

/-! ## A027973.P4115770006096404706

`A171497(n)-A288219(n)`
-/

namespace A027973.P4115770006096404706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171497 n - A288219 n

end

end A027973.P4115770006096404706

namespace A027973

/-- `A171497(n)-A288219(n)` -/
def P4115770006096404706.Spec : Prop :=
  ∀ n, P4115770006096404706.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4115770006096404706.correct : P4115770006096404706.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P4115770006096404706.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a, A171497, A171497.P12966214924374384027.a, A288219, A288219.P15521803199415828258.a]

end A027973

/-! ## A027973.P592082118027263158

`A008466(n+2)+A000045(n)`
-/

namespace A027973.P592082118027263158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008466 (n + 2) + A000045 n

end

end A027973.P592082118027263158

namespace A027973

/-- `A008466(n+2)+A000045(n)` -/
def P592082118027263158.Spec : Prop :=
  ∀ n, P592082118027263158.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P592082118027263158.correct : P592082118027263158.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P592082118027263158.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A008466, A008466.P13225017953189168160.a]

end A027973

/-! ## A027973.P5678890660822943266

`A335714(n+2)+A001629(n)`
-/

namespace A027973.P5678890660822943266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335714 (n + 2) + A001629 n

end

end A027973.P5678890660822943266

namespace A027973

/-- `A335714(n+2)+A001629(n)` -/
def P5678890660822943266.Spec : Prop :=
  ∀ n, P5678890660822943266.a n = A027973 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5678890660822943266.correct : P5678890660822943266.Spec := by
  sequence_tactic Tactics.window7_closers_references [A027973] [A027973.P5678890660822943266.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a, A001629, A001629.P5625967319348901745.a, A335714, A335714.P12709213999047574782.a]

end A027973

/-! ## A027973.P17850259272999296757

`A228038(n+2)-A014739(n)`
-/

namespace A027973.P17850259272999296757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228038 (n + 2) - A014739 n

end

end A027973.P17850259272999296757

namespace A027973

/-- `A228038(n+2)-A014739(n)` -/
def P17850259272999296757.Spec : Prop :=
  ∀ n, P17850259272999296757.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17850259272999296757.correct : P17850259272999296757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P17850259272999296757.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a, A014739, A014739.P6366722670631811608.a, A228038, A228038.P7226811291591007691.a]

end A027973

/-! ## A027973.P13929971503227954785

`A389886(n+3)+A117591(n)`
-/

namespace A027973.P13929971503227954785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389886 (n + 3) + A117591 n

end

end A027973.P13929971503227954785

namespace A027973

/-- `A389886(n+3)+A117591(n)` -/
def P13929971503227954785.Spec : Prop :=
  ∀ n, P13929971503227954785.a n = A027973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13929971503227954785.correct : P13929971503227954785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027973] [A027973.P13929971503227954785.a, A027973.P9190684312944023140.a] [A000032, A000032.P8352177345629330861.a, A117591, A117591.P16275801565193355413.a, A389886, A389886.P15009672084438795900.a, A000045, A000045.P11838749114346432762.a]

end A027973

/-!
# A027974: a(n) = Sum_{k=1..n+1} A027960(n+1, n+1+k).

The programs for A027974, the canonical program `A027974.P578989068893304175` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027974 has offset 0).

The definition of A027974 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027974.P658450281209712375

`ogf((1+2x)/(1-3x+x^2+2x^3))`
-/

namespace A027974.P658450281209712375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -3, 1, 2] n

end

end A027974.P658450281209712375

namespace A027974

/-- `ogf((1+2x)/(1-3x+x^2+2x^3))` -/
def P658450281209712375.Spec : Prop :=
  ∀ n, P658450281209712375.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P658450281209712375.correct : P658450281209712375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P658450281209712375.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a]

end A027974

/-! ## A027974.P578989068893304175

`2^(n+3)-A000032(n+4)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027974

/-- `2^(n+3)-A000032(n+4)` -/
def P578989068893304175.Spec : Prop :=
  ∀ n, P578989068893304175.a n = A027974 n

theorem P578989068893304175.correct : P578989068893304175.Spec := by
  intro n
  simp only [A027974]

end A027974

/-! ## A027974.P2226801598680341389

`2^(n+3)-A000045(n+5)-A000045(n+3)`
-/

namespace A027974.P2226801598680341389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 3) : ℤ) - A000045 (n + 5) - A000045 (n + 3)

end

end A027974.P2226801598680341389

namespace A027974

/-- `2^(n+3)-A000045(n+5)-A000045(n+3)` -/
def P2226801598680341389.Spec : Prop :=
  ∀ n, P2226801598680341389.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2226801598680341389.correct : P2226801598680341389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P2226801598680341389.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A027974

/-! ## A027974.P3933671417690020004

`3*a(n-1)-a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=5, a(2)=14`
-/

namespace A027974.P3933671417690020004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 14] fun n a =>
  3 * a (n - 1) - a (n - 2) - 2 * a (n - 3)

end

end A027974.P3933671417690020004

namespace A027974

/-- `3*a(n-1)-a(n-2)-2*a(n-3)` -/
def P3933671417690020004.Spec : Prop :=
  ∀ n, P3933671417690020004.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3933671417690020004.correct : P3933671417690020004.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P3933671417690020004.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a]

end A027974

/-! ## A027974.P333316492334394482

`Δ[floor(∑[ϕ^n])]+2*a(n-1)` with `a(0)=1`
-/

namespace A027974.P333316492334394482
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f2 j⌋

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n + 2 * a (n - 1)

end

end A027974.P333316492334394482

namespace A027974

/-- `Δ[floor(∑[ϕ^n])]+2*a(n-1)` -/
def P333316492334394482.Spec : Prop :=
  ∀ n, P333316492334394482.a n = A027974 n

end A027974

/-! ## A027974.P13703913501881895997

`∑[2^n+a(n-1)+a(n-2)]` with `a(0)=1, a(1)=4`
-/

namespace A027974.P13703913501881895997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  2 ^ n + (f1 (n - 1) + f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027974.P13703913501881895997

namespace A027974

/-- `∑[2^n+a(n-1)+a(n-2)]` -/
def P13703913501881895997.Spec : Prop :=
  ∀ n, (P13703913501881895997.a n : ℤ) = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13703913501881895997.correct : P13703913501881895997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P13703913501881895997.f1, A027974.P13703913501881895997.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a]

end A027974

/-! ## A027974.P7777615993744443497

`2^(n+1)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=5`
-/

namespace A027974.P7777615993744443497
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 ^ (n + 1) + (a (n - 1) + a (n - 2))

end

end A027974.P7777615993744443497

namespace A027974

/-- `2^(n+1)+a(n-1)+a(n-2)` -/
def P7777615993744443497.Spec : Prop :=
  ∀ n, (P7777615993744443497.a n : ℤ) = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7777615993744443497.correct : P7777615993744443497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P7777615993744443497.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a]

end A027974

/-! ## A027974.P8297094076135285973

`∑[A027973(n)]`
-/

namespace A027974.P8297094076135285973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027973 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027974.P8297094076135285973

namespace A027974

/-- `∑[A027973(n)]` -/
def P8297094076135285973.Spec : Prop :=
  ∀ n, P8297094076135285973.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8297094076135285973.correct : P8297094076135285973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P8297094076135285973.f1, A027974.P8297094076135285973.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a, A027973, A027973.P9190684312944023140.a]

end A027974

/-! ## A027974.P7518775430096639330

`record[abs(A142585(n))]`
-/

namespace A027974.P7518775430096639330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A142585 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027974.P7518775430096639330

namespace A027974

/-- `record[abs(A142585(n))]` -/
def P7518775430096639330.Spec : Prop :=
  ∀ n, P7518775430096639330.a n = A027974 n

end A027974

/-! ## A027974.P10520661298226608700

`abs(A227200(n+3))`
-/

namespace A027974.P10520661298226608700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A227200 (n + 3)|

end

end A027974.P10520661298226608700

namespace A027974

/-- `abs(A227200(n+3))` -/
def P10520661298226608700.Spec : Prop :=
  ∀ n, P10520661298226608700.a n = A027974 n

end A027974

/-! ## A027974.P3141818672254138104

`2^(n+3)-A288219(n+2)`
-/

namespace A027974.P3141818672254138104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 3) : ℤ) - A288219 (n + 2)

end

end A027974.P3141818672254138104

namespace A027974

/-- `2^(n+3)-A288219(n+2)` -/
def P3141818672254138104.Spec : Prop :=
  ∀ n, P3141818672254138104.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3141818672254138104.correct : P3141818672254138104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P3141818672254138104.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a, A288219, A288219.P15521803199415828258.a]

end A027974

/-! ## A027974.P2700208013071618900

`2^(n+3)-A163695(n+3)`
-/

namespace A027974.P2700208013071618900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 3) : ℤ) - A163695 (n + 3)

end

end A027974.P2700208013071618900

namespace A027974

/-- `2^(n+3)-A163695(n+3)` -/
def P2700208013071618900.Spec : Prop :=
  ∀ n, P2700208013071618900.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2700208013071618900.correct : P2700208013071618900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P2700208013071618900.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a, A163695, A163695.P11478173791877846260.a]

end A027974

/-! ## A027974.P2084514526973886259

`2*a(n-1)+A001610(n)+1` with `a(0)=1`
-/

namespace A027974.P2084514526973886259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + (A001610 n + 1)

end

end A027974.P2084514526973886259

namespace A027974

/-- `2*a(n-1)+A001610(n)+1` -/
def P2084514526973886259.Spec : Prop :=
  ∀ n, P2084514526973886259.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2084514526973886259.correct : P2084514526973886259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P2084514526973886259.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a, A001610, A001610.P768124038299274592.a]

end A027974

/-! ## A027974.P9547524218353758163

`∑[A104004(n)+A027934(n)]`
-/

namespace A027974.P9547524218353758163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104004 n + A027934 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027974.P9547524218353758163

namespace A027974

/-- `∑[A104004(n)+A027934(n)]` -/
def P9547524218353758163.Spec : Prop :=
  ∀ n, P9547524218353758163.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9547524218353758163.correct : P9547524218353758163.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P9547524218353758163.f1, A027974.P9547524218353758163.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a, A027934, A027934.P16798785412658734534.a, A104004, A104004.P7340394545924989123.a]

end A027974

/-! ## A027974.P12661256723237325055

`A027973(n)-A227200(n+2)`
-/

namespace A027974.P12661256723237325055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027973 n - A227200 (n + 2)

end

end A027974.P12661256723237325055

namespace A027974

/-- `A027973(n)-A227200(n+2)` -/
def P12661256723237325055.Spec : Prop :=
  ∀ n, P12661256723237325055.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12661256723237325055.correct : P12661256723237325055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P12661256723237325055.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a, A027973, A027973.P9190684312944023140.a, A227200, A227200.P9264526407839763535.a]

end A027974

/-! ## A027974.P6213340397484323421

`A389886(n+3)+A316528(n)`
-/

namespace A027974.P6213340397484323421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389886 (n + 3) + A316528 n

end

end A027974.P6213340397484323421

namespace A027974

/-- `A389886(n+3)+A316528(n)` -/
def P6213340397484323421.Spec : Prop :=
  ∀ n, P6213340397484323421.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6213340397484323421.correct : P6213340397484323421.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P6213340397484323421.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a, A316528, A316528.P6674647566312435837.a, A389886, A389886.P15009672084438795900.a, A000045, A000045.P11838749114346432762.a]

end A027974

/-! ## A027974.P8197082437810189974

`record[abs(A000032(n)-A011782(n))]`
-/

namespace A027974.P8197082437810189974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000032 n - A011782 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027974.P8197082437810189974

namespace A027974

/-- `record[abs(A000032(n)-A011782(n))]` -/
def P8197082437810189974.Spec : Prop :=
  ∀ n, P8197082437810189974.a n = A027974 n

end A027974

/-! ## A027974.P12774504953426227594

`A175661(n+1)-A000285(n+1)`
-/

namespace A027974.P12774504953426227594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175661 (n + 1) - A000285 (n + 1)

end

end A027974.P12774504953426227594

namespace A027974

/-- `A175661(n+1)-A000285(n+1)` -/
def P12774504953426227594.Spec : Prop :=
  ∀ n, P12774504953426227594.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12774504953426227594.correct : P12774504953426227594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P12774504953426227594.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a, A000285, A000285.P4375140302630972773.a, A175661, A175661.P8072801347838773586.a, A000045, A000045.P11838749114346432762.a]

end A027974

/-! ## A027974.P4146682681826767081

`A027973(n+1)-A000204(n+2)`
-/

namespace A027974.P4146682681826767081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027973 (n + 1) - A000204 (n + 2)

end

end A027974.P4146682681826767081

namespace A027974

/-- `A027973(n+1)-A000204(n+2)` -/
def P4146682681826767081.Spec : Prop :=
  ∀ n, P4146682681826767081.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4146682681826767081.correct : P4146682681826767081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P4146682681826767081.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a, A000204, A000204.P16665566879852712575.a, A027973, A027973.P9190684312944023140.a]

end A027974

/-! ## A027974.P6259615599739187418

`A175660(n+1)-A000045(n+2)`
-/

namespace A027974.P6259615599739187418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175660 (n + 1) - A000045 (n + 2)

end

end A027974.P6259615599739187418

namespace A027974

/-- `A175660(n+1)-A000045(n+2)` -/
def P6259615599739187418.Spec : Prop :=
  ∀ n, P6259615599739187418.a n = A027974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6259615599739187418.correct : P6259615599739187418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027974] [A027974.P6259615599739187418.a, A027974.P578989068893304175.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A175660, A175660.P12416501163198751155.a]

end A027974

/-!
# A027975: a(n) is the n-th diagonal sum of left justified array T given by A027960.

The programs for A027975, the canonical program `A027975.P9460042647220153087` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027975 has offset 0).

The definition of A027975 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027975.P13673977317567474940

`ogf((1+2x^2)/(1-x-x^2+x^4))`
-/

namespace A027975.P13673977317567474940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 2] [1, -1, -1, 0, 1] n

end

end A027975.P13673977317567474940

namespace A027975

/-- `ogf((1+2x^2)/(1-x-x^2+x^4))` -/
def P13673977317567474940.Spec : Prop :=
  ∀ n, P13673977317567474940.a n = A027975 n

/-- Found by the tactic `generating_function`. -/
theorem P13673977317567474940.correct : P13673977317567474940.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027975, Nat.add_sub_cancel, A027975.P13673977317567474940.a, A027975.P9460042647220153087.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A027975

/-! ## A027975.P9460042647220153087

`a(n-2)+a(n-3)+3` with `a(0)=1, a(1)=1, a(2)=4`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027975

/-- `a(n-2)+a(n-3)+3` -/
def P9460042647220153087.Spec : Prop :=
  ∀ n, (P9460042647220153087.a n : ℤ) = A027975 n

theorem P9460042647220153087.correct : P9460042647220153087.Spec := by
  intro n
  simp only [A027975]

end A027975

/-! ## A027975.P3185781511534993573

`∑[a(n-2)+a(n-3)]` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A027975.P3185781511534993573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 3] fun n f1 =>
  f1 (n - 2) + f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027975.P3185781511534993573

namespace A027975

/-- `∑[a(n-2)+a(n-3)]` -/
def P3185781511534993573.Spec : Prop :=
  ∀ n, (P3185781511534993573.a n : ℤ) = A027975 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3185781511534993573.correct : P3185781511534993573.Spec := by
  sequence_tactic Tactics.keepers_merged [A027975] [A027975.P3185781511534993573.f1, A027975.P3185781511534993573.a, A027975.P9460042647220153087.a] []

end A027975

/-! ## A027975.P5713860815742755933

`a(n-1)-floor(a(n-4)-a(n-2))` with `a(0)=1, a(1)=1, a(2)=4, a(3)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A027975.P5713860815742755933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4, 5] fun n a =>
  a (n - 1) - (a (n - 4) - a (n - 2))

end

end A027975.P5713860815742755933

namespace A027975

/-- `a(n-1)-floor(a(n-4)-a(n-2))` -/
def P5713860815742755933.Spec : Prop :=
  ∀ n, P5713860815742755933.a n = A027975 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5713860815742755933.correct : P5713860815742755933.Spec := by
  sequence_tactic Tactics.keepers_merged [A027975] [A027975.P5713860815742755933.a, A027975.P9460042647220153087.a] []

end A027975

/-! ## A027975.P3000038162834191832

`∑[A276276(n+2)]`
-/

namespace A027975.P3000038162834191832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276276 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027975.P3000038162834191832

namespace A027975

/-- `∑[A276276(n+2)]` -/
def P3000038162834191832.Spec : Prop :=
  ∀ n, P3000038162834191832.a n = A027975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3000038162834191832.correct : P3000038162834191832.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027975] [A027975.P3000038162834191832.f1, A027975.P3000038162834191832.a, A027975.P9460042647220153087.a] [A276276, A276276.P4327462748192803369.a]

end A027975

/-! ## A027975.P17873109849684967616

`∑[A000931(n)+3*A000931(n+1)]`
-/

namespace A027975.P17873109849684967616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 n + 3 * A000931 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027975.P17873109849684967616

namespace A027975

/-- `∑[A000931(n)+3*A000931(n+1)]` -/
def P17873109849684967616.Spec : Prop :=
  ∀ n, P17873109849684967616.a n = A027975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17873109849684967616.correct : P17873109849684967616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027975] [A027975.P17873109849684967616.f1, A027975.P17873109849684967616.a, A027975.P9460042647220153087.a] [A000931, A000931.P8773435820604439870.a]

end A027975

/-! ## A027975.P17540223756155763860

`∑[A134816(n+2)]-Δ[A134816(n+2)]`
-/

namespace A027975.P17540223756155763860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (f2 (n + 1) - f2 n)

end

end A027975.P17540223756155763860

namespace A027975

/-- `∑[A134816(n+2)]-Δ[A134816(n+2)]` -/
def P17540223756155763860.Spec : Prop :=
  ∀ n, P17540223756155763860.a n = A027975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17540223756155763860.correct : P17540223756155763860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027975] [A027975.P17540223756155763860.f1, A027975.P17540223756155763860.f2, A027975.P17540223756155763860.a, A027975.P9460042647220153087.a] [A134816, A134816.P8825365697420007670.a]

end A027975

/-! ## A027975.P119555899859407960

`A000931(n+1)+A054405(n+1)-A052954(n+1)`
-/

namespace A027975.P119555899859407960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (n + 1) + (A054405 (n + 1) - A052954 (n + 1))

end

end A027975.P119555899859407960

namespace A027975

/-- `A000931(n+1)+A054405(n+1)-A052954(n+1)` -/
def P119555899859407960.Spec : Prop :=
  ∀ n, P119555899859407960.a n = A027975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P119555899859407960.correct : P119555899859407960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027975] [A027975.P119555899859407960.a, A027975.P9460042647220153087.a] [A000931, A000931.P8773435820604439870.a, A052954, A052954.P2225336564007639036.a, A054405, A054405.P17452862411664086916.a]

end A027975

/-! ## A027975.P8684335911848276818

`A023434(n+1)+A054405(n+1)-A084338(n+2)`
-/

namespace A027975.P8684335911848276818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023434 (n + 1) + (A054405 (n + 1) - A084338 (n + 2))

end

end A027975.P8684335911848276818

namespace A027975

/-- `A023434(n+1)+A054405(n+1)-A084338(n+2)` -/
def P8684335911848276818.Spec : Prop :=
  ∀ n, P8684335911848276818.a n = A027975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8684335911848276818.correct : P8684335911848276818.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027975] [A027975.P8684335911848276818.a, A027975.P9460042647220153087.a] [A023434, A023434.P18426791889283594592.a, A054405, A054405.P17452862411664086916.a, A084338, A084338.P12869419285375666456.a]

end A027975

/-! ## A027975.P2913348346588237528

`A168637(n+2)-A052954(n+2)`
-/

namespace A027975.P2913348346588237528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168637 (n + 2) - A052954 (n + 2)

end

end A027975.P2913348346588237528

namespace A027975

/-- `A168637(n+2)-A052954(n+2)` -/
def P2913348346588237528.Spec : Prop :=
  ∀ n, P2913348346588237528.a n = A027975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2913348346588237528.correct : P2913348346588237528.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027975] [A027975.P2913348346588237528.a, A027975.P9460042647220153087.a] [A052954, A052954.P2225336564007639036.a, A168637, A168637.P16284751033868336252.a]

end A027975

/-!
# A027976: n-th diagonal sum of right justified array T given by A027960.

The programs for A027976, the canonical program `A027976.P12652982171173166105` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027976 has offset 0).

The definition of A027976 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027976.P9025698697711626778

`ogf((1+2x^2)/(1-x-x^2-x^3+x^4+x^5))`
-/

namespace A027976.P9025698697711626778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 2] [1, -1, -1, -1, 1, 1] n

end

end A027976.P9025698697711626778

namespace A027976

/-- `ogf((1+2x^2)/(1-x-x^2-x^3+x^4+x^5))` -/
def P9025698697711626778.Spec : Prop :=
  ∀ n, P9025698697711626778.a n = A027976 n

/-- Found by the tactic `generating_function`. -/
theorem P9025698697711626778.correct : P9025698697711626778.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027976, Nat.add_sub_cancel, A027976.P9025698697711626778.a, A027976.P12652982171173166105.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A027976

/-! ## A027976.P12652982171173166105

`a(n-1)+a(n-2)+a(n-3)-a(n-4)-a(n-5)` with `a(0)=1, a(1)=1, a(2)=4, a(3)=6, a(4)=10`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027976

/-- `a(n-1)+a(n-2)+a(n-3)-a(n-4)-a(n-5)` -/
def P12652982171173166105.Spec : Prop :=
  ∀ n, P12652982171173166105.a n = A027976 n

theorem P12652982171173166105.correct : P12652982171173166105.Spec := by
  intro n
  simp only [A027976]

end A027976

/-! ## A027976.P14154414298697965972

`(A000045(n+1)+A000032(n+2)-2*sin(2*π*n/3)/sqrt(3)-2)/2`
-/

namespace A027976.P14154414298697965972
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((A000045 (n + 1) + A000032 (n + 2) : ℝ) - 2 * Real.sin (2 * Real.pi * (n : ℝ) / 3) / Real.sqrt (3 : ℝ) - 2) / 2

end

end A027976.P14154414298697965972

namespace A027976

/-- `(A000045(n+1)+A000032(n+2)-2*sin(2*π*n/3)/sqrt(3)-2)/2` -/
def P14154414298697965972.Spec : Prop :=
  ∀ n, P14154414298697965972.a n = (A027976 n : ℝ)

end A027976

/-! ## A027976.P7328396634689398816

`(A000045(n)+4*A000045(n+1)-A102283(n)-2)/2`
-/

namespace A027976.P7328396634689398816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 n + 4 * A000045 (n + 1) - A102283 n - 2 : ℚ) / 2

end

end A027976.P7328396634689398816

namespace A027976

/-- `(A000045(n)+4*A000045(n+1)-A102283(n)-2)/2` -/
def P7328396634689398816.Spec : Prop :=
  ∀ n, P7328396634689398816.a n = (A027976 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7328396634689398816.correct : P7328396634689398816.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027976] [A027976.P7328396634689398816.a, A027976.P12652982171173166105.a] [A000045, A000045.P11838749114346432762.a, A102283, A102283.P18218274576938374007.a]

end A027976

/-! ## A027976.P5480970705537602933

`A104449(n)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A027976.P5480970705537602933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4] fun n a =>
  A104449 n + a (n - 3)

end

end A027976.P5480970705537602933

namespace A027976

/-- `A104449(n)+a(n-3)` -/
def P5480970705537602933.Spec : Prop :=
  ∀ n, P5480970705537602933.a n = A027976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5480970705537602933.correct : P5480970705537602933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027976] [A027976.P5480970705537602933.a, A027976.P12652982171173166105.a] [A104449, A104449.P3916126840219185072.a]

end A027976

/-! ## A027976.P6829760932445765277

`A093040(n+1)+A000071(n+1)`
-/

namespace A027976.P6829760932445765277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093040 (n + 1) + A000071 (n + 1)

end

end A027976.P6829760932445765277

namespace A027976

/-- `A093040(n+1)+A000071(n+1)` -/
def P6829760932445765277.Spec : Prop :=
  ∀ n, P6829760932445765277.a n = A027976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6829760932445765277.correct : P6829760932445765277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027976] [A027976.P6829760932445765277.a, A027976.P12652982171173166105.a] [A000071, A000071.P17543778731970887199.a, A093040, A093040.P12314796627639220076.a, A000045, A000045.P11838749114346432762.a]

end A027976

/-! ## A027976.P6367487901224752904

`A104221(n+1)+A004695(n+3)`
-/

namespace A027976.P6367487901224752904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104221 (n + 1) + A004695 (n + 3)

end

end A027976.P6367487901224752904

namespace A027976

/-- `A104221(n+1)+A004695(n+3)` -/
def P6367487901224752904.Spec : Prop :=
  ∀ n, P6367487901224752904.a n = A027976 n

end A027976

/-! ## A027976.P1244377538045205181

`A000045(n+1)+A093040(n+1)-1`
-/

namespace A027976.P1244377538045205181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A093040 (n + 1) - 1)

end

end A027976.P1244377538045205181

namespace A027976

/-- `A000045(n+1)+A093040(n+1)-1` -/
def P1244377538045205181.Spec : Prop :=
  ∀ n, P1244377538045205181.a n = A027976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1244377538045205181.correct : P1244377538045205181.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027976] [A027976.P1244377538045205181.a, A027976.P12652982171173166105.a] [A000045, A000045.P11838749114346432762.a, A093040, A093040.P12314796627639220076.a]

end A027976

/-! ## A027976.P10911083149004830206

`∑[A000045(n+1)]-Δ[A004695(n+1)]`
-/

namespace A027976.P10911083149004830206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (f2 (n + 1) - f2 n)

end

end A027976.P10911083149004830206

namespace A027976

/-- `∑[A000045(n+1)]-Δ[A004695(n+1)]` -/
def P10911083149004830206.Spec : Prop :=
  ∀ n, P10911083149004830206.a n = A027976 n

end A027976

/-! ## A027976.P834927159415817329

`∑[A100886(n)]+1-A000045(n)`
-/

namespace A027976.P834927159415817329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100886 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A000045 n)

end

end A027976.P834927159415817329

namespace A027976

/-- `∑[A100886(n)]+1-A000045(n)` -/
def P834927159415817329.Spec : Prop :=
  ∀ n, P834927159415817329.a n = A027976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P834927159415817329.correct : P834927159415817329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027976] [A027976.P834927159415817329.f1, A027976.P834927159415817329.a, A027976.P12652982171173166105.a] [A000045, A000045.P11838749114346432762.a, A100886, A100886.P5467426869250509720.a]

end A027976

/-! ## A027976.P14845016559813592623

`Δ[floor((∑[A000285(n)-3]-(2-n))/2)]`
-/

namespace A027976.P14845016559813592623
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n - 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f2 j - (2 - (n : ℤ)) : ℤ) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027976.P14845016559813592623

namespace A027976

/-- `Δ[floor((∑[A000285(n)-3]-(2-n))/2)]` -/
def P14845016559813592623.Spec : Prop :=
  ∀ n, P14845016559813592623.a n = A027976 n

end A027976

/-!
# A027977: a(n) = greatest number in row n of array T given by A027960.

The programs for A027977, there is no canonical definition to state claims against.
-/

/-! ## A027977.P5791037855194623119

`record[xor(A137176(n+1), A155076(n+1))]`
-/

namespace A027977.P5791037855194623119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A137176 (n + 1)) (A155076 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027977.P5791037855194623119

/-! ## A027977.P16485904843042049952

`record[A137176(n+2)/A026519(2*(n+1))]`
-/

namespace A027977.P16485904843042049952
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137176 (n + 2) : ℚ) / (A026519 (2 * (n + 1)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027977.P16485904843042049952

/-! ## A027977.P15024240796308850250

`A286516(A131128(n))+A131169(n)`
-/

namespace A027977.P15024240796308850250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286516 (A131128 n).toNat + A131169 n

end

end A027977.P15024240796308850250

/-! ## A027977.P1207747779034906703

`record[A027960(n)/A000005(A026998(2*(n+1)))]`
-/

namespace A027977.P1207747779034906703
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027960 n : ℚ) / (A000005 (A026998 (2 * (n + 1))).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027977.P1207747779034906703

/-!
# A027978: a(n) = self-convolution of row n of array T given by A027960.

The programs for A027978, the canonical program `A027978.P13290445822772738107` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027978 has offset 0).

The definition of A027978 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027978.P3989774956585843881

`ogf((1+5x-13x^2+8x^3)/(1-6x+11x^2-6x^3+x^4))`
-/

namespace A027978.P3989774956585843881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -13, 8] [1, -6, 11, -6, 1] n

end

end A027978.P3989774956585843881

namespace A027978

/-- `ogf((1+5x-13x^2+8x^3)/(1-6x+11x^2-6x^3+x^4))` -/
def P3989774956585843881.Spec : Prop :=
  ∀ n, P3989774956585843881.a n = A027978 n

/-- Found by the tactic `generating_function`. -/
theorem P3989774956585843881.correct : P3989774956585843881.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027978, Nat.add_sub_cancel, A027978.P3989774956585843881.a, A027978.P13290445822772738107.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A027978

/-! ## A027978.P13290445822772738107

`5*a(n-1)-5*a(n-2)-5*a(n-3)+5*a(n-4)-a(n-5)` with `a(0)=1, a(1)=11, a(2)=42, a(3)=145, a(4)=473`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027978

/-- `5*a(n-1)-5*a(n-2)-5*a(n-3)+5*a(n-4)-a(n-5)` -/
def P13290445822772738107.Spec : Prop :=
  ∀ n, P13290445822772738107.a n = A027978 n

theorem P13290445822772738107.correct : P13290445822772738107.Spec := by
  intro n
  simp only [A027978]

end A027978

/-! ## A027978.P17250728771639533981

`A146005(2*n)+A000285(2*n)`
-/

namespace A027978.P17250728771639533981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146005 (2 * n) + A000285 (2 * n)

end

end A027978.P17250728771639533981

namespace A027978

/-- `A146005(2*n)+A000285(2*n)` -/
def P17250728771639533981.Spec : Prop :=
  ∀ n, P17250728771639533981.a n = A027978 n

end A027978

/-! ## A027978.P16355615592161108127

`2*A027979(n)-A000204(n+1)²`
-/

namespace A027978.P16355615592161108127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A027979 n - A000204 (n + 1) ^ 2

end

end A027978.P16355615592161108127

namespace A027978

/-- `2*A027979(n)-A000204(n+1)²` -/
def P16355615592161108127.Spec : Prop :=
  ∀ n, P16355615592161108127.a n = A027978 n

end A027978

/-! ## A027978.P8127896645451720508

`A258321(2*n)+A000032(2*n+1)`
-/

namespace A027978.P8127896645451720508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258321 (2 * n) + A000032 (2 * n + 1)

end

end A027978.P8127896645451720508

namespace A027978

/-- `A258321(2*n)+A000032(2*n+1)` -/
def P8127896645451720508.Spec : Prop :=
  ∀ n, P8127896645451720508.a n = A027978 n

end A027978

/-! ## A027978.P11726258336178281725

`A258321(2*n)+A000204(2*n+1)`
-/

namespace A027978.P11726258336178281725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258321 (2 * n) + A000204 (2 * n + 1)

end

end A027978.P11726258336178281725

namespace A027978

/-- `A258321(2*n)+A000204(2*n+1)` -/
def P11726258336178281725.Spec : Prop :=
  ∀ n, P11726258336178281725.a n = A027978 n

end A027978

/-! ## A027978.P15330635283550765712

`A258321(2*n)+A014217(2*n+1)`
-/

namespace A027978.P15330635283550765712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258321 (2 * n) + A014217 (2 * n + 1)

end

end A027978.P15330635283550765712

namespace A027978

/-- `A258321(2*n)+A014217(2*n+1)` -/
def P15330635283550765712.Spec : Prop :=
  ∀ n, P15330635283550765712.a n = A027978 n

end A027978

/-! ## A027978.P16214269847709569033

`A094588(2*n+1)+2*A094588(2*n)`
-/

namespace A027978.P16214269847709569033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094588 (2 * n + 1) + 2 * A094588 (2 * n)

end

end A027978.P16214269847709569033

namespace A027978

/-- `A094588(2*n+1)+2*A094588(2*n)` -/
def P16214269847709569033.Spec : Prop :=
  ∀ n, P16214269847709569033.a n = A027978 n

end A027978

/-!
# A027979: a(n) = Sum_{k=0..n} T(n,k)*T(n,2n-k), T given by A027960.

The programs for A027979, the canonical program `A027979.P7543321819054048890` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027979 has offset 0).

The definition of A027979 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027979.P11028463838594327063

`ogf((1+5x-16x^2+7x^3+2x^4)/(1-5x+5x^2+5x^3-5x^4+x^5))`
-/

namespace A027979.P11028463838594327063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -16, 7, 2] [1, -5, 5, 5, -5, 1] n

end

end A027979.P11028463838594327063

namespace A027979

/-- `ogf((1+5x-16x^2+7x^3+2x^4)/(1-5x+5x^2+5x^3-5x^4+x^5))` -/
def P11028463838594327063.Spec : Prop :=
  ∀ n, P11028463838594327063.a n = A027979 n

end A027979

/-! ## A027979.P7543321819054048890

`(n+1)*A000032(2*n)+3*A000045(2*n)-(-1)^n`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027979

/-- `(n+1)*A000032(2*n)+3*A000045(2*n)-(-1)^n` -/
def P7543321819054048890.Spec : Prop :=
  ∀ n, P7543321819054048890.a n = A027979 n

theorem P7543321819054048890.correct : P7543321819054048890.Spec := by
  intro n
  simp only [A027979]

end A027979

/-!
# A027980: a(n) = Sum_{k=0..n-1} T(n,k)*T(n,2n-k), T given by A027960.

The programs for A027980, the canonical program `A027980.P9681109948795194125` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027980 has offset 0).

The definition of A027980 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027980.P15240112456504485110

`ogf((1+8x-12x^2+6x^3)/(1-5x+5x^2+5x^3-5x^4+x^5))`
-/

namespace A027980.P15240112456504485110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, -12, 6] [1, -5, 5, 5, -5, 1] n

end

end A027980.P15240112456504485110

namespace A027980

/-- `ogf((1+8x-12x^2+6x^3)/(1-5x+5x^2+5x^3-5x^4+x^5))` -/
def P15240112456504485110.Spec : Prop :=
  ∀ n, P15240112456504485110.a n = A027980 n

end A027980

/-! ## A027980.P9681109948795194125

`(n+1)*A000032(2*n+2)-A000045(2*n+1)-(-1)^n`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027980

/-- `(n+1)*A000032(2*n+2)-A000045(2*n+1)-(-1)^n` -/
def P9681109948795194125.Spec : Prop :=
  ∀ n, P9681109948795194125.a n = A027980 n

theorem P9681109948795194125.correct : P9681109948795194125.Spec := by
  intro n
  simp only [A027980]

end A027980

/-! ## A027980.P11130188672692586714

`(n+1)*(A000045(2*n+3)+A000045(2*n+1))-A000045(2*n+1)-(-1)^n`
-/

namespace A027980.P11130188672692586714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A000045 (2 * n + 3) + A000045 (2 * n + 1)) - A000045 (2 * n + 1) - (-1) ^ n

end

end A027980.P11130188672692586714

namespace A027980

/-- `(n+1)*(A000045(2*n+3)+A000045(2*n+1))-A000045(2*n+1)-(-1)^n` -/
def P11130188672692586714.Spec : Prop :=
  ∀ n, P11130188672692586714.a n = A027980 n

end A027980

/-! ## A027980.P7519804516390433527

`A024469(Δ[n²])`
-/

namespace A027980.P7519804516390433527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024469 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A027980.P7519804516390433527

namespace A027980

/-- `A024469(Δ[n²])` -/
def P7519804516390433527.Spec : Prop :=
  ∀ n, P7519804516390433527.a n = A027980 n

end A027980

/-! ## A027980.P5398295459808024036

`A027979(n+1)-A000204(n+2)²`
-/

namespace A027980.P5398295459808024036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027979 (n + 1) - A000204 (n + 2) ^ 2

end

end A027980.P5398295459808024036

namespace A027980

/-- `A027979(n+1)-A000204(n+2)²` -/
def P5398295459808024036.Spec : Prop :=
  ∀ n, P5398295459808024036.a n = A027980 n

end A027980

/-! ## A027980.P10272330196371410384

`A027978(n+1)-A027979(n+1)`
-/

namespace A027980.P10272330196371410384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027978 (n + 1) - A027979 (n + 1)

end

end A027980.P10272330196371410384

namespace A027980

/-- `A027978(n+1)-A027979(n+1)` -/
def P10272330196371410384.Spec : Prop :=
  ∀ n, P10272330196371410384.a n = A027980 n

end A027980

/-! ## A027980.P14542047406417975631

`A004799(2*n+1)-A025089(2*n+1)`
-/

namespace A027980.P14542047406417975631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004799 (2 * n + 1) - A025089 (2 * n + 1)

end

end A027980.P14542047406417975631

namespace A027980

/-- `A004799(2*n+1)-A025089(2*n+1)` -/
def P14542047406417975631.Spec : Prop :=
  ∀ n, P14542047406417975631.a n = A027980 n

end A027980

/-! ## A027980.P8108455674903511967

`A067979(∑[4*n])`
-/

namespace A027980.P8108455674903511967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067979 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027980.P8108455674903511967

namespace A027980

/-- `A067979(∑[4*n])` -/
def P8108455674903511967.Spec : Prop :=
  ∀ n, P8108455674903511967.a n = A027980 n

end A027980

/-! ## A027980.P3518075802272871990

`A067990(4*∑[n])`
-/

namespace A027980.P3518075802272871990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067990 (4 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A027980.P3518075802272871990

namespace A027980

/-- `A067990(4*∑[n])` -/
def P3518075802272871990.Spec : Prop :=
  ∀ n, P3518075802272871990.a n = A027980 n

end A027980

/-!
# A027981: a(n) = Sum_{k=0..2*n} (k+1)*T(n,k), T given by A027960.

The programs for A027981, the canonical program `A027981.P3364693400701711770` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027981 has offset 0).

The definition of A027981 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027981.P3364693400701711770

`3*2^n*(2*n-1)+4`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027981

/-- `3*2^n*(2*n-1)+4` -/
def P3364693400701711770.Spec : Prop :=
  ∀ n, P3364693400701711770.a n = A027981 n

theorem P3364693400701711770.correct : P3364693400701711770.Spec := by
  intro n
  simp only [A027981]

end A027981

/-! ## A027981.P4616151613734618723

`ogf((1+5x-2x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A027981.P4616151613734618723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -2] [1, -5, 8, -4] n

end

end A027981.P4616151613734618723

namespace A027981

/-- `ogf((1+5x-2x^2)/(1-5x+8x^2-4x^3))` -/
def P4616151613734618723.Spec : Prop :=
  ∀ n, P4616151613734618723.a n = A027981 n

/-- Found by the tactic `generating_function`. -/
theorem P4616151613734618723.correct : P4616151613734618723.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027981, Nat.add_sub_cancel, A027981.P4616151613734618723.a, A027981.P3364693400701711770.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A027981

/-! ## A027981.P12259532712926673654

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=10, a(2)=40`
-/

namespace A027981.P12259532712926673654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10, 40] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A027981.P12259532712926673654

namespace A027981

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P12259532712926673654.Spec : Prop :=
  ∀ n, P12259532712926673654.a n = A027981 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12259532712926673654.correct : P12259532712926673654.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A027981, Nat.add_sub_cancel, A027981.P12259532712926673654.a, A027981.P3364693400701711770.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A027981, Nat.add_sub_cancel, A027981.P12259532712926673654.a, A027981.P3364693400701711770.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A027981

/-! ## A027981.P7377791682312738116

`∑[ogf((1+5x-2x^2)/(1-4x+4x^2))]`
-/

namespace A027981.P7377791682312738116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -2] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027981.P7377791682312738116

namespace A027981

/-- `∑[ogf((1+5x-2x^2)/(1-4x+4x^2))]` -/
def P7377791682312738116.Spec : Prop :=
  ∀ n, P7377791682312738116.a n = A027981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7377791682312738116.correct : P7377791682312738116.Spec := by
  sequence_tactic Tactics.keepers_merged [A027981] [A027981.P7377791682312738116.f1, A027981.P7377791682312738116.a, A027981.P3364693400701711770.a] []

end A027981

/-! ## A027981.P4355370853920282441

`4*(a(n-1)+1-a(n-2))` with `a(0)=1, a(1)=10`
-/

namespace A027981.P4355370853920282441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  4 * (a (n - 1) + (1 - a (n - 2)))

end

end A027981.P4355370853920282441

namespace A027981

/-- `4*(a(n-1)+1-a(n-2))` -/
def P4355370853920282441.Spec : Prop :=
  ∀ n, P4355370853920282441.a n = A027981 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4355370853920282441.correct : P4355370853920282441.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A027981, Nat.add_sub_cancel, A027981.P4355370853920282441.a, A027981.P3364693400701711770.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A027981, Nat.add_sub_cancel, A027981.P4355370853920282441.a, A027981.P3364693400701711770.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A027981

/-! ## A027981.P10813766751494363019

`4*(1-(a(n-2)-a(n-1)))` with `a(0)=1, a(1)=10`
-/

namespace A027981.P10813766751494363019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  4 * (1 - (a (n - 2) - a (n - 1)))

end

end A027981.P10813766751494363019

namespace A027981

/-- `4*(1-(a(n-2)-a(n-1)))` -/
def P10813766751494363019.Spec : Prop :=
  ∀ n, P10813766751494363019.a n = A027981 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10813766751494363019.correct : P10813766751494363019.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A027981, Nat.add_sub_cancel, A027981.P10813766751494363019.a, A027981.P3364693400701711770.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A027981, Nat.add_sub_cancel, A027981.P10813766751494363019.a, A027981.P3364693400701711770.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A027981

/-! ## A027981.P16067553307085056918

`∑[Δ[n²]*A003945(n)]`
-/

namespace A027981.P16067553307085056918
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) * A003945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027981.P16067553307085056918

namespace A027981

/-- `∑[Δ[n²]*A003945(n)]` -/
def P16067553307085056918.Spec : Prop :=
  ∀ n, P16067553307085056918.a n = A027981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16067553307085056918.correct : P16067553307085056918.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027981] [A027981.P16067553307085056918.f2, A027981.P16067553307085056918.f1, A027981.P16067553307085056918.a, A027981.P3364693400701711770.a] [A003945, A003945.P12788170286662564492.a]

end A027981

/-! ## A027981.P16977328756146202166

`∑[(2*n+1)*Δ[A042950(n)]]`
-/

namespace A027981.P16977328756146202166
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027981.P16977328756146202166

namespace A027981

/-- `∑[(2*n+1)*Δ[A042950(n)]]` -/
def P16977328756146202166.Spec : Prop :=
  ∀ n, P16977328756146202166.a n = A027981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16977328756146202166.correct : P16977328756146202166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027981] [A027981.P16977328756146202166.f2, A027981.P16977328756146202166.f1, A027981.P16977328756146202166.a, A027981.P3364693400701711770.a] [A042950, A042950.P4347672096873643109.a]

end A027981

/-! ## A027981.P8471225376772185822

`∑[(2*n+1)*A122391(n+2)]`
-/

namespace A027981.P8471225376772185822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * A122391 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027981.P8471225376772185822

namespace A027981

/-- `∑[(2*n+1)*A122391(n+2)]` -/
def P8471225376772185822.Spec : Prop :=
  ∀ n, P8471225376772185822.a n = A027981 n

end A027981

/-! ## A027981.P12180191448918570963

`∑[(2*n+1)*A074323(2*n)]`
-/

namespace A027981.P12180191448918570963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * A074323 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027981.P12180191448918570963

namespace A027981

/-- `∑[(2*n+1)*A074323(2*n)]` -/
def P12180191448918570963.Spec : Prop :=
  ∀ n, P12180191448918570963.a n = A027981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12180191448918570963.correct : P12180191448918570963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027981] [A027981.P12180191448918570963.f1, A027981.P12180191448918570963.a, A027981.P3364693400701711770.a] [A074323, A074323.P17540863446012312962.a]

end A027981

/-! ## A027981.P6825063134214075201

`∑[(2*n+1)*Δ[A266550(n+2)]]`
-/

namespace A027981.P6825063134214075201
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266550 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027981.P6825063134214075201

namespace A027981

/-- `∑[(2*n+1)*Δ[A266550(n+2)]]` -/
def P6825063134214075201.Spec : Prop :=
  ∀ n, P6825063134214075201.a n = A027981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6825063134214075201.correct : P6825063134214075201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027981] [A027981.P6825063134214075201.f2, A027981.P6825063134214075201.f1, A027981.P6825063134214075201.a, A027981.P3364693400701711770.a] [A266550, A266550.P14581450661997540046.a]

end A027981

/-! ## A027981.P2701255093855919763

`∑[(2*n+1)*A029744(2*n+1)]`
-/

namespace A027981.P2701255093855919763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * A029744 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027981.P2701255093855919763

namespace A027981

/-- `∑[(2*n+1)*A029744(2*n+1)]` -/
def P2701255093855919763.Spec : Prop :=
  ∀ n, P2701255093855919763.a n = A027981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2701255093855919763.correct : P2701255093855919763.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027981] [A027981.P2701255093855919763.f1, A027981.P2701255093855919763.a, A027981.P3364693400701711770.a] [A029744, A029744.P1115822501332250061.a]

end A027981

/-! ## A027981.P6091119955077293451

`∑[(2*n+1)*floor(A091629(n+1)/4)]`
-/

namespace A027981.P6091119955077293451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * ⌊(A091629 (n + 1) : ℚ) / 4⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027981.P6091119955077293451

namespace A027981

/-- `∑[(2*n+1)*floor(A091629(n+1)/4)]` -/
def P6091119955077293451.Spec : Prop :=
  ∀ n, P6091119955077293451.a n = A027981 n

end A027981

/-!
# A027982: a(n) = Sum_{k=0..2*n} (k+1)*T(n, 2*n-k), T given by A027960.

The programs for A027982, the canonical program `A027982.P15404522321963010124` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027982 has offset 0).

The definition of A027982 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027982.P15404522321963010124

`(2*n+11)*2^n-2*(3*n+5)`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027982

/-- `(2*n+11)*2^n-2*(3*n+5)` -/
def P15404522321963010124.Spec : Prop :=
  ∀ n, P15404522321963010124.a n = A027982 n

theorem P15404522321963010124.correct : P15404522321963010124.Spec := by
  intro n
  simp only [A027982]

end A027982

/-! ## A027982.P13504530027505946944

`ogf((1+4x-9x^2-2x^3)/(1-6x+13x^2-12x^3+4x^4))`
-/

namespace A027982.P13504530027505946944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -9, -2] [1, -6, 13, -12, 4] n

end

end A027982.P13504530027505946944

namespace A027982

/-- `ogf((1+4x-9x^2-2x^3)/(1-6x+13x^2-12x^3+4x^4))` -/
def P13504530027505946944.Spec : Prop :=
  ∀ n, P13504530027505946944.a n = A027982 n

/-- Found by the tactic `generating_function`. -/
theorem P13504530027505946944.correct : P13504530027505946944.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027982, Nat.add_sub_cancel, A027982.P13504530027505946944.a, A027982.P15404522321963010124.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A027982

/-! ## A027982.P8423340957486787455

`6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=10, a(2)=38, a(3)=108`
-/

namespace A027982.P8423340957486787455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10, 38, 108] fun n a =>
  6 * a (n - 1) - 13 * a (n - 2) + 12 * a (n - 3) - 4 * a (n - 4)

end

end A027982.P8423340957486787455

namespace A027982

/-- `6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` -/
def P8423340957486787455.Spec : Prop :=
  ∀ n, P8423340957486787455.a n = A027982 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8423340957486787455.correct : P8423340957486787455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A027982, Nat.add_sub_cancel, A027982.P8423340957486787455.a, A027982.P15404522321963010124.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A027982, Nat.add_sub_cancel, A027982.P8423340957486787455.a, A027982.P15404522321963010124.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A027982

/-! ## A027982.P12556168466821883678

`2*(A132074(n)+a(n-1))` with `a(0)=1`
-/

namespace A027982.P12556168466821883678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (A132074 n + a (n - 1))

end

end A027982.P12556168466821883678

namespace A027982

/-- `2*(A132074(n)+a(n-1))` -/
def P12556168466821883678.Spec : Prop :=
  ∀ n, P12556168466821883678.a n = A027982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12556168466821883678.correct : P12556168466821883678.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027982] [A027982.P12556168466821883678.a, A027982.P15404522321963010124.a] [A132074, A132074.P9196204890536684823.a]

end A027982

/-! ## A027982.P4846955121082297173

`2*(A061761(n)+a(n-1)+n)` with `a(0)=1`
-/

namespace A027982.P4846955121082297173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (A061761 n + a (n - 1) + (n : ℤ))

end

end A027982.P4846955121082297173

namespace A027982

/-- `2*(A061761(n)+a(n-1)+n)` -/
def P4846955121082297173.Spec : Prop :=
  ∀ n, P4846955121082297173.a n = A027982 n

/-- Found by the tactic `recursion_induction_references`. -/
theorem P4846955121082297173.correct : P4846955121082297173.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A027982, Nat.add_sub_cancel, A027982.P4846955121082297173.a, A027982.P15404522321963010124.a, A061761, A061761.P16955976905781525061.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A027982, Nat.add_sub_cancel, A027982.P4846955121082297173.a, A027982.P15404522321963010124.a, A061761, A061761.P16955976905781525061.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A027982

/-! ## A027982.P14512451575368317785

`∑[A134401(n)+A100206(n)]`
-/

namespace A027982.P14512451575368317785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134401 n + A100206 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027982.P14512451575368317785

namespace A027982

/-- `∑[A134401(n)+A100206(n)]` -/
def P14512451575368317785.Spec : Prop :=
  ∀ n, P14512451575368317785.a n = A027982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14512451575368317785.correct : P14512451575368317785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027982] [A027982.P14512451575368317785.f1, A027982.P14512451575368317785.a, A027982.P15404522321963010124.a] [A100206, A100206.P14311148647834747884.a, A134401, A134401.P5250710606957478691.a]

end A027982

/-!
# A027984: a(n) = Sum_{k=0..n} T(n, k)*T(n, n+k), T given by A027960.

The programs for A027984, the canonical program `A027984.P5369791894561256248` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027984 has offset 0).

The definition of A027984 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027984.P5369791894561256248

`(5*A000045(2*n+2)+A000032(2*n+1)-A000032(n+3))/2`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027984

/-- `(5*A000045(2*n+2)+A000032(2*n+1)-A000032(n+3))/2` -/
def P5369791894561256248.Spec : Prop :=
  ∀ n, P5369791894561256248.a n = (A027984 n : ℚ)

end A027984

/-! ## A027984.P2506308571492322969

`ogf((1+2x-x^2-2x^3)/(1-4x+3x^2+2x^3-x^4))`
-/

namespace A027984.P2506308571492322969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1, -2] [1, -4, 3, 2, -1] n

end

end A027984.P2506308571492322969

namespace A027984

/-- `ogf((1+2x-x^2-2x^3)/(1-4x+3x^2+2x^3-x^4))` -/
def P2506308571492322969.Spec : Prop :=
  ∀ n, P2506308571492322969.a n = A027984 n

end A027984

/-! ## A027984.P10042172055875683685

`4*a(n-1)-3*a(n-2)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=6, a(2)=20, a(3)=58`
-/

namespace A027984.P10042172055875683685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 20, 58] fun n a =>
  4 * a (n - 1) - 3 * a (n - 2) - 2 * a (n - 3) + a (n - 4)

end

end A027984.P10042172055875683685

namespace A027984

/-- `4*a(n-1)-3*a(n-2)-2*a(n-3)+a(n-4)` -/
def P10042172055875683685.Spec : Prop :=
  ∀ n, P10042172055875683685.a n = A027984 n

end A027984

/-! ## A027984.P10673789373993236294

`A002878(n+1)-(A049680(n)+A000032(n+1))`
-/

namespace A027984.P10673789373993236294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002878 (n + 1) - (A049680 n + A000032 (n + 1))

end

end A027984.P10673789373993236294

namespace A027984

/-- `A002878(n+1)-(A049680(n)+A000032(n+1))` -/
def P10673789373993236294.Spec : Prop :=
  ∀ n, P10673789373993236294.a n = A027984 n

end A027984

/-! ## A027984.P13253292857697864195

`A002878(n+1)-(A049680(n)+A000204(n+1))`
-/

namespace A027984.P13253292857697864195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002878 (n + 1) - (A049680 n + A000204 (n + 1))

end

end A027984.P13253292857697864195

namespace A027984

/-- `A002878(n+1)-(A049680(n)+A000204(n+1))` -/
def P13253292857697864195.Spec : Prop :=
  ∀ n, P13253292857697864195.a n = A027984 n

end A027984

/-! ## A027984.P8386302030127169035

`A027994(n+2)-(A005207(n+3)+A001519(n))`
-/

namespace A027984.P8386302030127169035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027994 (n + 2) - (A005207 (n + 3) + A001519 n)

end

end A027984.P8386302030127169035

namespace A027984

/-- `A027994(n+2)-(A005207(n+3)+A001519(n))` -/
def P8386302030127169035.Spec : Prop :=
  ∀ n, P8386302030127169035.a n = A027984 n

end A027984

/-! ## A027984.P12578071245417370710

`Δ[A210678(2*n)-A066067(2*(n+1))]`
-/

namespace A027984.P12578071245417370710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210678 (2 * n) - A066067 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027984.P12578071245417370710

namespace A027984

/-- `Δ[A210678(2*n)-A066067(2*(n+1))]` -/
def P12578071245417370710.Spec : Prop :=
  ∀ n, P12578071245417370710.a n = A027984 n

end A027984

/-!
# A027988: Greatest number in row n of array T given by A027926.

The programs for A027988, there is no canonical definition to state claims against.
-/

/-! ## A027988.P9449708992084193925

`A096601(n²+n+1)`
-/

namespace A027988.P9449708992084193925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096601 (n ^ 2 + (n + 1))

end

end A027988.P9449708992084193925

/-! ## A027988.P13299722848001110012

`A103128(A149120(n))`
-/

namespace A027988.P13299722848001110012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103128 (A149120 n).toNat

end

end A027988.P13299722848001110012

/-! ## A027988.P5227270917687266656

`A216256(A047022(n))`
-/

namespace A027988.P5227270917687266656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216256 (A047022 n).toNat

end

end A027988.P5227270917687266656

/-! ## A027988.P14608476322769304125

`A227568(A120901(n))`
-/

namespace A027988.P14608476322769304125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227568 (A120901 n).toNat

end

end A027988.P14608476322769304125

/-!
# A027989: a(n) = self-convolution of row n of array T given by A027926.

The programs for A027989, the canonical program `A027989.P2476009227426594195` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027989 has offset 0).

The definition of A027989 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027989.P3430097982485632818

`ogf((1-3x+3x^2)/(1-6x+11x^2-6x^3+x^4))`
-/

namespace A027989.P3430097982485632818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 3] [1, -6, 11, -6, 1] n

end

end A027989.P3430097982485632818

namespace A027989

/-- `ogf((1-3x+3x^2)/(1-6x+11x^2-6x^3+x^4))` -/
def P3430097982485632818.Spec : Prop :=
  ∀ n, P3430097982485632818.a n = A027989 n

/-- Found by the tactic `generating_function`. -/
theorem P3430097982485632818.correct : P3430097982485632818.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027989, Nat.add_sub_cancel, A027989.P3430097982485632818.a, A027989.P2476009227426594195.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A027989

/-! ## A027989.P2476009227426594195

`6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=10, a(3)=33`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027989

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` -/
def P2476009227426594195.Spec : Prop :=
  ∀ n, P2476009227426594195.a n = A027989 n

theorem P2476009227426594195.correct : P2476009227426594195.Spec := by
  intro n
  simp only [A027989]

end A027989

/-! ## A027989.P12679709498481422845

`((4*n+5)*A000045(2*n+1)-(2*n+1)*A000045(2*n))/5`
-/

namespace A027989.P12679709498481422845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * n + 5 : ℤ) * A000045 (2 * n + 1) - (2 * n + 1 : ℤ) * A000045 (2 * n) : ℚ) / 5

end

end A027989.P12679709498481422845

namespace A027989

/-- `((4*n+5)*A000045(2*n+1)-(2*n+1)*A000045(2*n))/5` -/
def P12679709498481422845.Spec : Prop :=
  ∀ n, P12679709498481422845.a n = (A027989 n : ℚ)

end A027989

/-! ## A027989.P5677319490447140834

`∑{#}[n, C(2*n-#, #)*(#+1)]`
-/

namespace A027989.P5677319490447140834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose ((2 * n : ℤ) - (k : ℤ)).toNat k * (k + 1)

end

end A027989.P5677319490447140834

namespace A027989

/-- `∑{#}[n, C(2*n-#, #)*(#+1)]` -/
def P5677319490447140834.Spec : Prop :=
  ∀ n, (P5677319490447140834.a n : ℤ) = A027989 n

end A027989

/-! ## A027989.P13508090037948700024

`A010049(Δ[n²])`
-/

namespace A027989.P13508090037948700024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010049 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A027989.P13508090037948700024

namespace A027989

/-- `A010049(Δ[n²])` -/
def P13508090037948700024.Spec : Prop :=
  ∀ n, P13508090037948700024.a n = A027989 n

end A027989

/-! ## A027989.P5305080537134902393

`∑[A208354(2*n)]`
-/

namespace A027989.P5305080537134902393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208354 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027989.P5305080537134902393

namespace A027989

/-- `∑[A208354(2*n)]` -/
def P5305080537134902393.Spec : Prop :=
  ∀ n, P5305080537134902393.a n = A027989 n

end A027989

/-! ## A027989.P3316662045276653042

`abs(Δ[A226432(Δ[n²])])`
-/

namespace A027989.P3316662045276653042
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226432 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A027989.P3316662045276653042

namespace A027989

/-- `abs(Δ[A226432(Δ[n²])])` -/
def P3316662045276653042.Spec : Prop :=
  ∀ n, P3316662045276653042.a n = A027989 n

end A027989

/-! ## A027989.P4737816484798533439

`record[A010049(n^(n%2))]`
-/

namespace A027989.P4737816484798533439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010049 (n ^ (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027989.P4737816484798533439

namespace A027989

/-- `record[A010049(n^(n%2))]` -/
def P4737816484798533439.Spec : Prop :=
  ∀ n, P4737816484798533439.a n = A027989 n

end A027989

/-! ## A027989.P12123076489381587023

`A117202(n)+A094864(n)`
-/

namespace A027989.P12123076489381587023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117202 n + A094864 n

end

end A027989.P12123076489381587023

namespace A027989

/-- `A117202(n)+A094864(n)` -/
def P12123076489381587023.Spec : Prop :=
  ∀ n, P12123076489381587023.a n = A027989 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12123076489381587023.correct : P12123076489381587023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027989] [A027989.P12123076489381587023.a, A027989.P2476009227426594195.a] [A094864, A094864.P4837053295833192980.a, A117202, A117202.P118908068388569557.a]

end A027989

/-! ## A027989.P14675561329373020820

`record[A010049(A006257(n+1))]`
-/

namespace A027989.P14675561329373020820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010049 (A006257 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027989.P14675561329373020820

namespace A027989

/-- `record[A010049(A006257(n+1))]` -/
def P14675561329373020820.Spec : Prop :=
  ∀ n, P14675561329373020820.a n = A027989 n

end A027989

/-! ## A027989.P3963490606394888763

`A116796(n+1)+A027941(n)`
-/

namespace A027989.P3963490606394888763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116796 (n + 1) + A027941 n

end

end A027989.P3963490606394888763

namespace A027989

/-- `A116796(n+1)+A027941(n)` -/
def P3963490606394888763.Spec : Prop :=
  ∀ n, P3963490606394888763.a n = A027989 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3963490606394888763.correct : P3963490606394888763.Spec := by
  sequence_tactic Tactics.window7_closers_references [A027989] [A027989.P3963490606394888763.a, A027989.P2476009227426594195.a] [A027941, A027941.P8226647174057246379.a, A116796, A116796.P6589379330823032507.a, A000045, A000045.P11838749114346432762.a]

end A027989

/-! ## A027989.P17186247507105898295

`A029907(2*n)+A001519(n)`
-/

namespace A027989.P17186247507105898295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029907 (2 * n) + A001519 n

end

end A027989.P17186247507105898295

namespace A027989

/-- `A029907(2*n)+A001519(n)` -/
def P17186247507105898295.Spec : Prop :=
  ∀ n, P17186247507105898295.a n = A027989 n

end A027989

/-! ## A027989.P3511180922010250861

`A122367(n)+A001629(2*n)`
-/

namespace A027989.P3511180922010250861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122367 n + A001629 (2 * n)

end

end A027989.P3511180922010250861

namespace A027989

/-- `A122367(n)+A001629(2*n)` -/
def P3511180922010250861.Spec : Prop :=
  ∀ n, P3511180922010250861.a n = A027989 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3511180922010250861.correct : P3511180922010250861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027989] [A027989.P3511180922010250861.a, A027989.P2476009227426594195.a] [A001629, A001629.P5625967319348901745.a, A122367, A122367.P7867433205098725434.a]

end A027989

/-! ## A027989.P13791038341152151603

`A094864(n)+n*A001519(n)`
-/

namespace A027989.P13791038341152151603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094864 n + (n : ℤ) * A001519 n

end

end A027989.P13791038341152151603

namespace A027989

/-- `A094864(n)+n*A001519(n)` -/
def P13791038341152151603.Spec : Prop :=
  ∀ n, P13791038341152151603.a n = A027989 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13791038341152151603.correct : P13791038341152151603.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027989] [A027989.P13791038341152151603.a, A027989.P2476009227426594195.a] [A001519, A001519.P3024448327137573148.a, A094864, A094864.P4837053295833192980.a]

end A027989

/-! ## A027989.P15656461508434296468

`A001629(2*n)+A001519(n+1)`
-/

namespace A027989.P15656461508434296468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001629 (2 * n) + A001519 (n + 1)

end

end A027989.P15656461508434296468

namespace A027989

/-- `A001629(2*n)+A001519(n+1)` -/
def P15656461508434296468.Spec : Prop :=
  ∀ n, P15656461508434296468.a n = A027989 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15656461508434296468.correct : P15656461508434296468.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027989] [A027989.P15656461508434296468.a, A027989.P2476009227426594195.a] [A001519, A001519.P3024448327137573148.a, A001629, A001629.P5625967319348901745.a]

end A027989

/-! ## A027989.P3616742480014754718

`A010049(2*n)+A006367(2*n)`
-/

namespace A027989.P3616742480014754718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010049 (2 * n) + A006367 (2 * n)

end

end A027989.P3616742480014754718

namespace A027989

/-- `A010049(2*n)+A006367(2*n)` -/
def P3616742480014754718.Spec : Prop :=
  ∀ n, P3616742480014754718.a n = A027989 n

end A027989

/-! ## A027989.P9806508295662469413

`A127968(2*n)+A001629(2*n)`
-/

namespace A027989.P9806508295662469413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127968 (2 * n) + A001629 (2 * n)

end

end A027989.P9806508295662469413

namespace A027989

/-- `A127968(2*n)+A001629(2*n)` -/
def P9806508295662469413.Spec : Prop :=
  ∀ n, P9806508295662469413.a n = A027989 n

end A027989

/-! ## A027989.P3202837057742708053

`A212804(2*n)+A029907(2*n)`
-/

namespace A027989.P3202837057742708053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (2 * n) + A029907 (2 * n)

end

end A027989.P3202837057742708053

namespace A027989

/-- `A212804(2*n)+A029907(2*n)` -/
def P3202837057742708053.Spec : Prop :=
  ∀ n, P3202837057742708053.a n = A027989 n

end A027989

/-! ## A027989.P14901194253520787566

`A001629(2*n)+A000045(Δ[n²])`
-/

namespace A027989.P14901194253520787566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001629 (2 * n) + A000045 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A027989.P14901194253520787566

namespace A027989

/-- `A001629(2*n)+A000045(Δ[n²])` -/
def P14901194253520787566.Spec : Prop :=
  ∀ n, P14901194253520787566.a n = A027989 n

end A027989

/-! ## A027989.P8080145632634978632

`A029907(2*n+1)-A010049(2*n)`
-/

namespace A027989.P8080145632634978632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029907 (2 * n + 1) - A010049 (2 * n)

end

end A027989.P8080145632634978632

namespace A027989

/-- `A029907(2*n+1)-A010049(2*n)` -/
def P8080145632634978632.Spec : Prop :=
  ∀ n, P8080145632634978632.a n = A027989 n

end A027989

/-!
# A027990: Sum{T(n,k)*T(n,2n-k)}, 0<=k<=n, T given by A027926.

The programs for A027990, the canonical program `A027990.P6935938659145050057` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027990 has offset 0).

The definition of A027990 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 236 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A027990.P6935938659145050057

`∑[A094864(n)]-A001654(n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027990

/-- `∑[A094864(n)]-A001654(n)` -/
def P6935938659145050057.Spec : Prop :=
  ∀ n, P6935938659145050057.a n = A027990 n

theorem P6935938659145050057.correct : P6935938659145050057.Spec := by
  intro n
  simp only [A027990]

end A027990

/-! ## A027990.P14282911537144043125

`∑[A094864(n)-A007598(n)]`
-/

namespace A027990.P14282911537144043125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094864 n - A007598 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027990.P14282911537144043125

namespace A027990

/-- `∑[A094864(n)-A007598(n)]` -/
def P14282911537144043125.Spec : Prop :=
  ∀ n, P14282911537144043125.a n = A027990 n

end A027990

/-! ## A027990.P819201034326872898

`A059502(n+1)-A001654(n)`
-/

namespace A027990.P819201034326872898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059502 (n + 1) - A001654 n

end

end A027990.P819201034326872898

namespace A027990

/-- `A059502(n+1)-A001654(n)` -/
def P819201034326872898.Spec : Prop :=
  ∀ n, P819201034326872898.a n = A027990 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P819201034326872898.correct : P819201034326872898.Spec := by
  sequence_tactic Tactics.window7_closers_references [A027990] [A027990.P819201034326872898.a, A027990.P6935938659145050057.f1, A027990.P6935938659145050057.a] [A001654, A001654.P2587154079132953885.a, A059502, A059502.P10283954321853873557.a, A094864, A094864.P4837053295833192980.a]

end A027990

/-! ## A027990.P8797090721464796732

`∑[A094864(n)-A000045(n)²]`
-/

namespace A027990.P8797090721464796732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094864 n - A000045 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027990.P8797090721464796732

namespace A027990

/-- `∑[A094864(n)-A000045(n)²]` -/
def P8797090721464796732.Spec : Prop :=
  ∀ n, P8797090721464796732.a n = A027990 n

end A027990

/-! ## A027990.P8961565312142750892

`A059505(n+1)-A293411(2*n)`
-/

namespace A027990.P8961565312142750892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059505 (n + 1) - A293411 (2 * n)

end

end A027990.P8961565312142750892

namespace A027990

/-- `A059505(n+1)-A293411(2*n)` -/
def P8961565312142750892.Spec : Prop :=
  ∀ n, P8961565312142750892.a n = A027990 n

end A027990

/-! ## A027990.P7719733962333730823

`A059502(n+1)-A000045(n+1)*A000045(n)`
-/

namespace A027990.P7719733962333730823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059502 (n + 1) - A000045 (n + 1) * A000045 n

end

end A027990.P7719733962333730823

namespace A027990

/-- `A059502(n+1)-A000045(n+1)*A000045(n)` -/
def P7719733962333730823.Spec : Prop :=
  ∀ n, P7719733962333730823.a n = A027990 n

end A027990

/-! ## A027990.P1847764252077621344

`A027991(n+1)-A129722(2*n)`
-/

namespace A027990.P1847764252077621344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027991 (n + 1) - A129722 (2 * n)

end

end A027990.P1847764252077621344

namespace A027990

/-- `A027991(n+1)-A129722(2*n)` -/
def P1847764252077621344.Spec : Prop :=
  ∀ n, P1847764252077621344.a n = A027990 n

end A027990

/-! ## A027990.P6305053307751080870

`A024458(2*n+1)-A129720(2*n)`
-/

namespace A027990.P6305053307751080870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024458 (2 * n + 1) - A129720 (2 * n)

end

end A027990.P6305053307751080870

namespace A027990

/-- `A024458(2*n+1)-A129720(2*n)` -/
def P6305053307751080870.Spec : Prop :=
  ∀ n, P6305053307751080870.a n = A027990 n

end A027990

/-! ## A027990.P14199164192875378835

`A024458(2*n+1)-A129722(2*n)`
-/

namespace A027990.P14199164192875378835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024458 (2 * n + 1) - A129722 (2 * n)

end

end A027990.P14199164192875378835

namespace A027990

/-- `A024458(2*n+1)-A129722(2*n)` -/
def P14199164192875378835.Spec : Prop :=
  ∀ n, P14199164192875378835.a n = A027990 n

end A027990

/-! ## A027990.P5800901891654919908

`(A010049(2*n+1)+A007598(n+1))/2`
-/

namespace A027990.P5800901891654919908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010049 (2 * n + 1) + A007598 (n + 1) : ℚ) / 2

end

end A027990.P5800901891654919908

namespace A027990

/-- `(A010049(2*n+1)+A007598(n+1))/2` -/
def P5800901891654919908.Spec : Prop :=
  ∀ n, P5800901891654919908.a n = (A027990 n : ℚ)

end A027990

/-! ## A027990.P17419655336364796360

`A024458(2*n+1)-A001629(2*n+1)/2`
-/

namespace A027990.P17419655336364796360
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024458 (2 * n + 1) : ℚ) - (A001629 (2 * n + 1) : ℚ) / 2

end

end A027990.P17419655336364796360

namespace A027990

/-- `A024458(2*n+1)-A001629(2*n+1)/2` -/
def P17419655336364796360.Spec : Prop :=
  ∀ n, P17419655336364796360.a n = (A027990 n : ℚ)

end A027990

/-! ## A027990.P269827249128038763

`A129722(2*n+1)+A001654(n+1)-A129722(2*n)`
-/

namespace A027990.P269827249128038763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129722 (2 * n + 1) + (A001654 (n + 1) - A129722 (2 * n))

end

end A027990.P269827249128038763

namespace A027990

/-- `A129722(2*n+1)+A001654(n+1)-A129722(2*n)` -/
def P269827249128038763.Spec : Prop :=
  ∀ n, P269827249128038763.a n = A027990 n

end A027990

/-! ## A027990.P17181495311673025093

`A027991(n+1)+A054444(n)-A001871(n)`
-/

namespace A027990.P17181495311673025093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027991 (n + 1) + (A054444 n - A001871 n)

end

end A027990.P17181495311673025093

namespace A027990

/-- `A027991(n+1)+A054444(n)-A001871(n)` -/
def P17181495311673025093.Spec : Prop :=
  ∀ n, P17181495311673025093.a n = A027990 n

end A027990

/-! ## A027990.P4026774012873983556

`A027991(n+1)+A030267(n+1)-A001870(n)`
-/

namespace A027990.P4026774012873983556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027991 (n + 1) + (A030267 (n + 1) - A001870 n)

end

end A027990.P4026774012873983556

namespace A027990

/-- `A027991(n+1)+A030267(n+1)-A001870(n)` -/
def P4026774012873983556.Spec : Prop :=
  ∀ n, P4026774012873983556.a n = A027990 n

end A027990

/-!
# A027991: a(n) = Sum{T(n,k)*T(n,2n-k)}, 0<=k<=n-1, T given by A027926.

The programs for A027991, the canonical program `A027991.P9792251722885149829` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027991 has offset 1).

The definition of A027991 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027991.P9792251722885149829

`ogf((1-2x+2x^2)/(1-5x+5x^2+5x^3-5x^4+x^5))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027991

/-- `ogf((1-2x+2x^2)/(1-5x+5x^2+5x^3-5x^4+x^5))` -/
def P9792251722885149829.Spec : Prop :=
  ∀ n, P9792251722885149829.a n = A027991 (n + 1)

theorem P9792251722885149829.correct : P9792251722885149829.Spec := by
  intro n
  simp only [A027991, Nat.add_sub_cancel]

end A027991

/-! ## A027991.P16197428245839953603

`A024458(Δ[n²])`
-/

namespace A027991.P16197428245839953603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024458 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A027991.P16197428245839953603

namespace A027991

/-- `A024458(Δ[n²])` -/
def P16197428245839953603.Spec : Prop :=
  ∀ n, P16197428245839953603.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P12941163881389926746

`(n+1)*(A000045(2*n+1)-a(n-1)/(n+1))` with `a(0)=1`
-/

namespace A027991.P12941163881389926746
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℚ) * ((A000045 (2 * n + 1) : ℚ) - a (n - 1) / (n + 1 : ℚ))

end

end A027991.P12941163881389926746

namespace A027991

/-- `(n+1)*(A000045(2*n+1)-a(n-1)/(n+1))` -/
def P12941163881389926746.Spec : Prop :=
  ∀ n, P12941163881389926746.a n = (A027991 (n + 1) : ℚ)

end A027991

/-! ## A027991.P5048975300542147764

`A030267(n+1)-A001654(n)`
-/

namespace A027991.P5048975300542147764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030267 (n + 1) - A001654 n

end

end A027991.P5048975300542147764

namespace A027991

/-- `A030267(n+1)-A001654(n)` -/
def P5048975300542147764.Spec : Prop :=
  ∀ n, P5048975300542147764.a n = A027991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5048975300542147764.correct : P5048975300542147764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027991] [A027991.P5048975300542147764.a, A027991.P9792251722885149829.a] [A001654, A001654.P2587154079132953885.a, A030267, A030267.P5738118166235282641.a]

end A027991

/-! ## A027991.P9963939483107532886

`A129722(2*n+1)+A001654(n+1)`
-/

namespace A027991.P9963939483107532886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129722 (2 * n + 1) + A001654 (n + 1)

end

end A027991.P9963939483107532886

namespace A027991

/-- `A129722(2*n+1)+A001654(n+1)` -/
def P9963939483107532886.Spec : Prop :=
  ∀ n, P9963939483107532886.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P8567061125070871104

`∑[A134512(2*n)-A212804(n+1)²]`
-/

namespace A027991.P8567061125070871104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134512 (2 * n) - A212804 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027991.P8567061125070871104

namespace A027991

/-- `∑[A134512(2*n)-A212804(n+1)²]` -/
def P8567061125070871104.Spec : Prop :=
  ∀ n, P8567061125070871104.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P6280062221911254159

`A030267(n+1)-A000045(n+1)*A000045(n)`
-/

namespace A027991.P6280062221911254159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030267 (n + 1) - A000045 (n + 1) * A000045 n

end

end A027991.P6280062221911254159

namespace A027991

/-- `A030267(n+1)-A000045(n+1)*A000045(n)` -/
def P6280062221911254159.Spec : Prop :=
  ∀ n, P6280062221911254159.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P18394553810626848308

`round(A001870(n)/ϕ)`
-/

namespace A027991.P18394553810626848308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A001870 n : ℝ) / Real.goldenRatio)

end

end A027991.P18394553810626848308

namespace A027991

/-- `round(A001870(n)/ϕ)` -/
def P18394553810626848308.Spec : Prop :=
  ∀ n, P18394553810626848308.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P18157058247439610508

`A117202(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A027991.P18157058247439610508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A117202 (n + 1) - a (n - 1)

end

end A027991.P18157058247439610508

namespace A027991

/-- `A117202(n+1)-a(n-1)` -/
def P18157058247439610508.Spec : Prop :=
  ∀ n, P18157058247439610508.a n = A027991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18157058247439610508.correct : P18157058247439610508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027991] [A027991.P18157058247439610508.a, A027991.P9792251722885149829.a] [A117202, A117202.P118908068388569557.a]

end A027991

/-! ## A027991.P5370703394325597373

`A128620(2*n)-a(n-1)` with `a(0)=1`
-/

namespace A027991.P5370703394325597373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A128620 (2 * n) - a (n - 1)

end

end A027991.P5370703394325597373

namespace A027991

/-- `A128620(2*n)-a(n-1)` -/
def P5370703394325597373.Spec : Prop :=
  ∀ n, P5370703394325597373.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P6065090548771432026

`(n+1)*A000045(Δ[n²])-a(n-1)` with `a(0)=1`
-/

namespace A027991.P6065090548771432026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) * A000045 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - a (n - 1)

end

end A027991.P6065090548771432026

namespace A027991

/-- `(n+1)*A000045(Δ[n²])-a(n-1)` -/
def P6065090548771432026.Spec : Prop :=
  ∀ n, P6065090548771432026.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P16536891519589747372

`(n+1)*Δ[A000045(2*n)]-a(n-1)` with `a(0)=1`
-/

namespace A027991.P16536891519589747372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n) - a (n - 1)

end

end A027991.P16536891519589747372

namespace A027991

/-- `(n+1)*Δ[A000045(2*n)]-a(n-1)` -/
def P16536891519589747372.Spec : Prop :=
  ∀ n, P16536891519589747372.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P5599600989935945868

`floor((n+1)*A000045(2*n+1)-a(n-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A027991.P5599600989935945868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) * A000045 (2 * n + 1) - a (n - 1)

end

end A027991.P5599600989935945868

namespace A027991

/-- `floor((n+1)*A000045(2*n+1)-a(n-1))` -/
def P5599600989935945868.Spec : Prop :=
  ∀ n, P5599600989935945868.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P9435986538217837289

`A025082(2*n+1)-A024458(2*(n+1))`
-/

namespace A027991.P9435986538217837289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025082 (2 * n + 1) - A024458 (2 * (n + 1))

end

end A027991.P9435986538217837289

namespace A027991

/-- `A025082(2*n+1)-A024458(2*(n+1))` -/
def P9435986538217837289.Spec : Prop :=
  ∀ n, P9435986538217837289.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P12819978683188858313

`A025078(2*(n+1))-A025078(2*n+1)`
-/

namespace A027991.P12819978683188858313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025078 (2 * (n + 1)) - A025078 (2 * n + 1)

end

end A027991.P12819978683188858313

namespace A027991

/-- `A025078(2*(n+1))-A025078(2*n+1)` -/
def P12819978683188858313.Spec : Prop :=
  ∀ n, P12819978683188858313.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P10572520926023138249

`A025079(2*n+1)-A025082(2*n+1)`
-/

namespace A027991.P10572520926023138249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025079 (2 * n + 1) - A025082 (2 * n + 1)

end

end A027991.P10572520926023138249

namespace A027991

/-- `A025079(2*n+1)-A025082(2*n+1)` -/
def P10572520926023138249.Spec : Prop :=
  ∀ n, P10572520926023138249.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P13477319011547906936

`2*A025082(2*n+1)-A025082(2*(n+1))`
-/

namespace A027991.P13477319011547906936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025082 (2 * n + 1) - A025082 (2 * (n + 1))

end

end A027991.P13477319011547906936

namespace A027991

/-- `2*A025082(2*n+1)-A025082(2*(n+1))` -/
def P13477319011547906936.Spec : Prop :=
  ∀ n, P13477319011547906936.a n = A027991 (n + 1)

end A027991

/-! ## A027991.P1713349871933606699

`1/5*((-1)^n+(n+1)*A000032(2*(n+1))+A000045(2*n+1))`
-/

namespace A027991.P1713349871933606699
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 5 * ((-1) ^ n + (n + 1 : ℤ) * A000032 (2 * (n + 1)) + A000045 (2 * n + 1) : ℚ)

end

end A027991.P1713349871933606699

namespace A027991

/-- `1/5*((-1)^n+(n+1)*A000032(2*(n+1))+A000045(2*n+1))` -/
def P1713349871933606699.Spec : Prop :=
  ∀ n, P1713349871933606699.a n = (A027991 (n + 1) : ℚ)

end A027991

/-!
# A027992: a(n) = 1*T(n,0) + 2*T(n,1) + ... + (2n+1)*T(n,2n), T given by A027926.

The programs for A027992, the canonical program `A027992.P7713747682354996554` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027992 has offset 0).

The definition of A027992 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027992.P7713747682354996554

`2^n*(3*n-1)+2`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027992

/-- `2^n*(3*n-1)+2` -/
def P7713747682354996554.Spec : Prop :=
  ∀ n, P7713747682354996554.a n = A027992 n

theorem P7713747682354996554.correct : P7713747682354996554.Spec := by
  intro n
  simp only [A027992]

end A027992

/-! ## A027992.P15498361630384110785

`ogf((1+x)/(1-5x+8x^2-4x^3))`
-/

namespace A027992.P15498361630384110785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -5, 8, -4] n

end

end A027992.P15498361630384110785

namespace A027992

/-- `ogf((1+x)/(1-5x+8x^2-4x^3))` -/
def P15498361630384110785.Spec : Prop :=
  ∀ n, P15498361630384110785.a n = A027992 n

/-- Found by the tactic `generating_function`. -/
theorem P15498361630384110785.correct : P15498361630384110785.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A027992, Nat.add_sub_cancel, A027992.P15498361630384110785.a, A027992.P7713747682354996554.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A027992

/-! ## A027992.P9153804283452141692

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=6, a(2)=22`
-/

namespace A027992.P9153804283452141692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 22] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A027992.P9153804283452141692

namespace A027992

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P9153804283452141692.Spec : Prop :=
  ∀ n, P9153804283452141692.a n = A027992 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9153804283452141692.correct : P9153804283452141692.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A027992, Nat.add_sub_cancel, A027992.P9153804283452141692.a, A027992.P7713747682354996554.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A027992, Nat.add_sub_cancel, A027992.P9153804283452141692.a, A027992.P7713747682354996554.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A027992

/-! ## A027992.P9130933744731303546

`∑[ogf((1+x)/(1-4x+4x^2))]`
-/

namespace A027992.P9130933744731303546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P9130933744731303546

namespace A027992

/-- `∑[ogf((1+x)/(1-4x+4x^2))]` -/
def P9130933744731303546.Spec : Prop :=
  ∀ n, P9130933744731303546.a n = A027992 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9130933744731303546.correct : P9130933744731303546.Spec := by
  sequence_tactic Tactics.keepers_merged [A027992] [A027992.P9130933744731303546.f1, A027992.P9130933744731303546.a, A027992.P7713747682354996554.a] []

end A027992

/-! ## A027992.P14759443912994107524

`∑[4*(a(n-1)-a(n-2))]` with `a(0)=1, a(1)=5`
-/

namespace A027992.P14759443912994107524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  4 * (f1 (n - 1) - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P14759443912994107524

namespace A027992

/-- `∑[4*(a(n-1)-a(n-2))]` -/
def P14759443912994107524.Spec : Prop :=
  ∀ n, P14759443912994107524.a n = A027992 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14759443912994107524.correct : P14759443912994107524.Spec := by
  sequence_tactic Tactics.keepers_merged [A027992] [A027992.P14759443912994107524.f1, A027992.P14759443912994107524.a, A027992.P7713747682354996554.a] []

end A027992

/-! ## A027992.P5652250474734838962

`∑[(3*n+2)*2^xor(-1, -n)]`
-/

namespace A027992.P5652250474734838962
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * n + 2 : ℚ) * (2 : ℚ) ^ (Int.xor (-1) (-(n : ℤ)) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P5652250474734838962

namespace A027992

/-- `∑[(3*n+2)*2^xor(-1, -n)]` -/
def P5652250474734838962.Spec : Prop :=
  ∀ n, P5652250474734838962.a n = (A027992 n : ℚ)

end A027992

/-! ## A027992.P10821193962506761713

`4*(a(n-1)-a(n-2))+2` with `a(0)=1, a(1)=6`
-/

namespace A027992.P10821193962506761713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  4 * (a (n - 1) - a (n - 2)) + 2

end

end A027992.P10821193962506761713

namespace A027992

/-- `4*(a(n-1)-a(n-2))+2` -/
def P10821193962506761713.Spec : Prop :=
  ∀ n, P10821193962506761713.a n = A027992 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10821193962506761713.correct : P10821193962506761713.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A027992, Nat.add_sub_cancel, A027992.P10821193962506761713.a, A027992.P7713747682354996554.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A027992, Nat.add_sub_cancel, A027992.P10821193962506761713.a, A027992.P7713747682354996554.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A027992

/-! ## A027992.P3298314337828633126

`2-4*(a(n-2)-a(n-1))` with `a(0)=1, a(1)=6`
-/

namespace A027992.P3298314337828633126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  2 - 4 * (a (n - 2) - a (n - 1))

end

end A027992.P3298314337828633126

namespace A027992

/-- `2-4*(a(n-2)-a(n-1))` -/
def P3298314337828633126.Spec : Prop :=
  ∀ n, P3298314337828633126.a n = A027992 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3298314337828633126.correct : P3298314337828633126.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A027992, Nat.add_sub_cancel, A027992.P3298314337828633126.a, A027992.P7713747682354996554.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A027992, Nat.add_sub_cancel, A027992.P3298314337828633126.a, A027992.P7713747682354996554.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A027992

/-! ## A027992.P13807508333807226199

`∑[∑[A339252(n)]]`
-/

namespace A027992.P13807508333807226199
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339252 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P13807508333807226199

namespace A027992

/-- `∑[∑[A339252(n)]]` -/
def P13807508333807226199.Spec : Prop :=
  ∀ n, P13807508333807226199.a n = A027992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13807508333807226199.correct : P13807508333807226199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027992] [A027992.P13807508333807226199.f2, A027992.P13807508333807226199.f1, A027992.P13807508333807226199.a, A027992.P7713747682354996554.a] [A339252, A339252.P11751569909095406909.a]

end A027992

/-! ## A027992.P3640655845089614330

`∑[A053220(n+1)]`
-/

namespace A027992.P3640655845089614330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053220 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P3640655845089614330

namespace A027992

/-- `∑[A053220(n+1)]` -/
def P3640655845089614330.Spec : Prop :=
  ∀ n, P3640655845089614330.a n = A027992 n

end A027992

/-! ## A027992.P14890282347963594745

`∑[abs(Δ[A048496(n)])]`
-/

namespace A027992.P14890282347963594745
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048496 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P14890282347963594745

namespace A027992

/-- `∑[abs(Δ[A048496(n)])]` -/
def P14890282347963594745.Spec : Prop :=
  ∀ n, P14890282347963594745.a n = A027992 n

end A027992

/-! ## A027992.P9489250897022908493

`∑[abs(Δ[A053565(n)])]`
-/

namespace A027992.P9489250897022908493
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053565 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P9489250897022908493

namespace A027992

/-- `∑[abs(Δ[A053565(n)])]` -/
def P9489250897022908493.Spec : Prop :=
  ∀ n, P9489250897022908493.a n = A027992 n

end A027992

/-! ## A027992.P5253164760244715293

`∑[∑[∑[A106472(n)]]]`
-/

namespace A027992.P5253164760244715293
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106472 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P5253164760244715293

namespace A027992

/-- `∑[∑[∑[A106472(n)]]]` -/
def P5253164760244715293.Spec : Prop :=
  ∀ n, P5253164760244715293.a n = A027992 n

end A027992

/-! ## A027992.P10957246699165527537

`∑[A203150(2*n+1)]`
-/

namespace A027992.P10957246699165527537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203150 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P10957246699165527537

namespace A027992

/-- `∑[A203150(2*n+1)]` -/
def P10957246699165527537.Spec : Prop :=
  ∀ n, P10957246699165527537.a n = A027992 n

end A027992

/-! ## A027992.P11485631423105661019

`∑[abs(Δ[A085750(n+1)])]`
-/

namespace A027992.P11485631423105661019
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085750 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P11485631423105661019

namespace A027992

/-- `∑[abs(Δ[A085750(n+1)])]` -/
def P11485631423105661019.Spec : Prop :=
  ∀ n, P11485631423105661019.a n = A027992 n

end A027992

/-! ## A027992.P15450916910870194777

`∑[(A288038(n+1)-1)/2]`
-/

namespace A027992.P15450916910870194777
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A288038 (n + 1) - 1 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P15450916910870194777

namespace A027992

/-- `∑[(A288038(n+1)-1)/2]` -/
def P15450916910870194777.Spec : Prop :=
  ∀ n, P15450916910870194777.a n = (A027992 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15450916910870194777.correct : P15450916910870194777.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027992] [A027992.P15450916910870194777.f1, A027992.P15450916910870194777.a, A027992.P7713747682354996554.a] [A288038, A288038.P16181383783703015949.a]

end A027992

/-! ## A027992.P1084902372341182562

`2*(A083329(n)+a(n-1))` with `a(0)=1`
-/

namespace A027992.P1084902372341182562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (A083329 n + a (n - 1))

end

end A027992.P1084902372341182562

namespace A027992

/-- `2*(A083329(n)+a(n-1))` -/
def P1084902372341182562.Spec : Prop :=
  ∀ n, P1084902372341182562.a n = A027992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1084902372341182562.correct : P1084902372341182562.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027992] [A027992.P1084902372341182562.a, A027992.P7713747682354996554.a] [A083329, A083329.P4694049377414067129.a]

end A027992

/-! ## A027992.P591737917966190330

`∑[(n+1+n/2)*A000079(n)]`
-/

namespace A027992.P591737917966190330
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) + (n : ℚ) / 2) * (A000079 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P591737917966190330

namespace A027992

/-- `∑[(n+1+n/2)*A000079(n)]` -/
def P591737917966190330.Spec : Prop :=
  ∀ n, P591737917966190330.a n = (A027992 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P591737917966190330.correct : P591737917966190330.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027992] [A027992.P591737917966190330.f1, A027992.P591737917966190330.a, A027992.P7713747682354996554.a] [A000079, A000079.P10855139691139572931.a]

end A027992

/-! ## A027992.P14424792246806584621

`∑[A036289(n)+A001792(n)]`
-/

namespace A027992.P14424792246806584621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n + A001792 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P14424792246806584621

namespace A027992

/-- `∑[A036289(n)+A001792(n)]` -/
def P14424792246806584621.Spec : Prop :=
  ∀ n, P14424792246806584621.a n = A027992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14424792246806584621.correct : P14424792246806584621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027992] [A027992.P14424792246806584621.f1, A027992.P14424792246806584621.a, A027992.P7713747682354996554.a] [A001792, A001792.P8277491211121309808.a, A036289, A036289.P13525419631139213940.a]

end A027992

/-! ## A027992.P3034652488201542730

`∑[A000225(n)+∑[A084858(n)]]`
-/

namespace A027992.P3034652488201542730
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084858 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027992.P3034652488201542730

namespace A027992

/-- `∑[A000225(n)+∑[A084858(n)]]` -/
def P3034652488201542730.Spec : Prop :=
  ∀ n, P3034652488201542730.a n = A027992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3034652488201542730.correct : P3034652488201542730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027992] [A027992.P3034652488201542730.f2, A027992.P3034652488201542730.f1, A027992.P3034652488201542730.a, A027992.P7713747682354996554.a] [A000225, A000225.P6535533121115206393.a, A084858, A084858.P6395500371567663106.a]

end A027992

/-!
# A027993: a(n) = 1*T(n,2n) + 2*T(n,2n-1) + ... + (2n+1)*T(n,0), T given by A027926.

The programs for A027993, the canonical program `A027993.P14239098711139684117` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027993 has offset 0).

The definition of A027993 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A027993.P14239098711139684117

`(n+5)*2^n-2*n-4`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A027993

/-- `(n+5)*2^n-2*n-4` -/
def P14239098711139684117.Spec : Prop :=
  ∀ n, P14239098711139684117.a n = A027993 n

theorem P14239098711139684117.correct : P14239098711139684117.Spec := by
  intro n
  simp only [A027993]

end A027993

/-! ## A027993.P12135162715534166582

`∑[∑[ogf((1-3x^2)/(1-4x+4x^2))]]`
-/

namespace A027993.P12135162715534166582
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3] [1, -4, 4] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027993.P12135162715534166582

namespace A027993

/-- `∑[∑[ogf((1-3x^2)/(1-4x+4x^2))]]` -/
def P12135162715534166582.Spec : Prop :=
  ∀ n, P12135162715534166582.a n = A027993 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12135162715534166582.correct : P12135162715534166582.Spec := by
  sequence_tactic Tactics.keepers_merged [A027993] [A027993.P12135162715534166582.f2, A027993.P12135162715534166582.f1, A027993.P12135162715534166582.a, A027993.P14239098711139684117.a] []

end A027993

/-! ## A027993.P10823092233257766969

`∑[4*(a(n-1)-a(n-2))-2]` with `a(0)=1, a(1)=5`
-/

namespace A027993.P10823092233257766969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  4 * (f1 (n - 1) - f1 (n - 2)) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027993.P10823092233257766969

namespace A027993

/-- `∑[4*(a(n-1)-a(n-2))-2]` -/
def P10823092233257766969.Spec : Prop :=
  ∀ n, P10823092233257766969.a n = A027993 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10823092233257766969.correct : P10823092233257766969.Spec := by
  sequence_tactic Tactics.keepers_merged [A027993] [A027993.P10823092233257766969.f1, A027993.P10823092233257766969.a, A027993.P14239098711139684117.a] []

end A027993

/-! ## A027993.P10330703090400133191

`∑[A047860(n)]`
-/

namespace A027993.P10330703090400133191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047860 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027993.P10330703090400133191

namespace A027993

/-- `∑[A047860(n)]` -/
def P10330703090400133191.Spec : Prop :=
  ∀ n, P10330703090400133191.a n = A027993 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10330703090400133191.correct : P10330703090400133191.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027993] [A027993.P10330703090400133191.f1, A027993.P10330703090400133191.a, A027993.P14239098711139684117.a] [A047860, A047860.P18247353731459343160.a]

end A027993

/-! ## A027993.P13440265349189169892

`∑[A115618(n)-3]`
-/

namespace A027993.P13440265349189169892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115618 n - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027993.P13440265349189169892

namespace A027993

/-- `∑[A115618(n)-3]` -/
def P13440265349189169892.Spec : Prop :=
  ∀ n, P13440265349189169892.a n = A027993 n

end A027993

/-! ## A027993.P5439564661868202513

`∑[A133546(n+1)+n]`
-/

namespace A027993.P5439564661868202513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133546 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027993.P5439564661868202513

namespace A027993

/-- `∑[A133546(n+1)+n]` -/
def P5439564661868202513.Spec : Prop :=
  ∀ n, P5439564661868202513.a n = A027993 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5439564661868202513.correct : P5439564661868202513.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027993] [A027993.P5439564661868202513.f1, A027993.P5439564661868202513.a, A027993.P14239098711139684117.a] [A133546, A133546.P17243961254430793136.a]

end A027993

/-! ## A027993.P12807611849370160307

`record[A045623(n)-2*n]`
-/

namespace A027993.P12807611849370160307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045623 n - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A027993.P12807611849370160307

namespace A027993

/-- `record[A045623(n)-2*n]` -/
def P12807611849370160307.Spec : Prop :=
  ∀ n, P12807611849370160307.a n = A027993 n

end A027993

/-! ## A027993.P15462207761768080713

`Δ[A338230(n+1)]`
-/

namespace A027993.P15462207761768080713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338230 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027993.P15462207761768080713

namespace A027993

/-- `Δ[A338230(n+1)]` -/
def P15462207761768080713.Spec : Prop :=
  ∀ n, P15462207761768080713.a n = A027993 n

end A027993

/-! ## A027993.P15189203745453449

`Δ[A053221(n+1)-(n+1)²]`
-/

namespace A027993.P15189203745453449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053221 (n + 1) - ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A027993.P15189203745453449

namespace A027993

/-- `Δ[A053221(n+1)-(n+1)²]` -/
def P15189203745453449.Spec : Prop :=
  ∀ n, P15189203745453449.a n = A027993 n

/-- Found by the tactic `unfold_references`. -/
theorem P15189203745453449.correct : P15189203745453449.Spec := by
  intro n
  simp only [A027993, Nat.add_sub_cancel, A027993.P15189203745453449.f1, A027993.P15189203745453449.a, A027993.P14239098711139684117.a, A053221, A053221.P850033419058403302.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A027993

/-!
# A027994: a(n) = (F(2n+3) - F(n))/2 where F() = Fibonacci numbers A000045.

The programs for A027994, the canonical program `A027994.P10202381450971588503` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A027994 has offset 0).

The definition of A027994 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000045(2*n+3)-A000045(n))/2` (program `A027994.P2505032975142280963`, by `A027994.P2505032975142280963.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A027994.P7634749779376455179

`ogf((1-2x+x^2)/(1-4x+3x^2+2x^3-x^4))`
-/

namespace A027994.P7634749779376455179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1] [1, -4, 3, 2, -1] n

end

end A027994.P7634749779376455179

namespace A027994

/-- `ogf((1-2x+x^2)/(1-4x+3x^2+2x^3-x^4))` -/
def P7634749779376455179.Spec : Prop :=
  ∀ n, P7634749779376455179.a n = A027994 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P7634749779376455179.correct : P7634749779376455179.Spec := by
  sequence_tactic Tactics.window7_closers_references [A027994] [A027994.P7634749779376455179.a, A027994.P10202381450971588503.a] [A000045, A000045.P11838749114346432762.a]

end A027994

/-! ## A027994.P5733272511815365859

`A059512(n+2)-A000045(n)`
-/

namespace A027994.P5733272511815365859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059512 (n + 2) - A000045 n

end

end A027994.P5733272511815365859

namespace A027994

/-- `A059512(n+2)-A000045(n)` -/
def P5733272511815365859.Spec : Prop :=
  ∀ n, P5733272511815365859.a n = A027994 n

end A027994

/-! ## A027994.P2505032975142280963

`(A000045(2*n+3)-A000045(n))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A027994.P2505032975142280963
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (2 * n + 3) - A000045 n : ℚ) / 2

end

end A027994.P2505032975142280963

namespace A027994

/-- `(A000045(2*n+3)-A000045(n))/2` -/
def P2505032975142280963.Spec : Prop :=
  ∀ n, P2505032975142280963.a n = (A027994 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2505032975142280963.correct : P2505032975142280963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027994] [A027994.P2505032975142280963.a, A027994.P10202381450971588503.a] [A000045, A000045.P11838749114346432762.a]

end A027994

/-! ## A027994.P12783682493791834347

`A088305(n)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A027994.P12783682493791834347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A088305 n + (a (n - 1) + a (n - 2))

end

end A027994.P12783682493791834347

namespace A027994

/-- `A088305(n)+a(n-1)+a(n-2)` -/
def P12783682493791834347.Spec : Prop :=
  ∀ n, P12783682493791834347.a n = A027994 n

end A027994

/-! ## A027994.P10202381450971588503

`A000045(2*n)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A027994

/-- `A000045(2*n)+a(n-1)+a(n-2)` -/
def P10202381450971588503.Spec : Prop :=
  ∀ n, P10202381450971588503.a n = A027994 n

theorem P10202381450971588503.correct : P10202381450971588503.Spec := by
  intro n
  simp only [A027994]

end A027994

/-! ## A027994.P17377716964551222716

`A122367(n)+A094292(n)`
-/

namespace A027994.P17377716964551222716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122367 n + A094292 n

end

end A027994.P17377716964551222716

namespace A027994

/-- `A122367(n)+A094292(n)` -/
def P17377716964551222716.Spec : Prop :=
  ∀ n, P17377716964551222716.a n = A027994 n

end A027994

/-! ## A027994.P14969388034902479082

`A094292(n)+A001519(n+1)`
-/

namespace A027994.P14969388034902479082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094292 n + A001519 (n + 1)

end

end A027994.P14969388034902479082

namespace A027994

/-- `A094292(n)+A001519(n+1)` -/
def P14969388034902479082.Spec : Prop :=
  ∀ n, P14969388034902479082.a n = A027994 n

end A027994

/-! ## A027994.P7213685718377992656

`A191797(n)+A001654(n+1)`
-/

namespace A027994.P7213685718377992656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191797 n + A001654 (n + 1)

end

end A027994.P7213685718377992656

namespace A027994

/-- `A191797(n)+A001654(n+1)` -/
def P7213685718377992656.Spec : Prop :=
  ∀ n, P7213685718377992656.a n = A027994 n

end A027994

/-! ## A027994.P17132532702600248978

`A127968(2*n)+A094292(n)`
-/

namespace A027994.P17132532702600248978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127968 (2 * n) + A094292 n

end

end A027994.P17132532702600248978

namespace A027994

/-- `A127968(2*n)+A094292(n)` -/
def P17132532702600248978.Spec : Prop :=
  ∀ n, P17132532702600248978.a n = A027994 n

end A027994

/-! ## A027994.P1273323331468570384

`A056014(n+1)+A051450(n+1)`
-/

namespace A027994.P1273323331468570384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056014 (n + 1) + A051450 (n + 1)

end

end A027994.P1273323331468570384

namespace A027994

/-- `A056014(n+1)+A051450(n+1)` -/
def P1273323331468570384.Spec : Prop :=
  ∀ n, P1273323331468570384.a n = A027994 n

end A027994

/-! ## A027994.P15583923210988019508

`A056014(n+2)+A000045(n+1)`
-/

namespace A027994.P15583923210988019508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056014 (n + 2) + A000045 (n + 1)

end

end A027994.P15583923210988019508

namespace A027994

/-- `A056014(n+2)+A000045(n+1)` -/
def P15583923210988019508.Spec : Prop :=
  ∀ n, P15583923210988019508.a n = A027994 n

end A027994

/-! ## A027994.P5103295853694775315

`A059512(n+2)-A212804(n+1)`
-/

namespace A027994.P5103295853694775315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059512 (n + 2) - A212804 (n + 1)

end

end A027994.P5103295853694775315

namespace A027994

/-- `A059512(n+2)-A212804(n+1)` -/
def P5103295853694775315.Spec : Prop :=
  ∀ n, P5103295853694775315.a n = A027994 n

end A027994

/-! ## A027994.P11064812298066289674

`A005207(n+2)-A000045(n+2)`
-/

namespace A027994.P11064812298066289674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005207 (n + 2) - A000045 (n + 2)

end

end A027994.P11064812298066289674

namespace A027994

/-- `A005207(n+2)-A000045(n+2)` -/
def P11064812298066289674.Spec : Prop :=
  ∀ n, P11064812298066289674.a n = A027994 n

end A027994

/-! ## A027994.P7234023965130451249

`A094292(n)+A000045(2*n+1)`
-/

namespace A027994.P7234023965130451249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094292 n + A000045 (2 * n + 1)

end

end A027994.P7234023965130451249

namespace A027994

/-- `A094292(n)+A000045(2*n+1)` -/
def P7234023965130451249.Spec : Prop :=
  ∀ n, P7234023965130451249.a n = A027994 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7234023965130451249.correct : P7234023965130451249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A027994] [A027994.P7234023965130451249.a, A027994.P10202381450971588503.a] [A000045, A000045.P11838749114346432762.a, A094292, A094292.P13575932326503500226.a]

end A027994

/-! ## A027994.P11083757260899366426

`A005207(n+2)-A212804(n+3)`
-/

namespace A027994.P11083757260899366426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005207 (n + 2) - A212804 (n + 3)

end

end A027994.P11083757260899366426

namespace A027994

/-- `A005207(n+2)-A212804(n+3)` -/
def P11083757260899366426.Spec : Prop :=
  ∀ n, P11083757260899366426.a n = A027994 n

end A027994

/-! ## A027994.P7421570278511476281

`A004695(2*n+3)-A004695(n)`
-/

namespace A027994.P7421570278511476281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 (2 * n + 3) - A004695 n

end

end A027994.P7421570278511476281

namespace A027994

/-- `A004695(2*n+3)-A004695(n)` -/
def P7421570278511476281.Spec : Prop :=
  ∀ n, P7421570278511476281.a n = A027994 n

end A027994

/-! ## A027994.P16791053609286180281

`A147997(2*n+3)-A147997(n)`
-/

namespace A027994.P16791053609286180281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147997 (2 * n + 3) - A147997 n

end

end A027994.P16791053609286180281

namespace A027994

/-- `A147997(2*n+3)-A147997(n)` -/
def P16791053609286180281.Spec : Prop :=
  ∀ n, P16791053609286180281.a n = A027994 n

end A027994

/-! ## A027994.P9268587210872123307

`A173173(2*n+3)-A173173(n)`
-/

namespace A027994.P9268587210872123307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173173 (2 * n + 3) - A173173 n

end

end A027994.P9268587210872123307

namespace A027994

/-- `A173173(2*n+3)-A173173(n)` -/
def P9268587210872123307.Spec : Prop :=
  ∀ n, P9268587210872123307.a n = A027994 n

end A027994

/-! ## A027994.P16459253230278858346

`A001654(n+1)+C(A000045(n), 2)`
-/

namespace A027994.P16459253230278858346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001654 (n + 1) + (Nat.choose (A000045 n).toNat 2 : ℤ)

end

end A027994.P16459253230278858346

namespace A027994

/-- `A001654(n+1)+C(A000045(n), 2)` -/
def P16459253230278858346.Spec : Prop :=
  ∀ n, P16459253230278858346.a n = A027994 n

end A027994

/-!
# A027995: a(n) = Sum_{k=0..2n-1} T(n,k)*T(n,k+1), T given by A027926.

The programs for A027995, there is no canonical definition to state claims against.
-/

/-! ## A027995.P8129015976308251754

`∑[A074829(∑[4*(n+1)])]`
-/

namespace A027995.P8129015976308251754
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074829 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027995.P8129015976308251754

/-! ## A027995.P8501089135489313000

`∑[record[A074829(A120097(1+n))]]`
-/

namespace A027995.P8501089135489313000
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074829 (A120097 (1 + n)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A027995.P8501089135489313000

/-! ## A027995.P4363531915649880958

`record[A074829(A120097(n+1))]+a(n-1)` with `a(0)=2`
-/

namespace A027995.P4363531915649880958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074829 (A120097 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + a (n - 1)

end

end A027995.P4363531915649880958

/-!
# A027996: a(n)=Sum{T(n,k)*T(n,k+2)}, 0<=k<=2n-2, T given by A027926.

The programs for A027996, there is no canonical definition to state claims against.
-/

/-! ## A027996.P1734331862833003716

`A136412(n+1)-A319848(A000670(n))`
-/

namespace A027996.P1734331862833003716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136412 (n + 1) - A319848 (A000670 n).toNat

end

end A027996.P1734331862833003716

/-!
# A027998: Expansion of Product_{m>=1} (1+q^m)^(m^2).

The programs for A027998, there is no canonical definition to state claims against.
-/

/-! ## A027998.P8980749863449801553

`A284992(∑[n+3])`
-/

namespace A027998.P8980749863449801553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284992 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A027998.P8980749863449801553

/-! ## A027998.P17249902713732159644

`A372511(A006809(n+1))`
-/

namespace A027998.P17249902713732159644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372511 (A006809 (n + 1)).toNat

end

end A027998.P17249902713732159644

/-!
# A027999: Expansion of Product(1+q^m)^(m(m-1)/2); m=1..inf.

The programs for A027999, there is no canonical definition to state claims against.
-/

/-! ## A027999.P7396913684588048159

`Δ[A050168(n)]-A039963(A000129(n+2))`
-/

namespace A027999.P7396913684588048159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050168 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A039963 (A000129 (n + 2)).toNat

end

end A027999.P7396913684588048159

/-! ## A027999.P9570641957557179595

`A076739(n)-A046810(A029889(n))`
-/

namespace A027999.P9570641957557179595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076739 n - A046810 (A029889 n).toNat

end

end A027999.P9570641957557179595

/-! ## A027999.P14750715924541177764

`A236627(A084519(n+1))+A124369(n)`
-/

namespace A027999.P14750715924541177764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236627 (A084519 (n + 1)).toNat + A124369 n

end

end A027999.P14750715924541177764

/-! ## A027999.P16251362588778068029

`A000196(A020888(n+1)*A263986(n))`
-/

namespace A027999.P16251362588778068029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A020888 (n + 1) * A263986 n).toNat

end

end A027999.P16251362588778068029

