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
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C052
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
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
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
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A001500: Number of stochastic matrices of integers: n X n arrays of nonnegative integers with all row and column sums equal to 3.

The programs for A001500, there is no canonical definition to state claims against.
-/

/-! ## A001500.P18196734636784539152

`A257493(∑[n+3]+n+3)`
-/

namespace A001500.P18196734636784539152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257493 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A001500.P18196734636784539152

/-!
# A001501: Number of n X n 0-1 matrices with all column and row sums equal to 3.

The programs for A001501, there is no canonical definition to state claims against.
-/

/-! ## A001501.P7248043737487000872

`A319574((C(n, floor(n/2))-a(n-1))²)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A001501.P7248043737487000872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A319574 (((Nat.choose n ⌊(n : ℚ) / 2⌋.toNat : ℤ) - a (n - 1)) ^ 2).toNat

end

end A001501.P7248043737487000872

/-! ## A001501.P6873153161837738374

`A000593(A070161(a(n-1)))` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1`
-/

namespace A001501.P6873153161837738374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 1] fun n a =>
  A000593 (A070161 (a (n - 1)).toNat).toNat

end

end A001501.P6873153161837738374

/-!
# A001504: a(n) = (3*n+1)*(3*n+2).

The programs for A001504, the canonical program `A001504.P13639601878872911563` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001504 has offset 0).

The definition of A001504 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(3*n+1)*(3*n+2)` (program `A001504.P13639601878872911563`, by `A001504.P13639601878872911563.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001504.P12109346221106006321

`18*n+a(n-1)` with `a(0)=2`
-/

namespace A001504.P12109346221106006321
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  18 * n + a (n - 1)

end

end A001504.P12109346221106006321

namespace A001504

/-- `18*n+a(n-1)` -/
def P12109346221106006321.Spec : Prop :=
  ∀ n, (P12109346221106006321.a n : ℤ) = A001504 n

/-- Found by the tactic `induction_first_order`. -/
theorem P12109346221106006321.correct : P12109346221106006321.Spec := by
  intro n
  induction n with
  | zero => simp [A001504, A001504.P12109346221106006321.a, A001504.P13639601878872911563.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A001504, Nat.add_sub_cancel, A001504.P12109346221106006321.a, A001504.P13639601878872911563.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A001504

/-! ## A001504.P15169618303937520318

`ogf((2+14x+2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A001504.P15169618303937520318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 14, 2] [1, -3, 3, -1] n

end

end A001504.P15169618303937520318

namespace A001504

/-- `ogf((2+14x+2x^2)/(1-3x+3x^2-x^3))` -/
def P15169618303937520318.Spec : Prop :=
  ∀ n, P15169618303937520318.a n = A001504 n

/-- Found by the tactic `generating_function`. -/
theorem P15169618303937520318.correct : P15169618303937520318.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001504, Nat.add_sub_cancel, A001504.P15169618303937520318.a, A001504.P13639601878872911563.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001504

/-! ## A001504.P13639601878872911563

`(3*n+1)*(3*n+2)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001504

/-- `(3*n+1)*(3*n+2)` -/
def P13639601878872911563.Spec : Prop :=
  ∀ n, (P13639601878872911563.a n : ℤ) = A001504 n

theorem P13639601878872911563.correct : P13639601878872911563.Spec := by
  intro n
  simp only [A001504]

end A001504

/-! ## A001504.P17130917655331145021

`A144410(n)/4`
-/

namespace A001504.P17130917655331145021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144410 n : ℚ) / 4

end

end A001504.P17130917655331145021

namespace A001504

/-- `A144410(n)/4` -/
def P17130917655331145021.Spec : Prop :=
  ∀ n, P17130917655331145021.a n = (A001504 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17130917655331145021.correct : P17130917655331145021.Spec := by
  intro n
  simp only [A001504, Nat.add_sub_cancel, A001504.P17130917655331145021.a, A001504.P13639601878872911563.a, A144410, A144410.P8365255097243004447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001504

/-! ## A001504.P3197214152877259414

`lcm(3, Δ[n^3])-1`
-/

namespace A001504.P3197214152877259414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 3 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℤ) - 1

end

end A001504.P3197214152877259414

namespace A001504

/-- `lcm(3, Δ[n^3])-1` -/
def P3197214152877259414.Spec : Prop :=
  ∀ n, P3197214152877259414.a n = A001504 n

end A001504

/-! ## A001504.P17163794022000239826

`xor(1, Δ[3*n^3])`
-/

namespace A001504.P17163794022000239826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A001504.P17163794022000239826

namespace A001504

/-- `xor(1, Δ[3*n^3])` -/
def P17163794022000239826.Spec : Prop :=
  ∀ n, P17163794022000239826.a n = A001504 n

end A001504

/-! ## A001504.P11657333154256677492

`filter[n²+n, gcd(3, #)]`
-/

namespace A001504.P11657333154256677492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.gcd 3 (f1 j) = 1) n)

end

end A001504.P11657333154256677492

namespace A001504

/-- `filter[n²+n, gcd(3, #)]` -/
def P11657333154256677492.Spec : Prop :=
  ∀ n, (P11657333154256677492.a n : ℤ) = A001504 n

end A001504

/-! ## A001504.P18008365991798738711

`∑[a(n-1)+18]` with `a(0)=2, a(1)=18`
-/

namespace A001504.P18008365991798738711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 18] fun n f1 =>
  f1 (n - 1) + 18

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001504.P18008365991798738711

namespace A001504

/-- `∑[a(n-1)+18]` -/
def P18008365991798738711.Spec : Prop :=
  ∀ n, (P18008365991798738711.a n : ℤ) = A001504 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18008365991798738711.correct : P18008365991798738711.Spec := by
  sequence_tactic Tactics.keepers_merged [A001504] [A001504.P18008365991798738711.f1, A001504.P18008365991798738711.a, A001504.P13639601878872911563.a] []

end A001504

/-! ## A001504.P3197373831691824137

`filter[n²+n, #²%3]`
-/

namespace A001504.P3197373831691824137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => f1 j ^ 2 % 3 = 1) n)

end

end A001504.P3197373831691824137

namespace A001504

/-- `filter[n²+n, #²%3]` -/
def P3197373831691824137.Spec : Prop :=
  ∀ n, (P3197373831691824137.a n : ℤ) = A001504 n

end A001504

/-! ## A001504.P16569733255474076283

`filter[n²+n, dr(#)-1]`
-/

namespace A001504.P16569733255474076283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (SequenceMachineLib.digitalRoot (f1 j : ℤ) : ℤ) - 1 = 1) n)

end

end A001504.P16569733255474076283

namespace A001504

/-- `filter[n²+n, dr(#)-1]` -/
def P16569733255474076283.Spec : Prop :=
  ∀ n, (P16569733255474076283.a n : ℤ) = A001504 n

end A001504

/-! ## A001504.P14757170057212735957

`filter[n²+n, dr(#/2)]`
-/

namespace A001504.P14757170057212735957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => SequenceMachineLib.digitalRoot (SequenceMachineLib.roundAway ((f1 j : ℚ) / 2)) = 1) n)

end

end A001504.P14757170057212735957

namespace A001504

/-- `filter[n²+n, dr(#/2)]` -/
def P14757170057212735957.Spec : Prop :=
  ∀ n, (P14757170057212735957.a n : ℤ) = A001504 n

end A001504

/-! ## A001504.P9443394707995994165

`xor(1, (6*n+3)²)/4`
-/

namespace A001504.P9443394707995994165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 ((6 * n + 3) ^ 2) : ℚ) / 4

end

end A001504.P9443394707995994165

namespace A001504

/-- `xor(1, (6*n+3)²)/4` -/
def P9443394707995994165.Spec : Prop :=
  ∀ n, P9443394707995994165.a n = (A001504 n : ℚ)

end A001504

/-! ## A001504.P9629345194653505056

`2-∑[a(n-1)-18]` with `a(0)=0`
-/

namespace A001504.P9629345194653505056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001504.P9629345194653505056

namespace A001504

/-- `2-∑[a(n-1)-18]` -/
def P9629345194653505056.Spec : Prop :=
  ∀ n, P9629345194653505056.a n = A001504 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9629345194653505056.correct : P9629345194653505056.Spec := by
  sequence_tactic Tactics.keepers_merged [A001504] [A001504.P9629345194653505056.f1, A001504.P9629345194653505056.a, A001504.P13639601878872911563.a] []

end A001504

/-! ## A001504.P2877745533034044221

`(∑[n]/tan(acot(36))+4)/2`
-/

namespace A001504.P2877745533034044221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / Real.tan (SequenceMachineLib.acot (36 : ℝ)) + 4) / 2

end

end A001504.P2877745533034044221

namespace A001504

/-- `(∑[n]/tan(acot(36))+4)/2` -/
def P2877745533034044221.Spec : Prop :=
  ∀ n, P2877745533034044221.a n = (A001504 n : ℝ)

end A001504

/-! ## A001504.P4845244833353461203

`A163758(n)+2`
-/

namespace A001504.P4845244833353461203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163758 n + 2

end

end A001504.P4845244833353461203

namespace A001504

/-- `A163758(n)+2` -/
def P4845244833353461203.Spec : Prop :=
  ∀ n, P4845244833353461203.a n = A001504 n

/-- Found by the tactic `unfold_references`. -/
theorem P4845244833353461203.correct : P4845244833353461203.Spec := by
  intro n
  simp only [A001504, Nat.add_sub_cancel, A001504.P4845244833353461203.a, A001504.P13639601878872911563.a, A163758, A163758.P16330388119460632135.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001504

/-! ## A001504.P2551440609370594852

`Δ[A117642(n)]-1`
-/

namespace A001504.P2551440609370594852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117642 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A001504.P2551440609370594852

namespace A001504

/-- `Δ[A117642(n)]-1` -/
def P2551440609370594852.Spec : Prop :=
  ∀ n, P2551440609370594852.a n = A001504 n

/-- Found by the tactic `unfold_references`. -/
theorem P2551440609370594852.correct : P2551440609370594852.Spec := by
  intro n
  simp only [A001504, Nat.add_sub_cancel, A001504.P2551440609370594852.f1, A001504.P2551440609370594852.a, A001504.P13639601878872911563.a, A117642, A117642.P2206942344561243653.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001504

/-! ## A001504.P9925579500102407333

`A069131(n+1)+1`
-/

namespace A001504.P9925579500102407333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069131 (n + 1) + 1

end

end A001504.P9925579500102407333

namespace A001504

/-- `A069131(n+1)+1` -/
def P9925579500102407333.Spec : Prop :=
  ∀ n, P9925579500102407333.a n = A001504 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9925579500102407333.correct : P9925579500102407333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001504] [A001504.P9925579500102407333.a, A001504.P13639601878872911563.a] [A069131, A069131.P15314971307123032816.a]

end A001504

/-! ## A001504.P16018900125134049105

`3*A003215(n)-1`
-/

namespace A001504.P16018900125134049105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A003215 n - 1

end

end A001504.P16018900125134049105

namespace A001504

/-- `3*A003215(n)-1` -/
def P16018900125134049105.Spec : Prop :=
  ∀ n, P16018900125134049105.a n = A001504 n

/-- Found by the tactic `unfold_references`. -/
theorem P16018900125134049105.correct : P16018900125134049105.Spec := by
  intro n
  simp only [A001504, Nat.add_sub_cancel, A001504.P16018900125134049105.a, A001504.P13639601878872911563.a, A003215, A003215.P5851317289441473820.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001504

/-! ## A001504.P9248851613649938150

`3*A028896(n)+2`
-/

namespace A001504.P9248851613649938150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A028896 n + 2

end

end A001504.P9248851613649938150

namespace A001504

/-- `3*A028896(n)+2` -/
def P9248851613649938150.Spec : Prop :=
  ∀ n, P9248851613649938150.a n = A001504 n

/-- Found by the tactic `unfold_references`. -/
theorem P9248851613649938150.correct : P9248851613649938150.Spec := by
  intro n
  simp only [A001504, Nat.add_sub_cancel, A001504.P9248851613649938150.a, A001504.P13639601878872911563.a, A028896, A028896.P3776891904721443318.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001504

/-! ## A001504.P2865497608092791144

`A162940(n)/2+2`
-/

namespace A001504.P2865497608092791144
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162940 n : ℚ) / 2 + 2

end

end A001504.P2865497608092791144

namespace A001504

/-- `A162940(n)/2+2` -/
def P2865497608092791144.Spec : Prop :=
  ∀ n, P2865497608092791144.a n = (A001504 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2865497608092791144.correct : P2865497608092791144.Spec := by
  intro n
  simp only [A001504, Nat.add_sub_cancel, A001504.P2865497608092791144.a, A001504.P13639601878872911563.a, A162940, A162940.P6076576400821307123.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001504

/-!
# A001505: a(n) = (4*n+1)*(4*n+2)*(4*n+3).

The programs for A001505, the canonical program `A001505.P11984204270577602329` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001505 has offset 0).

The definition of A001505 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(4*n+1)*(4*n+2)*(4*n+3)` (program `A001505.P11984204270577602329`, by `A001505.P11984204270577602329.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001505.P3086147151233682216

`ogf((6+186x+186x^2+6x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A001505.P3086147151233682216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 186, 186, 6] [1, -4, 6, -4, 1] n

end

end A001505.P3086147151233682216

namespace A001505

/-- `ogf((6+186x+186x^2+6x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P3086147151233682216.Spec : Prop :=
  ∀ n, P3086147151233682216.a n = A001505 n

/-- Found by the tactic `generating_function`. -/
theorem P3086147151233682216.correct : P3086147151233682216.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001505, Nat.add_sub_cancel, A001505.P3086147151233682216.a, A001505.P11984204270577602329.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001505

/-! ## A001505.P11984204270577602329

`(4*n+1)*(4*n+2)*(4*n+3)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001505

/-- `(4*n+1)*(4*n+2)*(4*n+3)` -/
def P11984204270577602329.Spec : Prop :=
  ∀ n, (P11984204270577602329.a n : ℤ) = A001505 n

theorem P11984204270577602329.correct : P11984204270577602329.Spec := by
  intro n
  simp only [A001505]

end A001505

/-! ## A001505.P16731830485602592230

`A054777(n+1)/A008586(n+1)`
-/

namespace A001505.P16731830485602592230
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054777 (n + 1) : ℚ) / (A008586 (n + 1) : ℚ)

end

end A001505.P16731830485602592230

namespace A001505

/-- `A054777(n+1)/A008586(n+1)` -/
def P16731830485602592230.Spec : Prop :=
  ∀ n, P16731830485602592230.a n = (A001505 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16731830485602592230.correct : P16731830485602592230.Spec := by
  intro n
  simp only [A001505, Nat.add_sub_cancel, A001505.P16731830485602592230.a, A001505.P11984204270577602329.a, A008586, A008586.P15642444062404201100.a, A054777, A054777.P991679116214926285.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001505

/-! ## A001505.P16796361372723781558

`6*C(3+4*n, 3)`
-/

namespace A001505.P16796361372723781558
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.choose (3 + 4 * n) 3

end

end A001505.P16796361372723781558

namespace A001505

/-- `6*C(3+4*n, 3)` -/
def P16796361372723781558.Spec : Prop :=
  ∀ n, (P16796361372723781558.a n : ℤ) = A001505 n

/-- Found by the tactic `unfold_references`. -/
theorem P16796361372723781558.correct : P16796361372723781558.Spec := by
  intro n
  simp only [A001505, Nat.add_sub_cancel, A001505.P16796361372723781558.a, A001505.P11984204270577602329.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001505

/-! ## A001505.P16389803972722812531

`lcm(4*n+2, (4*n+2)²-1)`
-/

namespace A001505.P16389803972722812531
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (4 * n + 2 : ℤ) (((4 * n + 2) ^ 2 : ℤ) - 1)

end

end A001505.P16389803972722812531

namespace A001505

/-- `lcm(4*n+2, (4*n+2)²-1)` -/
def P16389803972722812531.Spec : Prop :=
  ∀ n, (P16389803972722812531.a n : ℤ) = A001505 n

end A001505

/-! ## A001505.P9033361280272351401

`(n*or(6, 8*n)+1)*or(6, 8*n)`
-/

namespace A001505.P9033361280272351401
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n * Nat.lor 6 (8 * n) + 1) * Nat.lor 6 (8 * n)

end

end A001505.P9033361280272351401

namespace A001505

/-- `(n*or(6, 8*n)+1)*or(6, 8*n)` -/
def P9033361280272351401.Spec : Prop :=
  ∀ n, (P9033361280272351401.a n : ℤ) = A001505 n

end A001505

/-! ## A001505.P8897273048119765015

`∑[6*A010021(n)]`
-/

namespace A001505.P8897273048119765015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A010021 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001505.P8897273048119765015

namespace A001505

/-- `∑[6*A010021(n)]` -/
def P8897273048119765015.Spec : Prop :=
  ∀ n, P8897273048119765015.a n = A001505 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8897273048119765015.correct : P8897273048119765015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001505] [A001505.P8897273048119765015.f1, A001505.P8897273048119765015.a, A001505.P11984204270577602329.a] [A010021, A010021.P18321663100364544978.a, A008527, A008527.P465163722049944829.a]

end A001505

/-! ## A001505.P12833192565562203959

`A016827(n)-(4*n+2)`
-/

namespace A001505.P12833192565562203959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016827 n - (4 * n + 2 : ℤ)

end

end A001505.P12833192565562203959

namespace A001505

/-- `A016827(n)-(4*n+2)` -/
def P12833192565562203959.Spec : Prop :=
  ∀ n, P12833192565562203959.a n = A001505 n

/-- Found by the tactic `unfold_references`. -/
theorem P12833192565562203959.correct : P12833192565562203959.Spec := by
  intro n
  simp only [A001505, Nat.add_sub_cancel, A001505.P12833192565562203959.a, A001505.P11984204270577602329.a, A016827, A016827.P15145738709688113993.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001505

/-! ## A001505.P404300983841882702

`A193248(n+1)+A006221(n)`
-/

namespace A001505.P404300983841882702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193248 (n + 1) + A006221 n

end

end A001505.P404300983841882702

namespace A001505

/-- `A193248(n+1)+A006221(n)` -/
def P404300983841882702.Spec : Prop :=
  ∀ n, P404300983841882702.a n = A001505 n

/-- Found by the tactic `unfold_references`. -/
theorem P404300983841882702.correct : P404300983841882702.Spec := by
  intro n
  simp only [A001505, Nat.add_sub_cancel, A001505.P404300983841882702.a, A001505.P11984204270577602329.a, A006221, A006221.P3999402484517209097.a, A193248, A193248.P3267529436430552946.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001505

/-! ## A001505.P12631137366564363057

`A016832(n)/A016829(n)-A016825(n)`
-/

namespace A001505.P12631137366564363057
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016832 n : ℚ) / (A016829 n : ℚ) - (A016825 n : ℚ)

end

end A001505.P12631137366564363057

namespace A001505

/-- `A016832(n)/A016829(n)-A016825(n)` -/
def P12631137366564363057.Spec : Prop :=
  ∀ n, P12631137366564363057.a n = (A001505 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12631137366564363057.correct : P12631137366564363057.Spec := by
  intro n
  simp only [A001505, Nat.add_sub_cancel, A001505.P12631137366564363057.a, A001505.P11984204270577602329.a, A016825, A016825.P4712696052905976233.a, A016829, A016829.P4272908375837523993.a, A016832, A016832.P2951353771397420253.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001505

/-! ## A001505.P3439952709833097204

`A016834(n)/A016831(n)-A016825(n)`
-/

namespace A001505.P3439952709833097204
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016834 n : ℚ) / (A016831 n : ℚ) - (A016825 n : ℚ)

end

end A001505.P3439952709833097204

namespace A001505

/-- `A016834(n)/A016831(n)-A016825(n)` -/
def P3439952709833097204.Spec : Prop :=
  ∀ n, P3439952709833097204.a n = (A001505 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3439952709833097204.correct : P3439952709833097204.Spec := by
  intro n
  simp only [A001505, Nat.add_sub_cancel, A001505.P3439952709833097204.a, A001505.P11984204270577602329.a, A016825, A016825.P4712696052905976233.a, A016831, A016831.P2624877946558227194.a, A016834, A016834.P8357198670827523963.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001505

/-! ## A001505.P4319112841825227011

`A016835(n)/A016832(n)-A016825(n)`
-/

namespace A001505.P4319112841825227011
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016835 n : ℚ) / (A016832 n : ℚ) - (A016825 n : ℚ)

end

end A001505.P4319112841825227011

namespace A001505

/-- `A016835(n)/A016832(n)-A016825(n)` -/
def P4319112841825227011.Spec : Prop :=
  ∀ n, P4319112841825227011.a n = (A001505 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4319112841825227011.correct : P4319112841825227011.Spec := by
  intro n
  simp only [A001505, Nat.add_sub_cancel, A001505.P4319112841825227011.a, A001505.P11984204270577602329.a, A016825, A016825.P4712696052905976233.a, A016832, A016832.P2951353771397420253.a, A016835, A016835.P17437227082013693094.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001505

/-! ## A001505.P14266866874487545074

`A254473(2*n)-A016755(2*n)`
-/

namespace A001505.P14266866874487545074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254473 (2 * n) - A016755 (2 * n)

end

end A001505.P14266866874487545074

namespace A001505

/-- `A254473(2*n)-A016755(2*n)` -/
def P14266866874487545074.Spec : Prop :=
  ∀ n, P14266866874487545074.a n = A001505 n

/-- Found by the tactic `unfold_references`. -/
theorem P14266866874487545074.correct : P14266866874487545074.Spec := by
  intro n
  simp only [A001505, Nat.add_sub_cancel, A001505.P14266866874487545074.a, A001505.P11984204270577602329.a, A016755, A016755.P5941101717872313811.a, A254473, A254473.P9352682138429531850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001505

/-! ## A001505.P6015053415053488819

`A069072(2*n)`
-/

namespace A001505.P6015053415053488819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069072 (2 * n)

end

end A001505.P6015053415053488819

namespace A001505

/-- `A069072(2*n)` -/
def P6015053415053488819.Spec : Prop :=
  ∀ n, P6015053415053488819.a n = A001505 n

/-- Found by the tactic `unfold_references`. -/
theorem P6015053415053488819.correct : P6015053415053488819.Spec := by
  intro n
  simp only [A001505, Nat.add_sub_cancel, A001505.P6015053415053488819.a, A001505.P11984204270577602329.a, A069072, A069072.P4524255164454282767.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001505

/-! ## A001505.P6041464712321039290

`A035328(2*n+1)+A035328(2*n+1)`
-/

namespace A001505.P6041464712321039290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035328 (2 * n + 1) + A035328 (2 * n + 1)

end

end A001505.P6041464712321039290

namespace A001505

/-- `A035328(2*n+1)+A035328(2*n+1)` -/
def P6041464712321039290.Spec : Prop :=
  ∀ n, P6041464712321039290.a n = A001505 n

/-- Found by the tactic `unfold_references`. -/
theorem P6041464712321039290.correct : P6041464712321039290.Spec := by
  intro n
  simp only [A001505, Nat.add_sub_cancel, A001505.P6041464712321039290.a, A001505.P11984204270577602329.a, A035328, A035328.P8981633171215695012.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001505

/-! ## A001505.P12951294028993079511

`A192418(2*n+1)+A002939(2*n+1)`
-/

namespace A001505.P12951294028993079511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192418 (2 * n + 1) + A002939 (2 * n + 1)

end

end A001505.P12951294028993079511

namespace A001505

/-- `A192418(2*n+1)+A002939(2*n+1)` -/
def P12951294028993079511.Spec : Prop :=
  ∀ n, P12951294028993079511.a n = A001505 n

/-- Found by the tactic `unfold_references`. -/
theorem P12951294028993079511.correct : P12951294028993079511.Spec := by
  intro n
  simp only [A001505, Nat.add_sub_cancel, A001505.P12951294028993079511.a, A001505.P11984204270577602329.a, A002939, A002939.P11095602872349887610.a, A192418, A192418.P8311162932736270715.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001505

/-! ## A001505.P5817189975069021346

`A331433(4*n)`
-/

namespace A001505.P5817189975069021346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331433 (4 * n)

end

end A001505.P5817189975069021346

namespace A001505

/-- `A331433(4*n)` -/
def P5817189975069021346.Spec : Prop :=
  ∀ n, P5817189975069021346.a n = A001505 n

end A001505

/-! ## A001505.P9833543310728019400

`A007531(3*(n+1)+n)`
-/

namespace A001505.P9833543310728019400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 (3 * (n + 1) + n)

end

end A001505.P9833543310728019400

namespace A001505

/-- `A007531(3*(n+1)+n)` -/
def P9833543310728019400.Spec : Prop :=
  ∀ n, P9833543310728019400.a n = A001505 n

/-- Found by the tactic `unfold_references`. -/
theorem P9833543310728019400.correct : P9833543310728019400.Spec := by
  intro n
  simp only [A001505, Nat.add_sub_cancel, A001505.P9833543310728019400.a, A001505.P11984204270577602329.a, A007531, A007531.P15538264737483534371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001505

/-! ## A001505.P5321053049819695560

`A033931(3*n+n+1)`
-/

namespace A001505.P5321053049819695560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033931 (3 * n + (n + 1))

end

end A001505.P5321053049819695560

namespace A001505

/-- `A033931(3*n+n+1)` -/
def P5321053049819695560.Spec : Prop :=
  ∀ n, P5321053049819695560.a n = A001505 n

end A001505

/-! ## A001505.P11685772456289395462

`A055522(8*n+4)`
-/

namespace A001505.P11685772456289395462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055522 (8 * n + 4)

end

end A001505.P11685772456289395462

namespace A001505

/-- `A055522(8*n+4)` -/
def P11685772456289395462.Spec : Prop :=
  ∀ n, P11685772456289395462.a n = A001505 n

end A001505

/-!
# A001506: a(n) is the number of c-nets with n+1 vertices and 2n edges, n >= 1.

The programs for A001506, there is no canonical definition to state claims against.
-/

/-! ## A001506.P4911126301811417087

`A210252(∑[1+n])`
-/

namespace A001506.P4911126301811417087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210252 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001506.P4911126301811417087

/-! ## A001506.P8745388638438089340

`A290326(n²+4-n)`
-/

namespace A001506.P8745388638438089340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290326 ((n ^ 2 : ℤ) + (4 - (n : ℤ))).toNat

end

end A001506.P8745388638438089340

/-!
# A001507: a(n) is the number of c-nets with n+1 vertices and 2n+1 edges, n >= 1.

The programs for A001507, there is no canonical definition to state claims against.
-/

/-! ## A001507.P3719831591190898590

`A210252(∑[2+n])`
-/

namespace A001507.P3719831591190898590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210252 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001507.P3719831591190898590

/-! ## A001507.P13732038785854094109

`A290326(n²+5-n)`
-/

namespace A001507.P13732038785854094109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290326 ((n ^ 2 : ℤ) + (5 - (n : ℤ))).toNat

end

end A001507.P13732038785854094109

/-!
# A001508: a(n) is the number of c-nets with n+1 vertices and 2n+2 edges, n >= 1.

The programs for A001508, there is no canonical definition to state claims against.
-/

/-! ## A001508.P15595239557341833406

`A210252(∑[3+n]+1)`
-/

namespace A001508.P15595239557341833406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210252 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A001508.P15595239557341833406

/-! ## A001508.P13965576840135157703

`A290326((n+2)²-n)`
-/

namespace A001508.P13965576840135157703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290326 ((n + 2) ^ 2 - n)

end

end A001508.P13965576840135157703

/-!
# A001509: a(n) = (5*n + 1)*(5*n + 2)*(5*n + 3).

The programs for A001509, the canonical program `A001509.P5920101036534358201` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001509 has offset 0).

The definition of A001509 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5*n+1)*(5*n+2)*(5*n+3)` (program `A001509.P5920101036534358201`, by `A001509.P5920101036534358201.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001509.P7557896310540728990

`ogf((6+312x+408x^2+24x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A001509.P7557896310540728990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 312, 408, 24] [1, -4, 6, -4, 1] n

end

end A001509.P7557896310540728990

namespace A001509

/-- `ogf((6+312x+408x^2+24x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P7557896310540728990.Spec : Prop :=
  ∀ n, P7557896310540728990.a n = A001509 n

/-- Found by the tactic `generating_function`. -/
theorem P7557896310540728990.correct : P7557896310540728990.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001509, Nat.add_sub_cancel, A001509.P7557896310540728990.a, A001509.P5920101036534358201.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001509

/-! ## A001509.P5920101036534358201

`(5*n+1)*(5*n+2)*(5*n+3)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001509

/-- `(5*n+1)*(5*n+2)*(5*n+3)` -/
def P5920101036534358201.Spec : Prop :=
  ∀ n, (P5920101036534358201.a n : ℤ) = A001509 n

theorem P5920101036534358201.correct : P5920101036534358201.Spec := by
  intro n
  simp only [A001509]

end A001509

/-! ## A001509.P8859437269547524977

`6*C(5*n+3, 3)`
-/

namespace A001509.P8859437269547524977
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.choose (5 * n + 3) 3

end

end A001509.P8859437269547524977

namespace A001509

/-- `6*C(5*n+3, 3)` -/
def P8859437269547524977.Spec : Prop :=
  ∀ n, (P8859437269547524977.a n : ℤ) = A001509 n

/-- Found by the tactic `unfold_references`. -/
theorem P8859437269547524977.correct : P8859437269547524977.Spec := by
  intro n
  simp only [A001509, Nat.add_sub_cancel, A001509.P8859437269547524977.a, A001509.P5920101036534358201.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001509

/-! ## A001509.P10250638822831192553

`A016875(n)-A016873(n)`
-/

namespace A001509.P10250638822831192553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016875 n - A016873 n

end

end A001509.P10250638822831192553

namespace A001509

/-- `A016875(n)-A016873(n)` -/
def P10250638822831192553.Spec : Prop :=
  ∀ n, P10250638822831192553.a n = A001509 n

/-- Found by the tactic `unfold_references`. -/
theorem P10250638822831192553.correct : P10250638822831192553.Spec := by
  intro n
  simp only [A001509, Nat.add_sub_cancel, A001509.P10250638822831192553.a, A001509.P5920101036534358201.a, A016873, A016873.P366335242068170250.a, A016875, A016875.P10633171972771459334.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001509

/-! ## A001509.P3522367412447327304

`A001512(n)/A016897(n)`
-/

namespace A001509.P3522367412447327304
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001512 n : ℚ) / (A016897 n : ℚ)

end

end A001509.P3522367412447327304

namespace A001509

/-- `A001512(n)/A016897(n)` -/
def P3522367412447327304.Spec : Prop :=
  ∀ n, P3522367412447327304.a n = (A001509 n : ℚ)

end A001509

/-! ## A001509.P6146275877410317389

`A016876(n)/A016873(n)-A016873(n)`
-/

namespace A001509.P6146275877410317389
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016876 n : ℚ) / (A016873 n : ℚ) - (A016873 n : ℚ)

end

end A001509.P6146275877410317389

namespace A001509

/-- `A016876(n)/A016873(n)-A016873(n)` -/
def P6146275877410317389.Spec : Prop :=
  ∀ n, P6146275877410317389.a n = (A001509 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6146275877410317389.correct : P6146275877410317389.Spec := by
  intro n
  simp only [A001509, Nat.add_sub_cancel, A001509.P6146275877410317389.a, A001509.P5920101036534358201.a, A016873, A016873.P366335242068170250.a, A016876, A016876.P3444311806117056528.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001509

/-! ## A001509.P6274137842178046772

`A001545(n)*A177059(n)/A016897(n)`
-/

namespace A001509.P6274137842178046772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001545 n * A177059 n : ℚ) / (A016897 n : ℚ)

end

end A001509.P6274137842178046772

namespace A001509

/-- `A001545(n)*A177059(n)/A016897(n)` -/
def P6274137842178046772.Spec : Prop :=
  ∀ n, P6274137842178046772.a n = (A001509 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6274137842178046772.correct : P6274137842178046772.Spec := by
  intro n
  simp only [A001509, Nat.add_sub_cancel, A001509.P6274137842178046772.a, A001509.P5920101036534358201.a, A001545, A001545.P4596200827424455748.a, A016897, A016897.P9287350145607759688.a, A177059, A177059.P11129240338913351021.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001509

/-! ## A001509.P9985933222708824484

`A007531(3+5*n)`
-/

namespace A001509.P9985933222708824484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 (3 + 5 * n)

end

end A001509.P9985933222708824484

namespace A001509

/-- `A007531(3+5*n)` -/
def P9985933222708824484.Spec : Prop :=
  ∀ n, P9985933222708824484.a n = A001509 n

/-- Found by the tactic `unfold_references`. -/
theorem P9985933222708824484.correct : P9985933222708824484.Spec := by
  intro n
  simp only [A001509, Nat.add_sub_cancel, A001509.P9985933222708824484.a, A001509.P5920101036534358201.a, A007531, A007531.P15538264737483534371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001509

/-! ## A001509.P17215429855649873173

`filter[A007531(n), #%5]`
-/

namespace A001509.P17215429855649873173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 5 = 1) n)

end

end A001509.P17215429855649873173

namespace A001509

/-- `filter[A007531(n), #%5]` -/
def P17215429855649873173.Spec : Prop :=
  ∀ n, P17215429855649873173.a n = A001509 n

end A001509

/-! ## A001509.P5194669127512783715

`A280058(A016885(n))/2`
-/

namespace A001509.P5194669127512783715
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A280058 (A016885 n).toNat : ℚ) / 2

end

end A001509.P5194669127512783715

namespace A001509

/-- `A280058(A016885(n))/2` -/
def P5194669127512783715.Spec : Prop :=
  ∀ n, P5194669127512783715.a n = (A001509 n : ℚ)

end A001509

/-! ## A001509.P10320576363308086416

`record[A007531(A185452(n+1))]`
-/

namespace A001509.P10320576363308086416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 (A185452 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001509.P10320576363308086416

namespace A001509

/-- `record[A007531(A185452(n+1))]` -/
def P10320576363308086416.Spec : Prop :=
  ∀ n, P10320576363308086416.a n = A001509 n

end A001509

/-! ## A001509.P4017786845134282000

`A055522(A017317(n))`
-/

namespace A001509.P4017786845134282000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055522 (A017317 n).toNat

end

end A001509.P4017786845134282000

namespace A001509

/-- `A055522(A017317(n))` -/
def P4017786845134282000.Spec : Prop :=
  ∀ n, P4017786845134282000.a n = A001509 n

end A001509

/-! ## A001509.P5952062109000391540

`A060423(A017341(n))`
-/

namespace A001509.P5952062109000391540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060423 (A017341 n).toNat

end

end A001509.P5952062109000391540

namespace A001509

/-- `A060423(A017341(n))` -/
def P5952062109000391540.Spec : Prop :=
  ∀ n, P5952062109000391540.a n = A001509 n

end A001509

/-! ## A001509.P1113588005284023480

`A185292(A139606(n))`
-/

namespace A001509.P1113588005284023480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185292 (A139606 n).toNat

end

end A001509.P1113588005284023480

namespace A001509

/-- `A185292(A139606(n))` -/
def P1113588005284023480.Spec : Prop :=
  ∀ n, P1113588005284023480.a n = A001509 n

end A001509

/-! ## A001509.P6781516367565852995

`A213042(A128471(n))`
-/

namespace A001509.P6781516367565852995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213042 (A128471 n).toNat

end

end A001509.P6781516367565852995

namespace A001509

/-- `A213042(A128471(n))` -/
def P6781516367565852995.Spec : Prop :=
  ∀ n, P6781516367565852995.a n = A001509 n

end A001509

/-! ## A001509.P7052922324539715885

`A309686(A128467(n))`
-/

namespace A001509.P7052922324539715885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309686 (A128467 n).toNat

end

end A001509.P7052922324539715885

namespace A001509

/-- `A309686(A128467(n))` -/
def P7052922324539715885.Spec : Prop :=
  ∀ n, P7052922324539715885.a n = A001509 n

end A001509

/-!
# A001510: a(n) = 2*a(n-1)*(a(n-1)-1) for n > 1, with a(0) = 1, a(1) = 2.

The programs for A001510, the canonical program `A001510.P13508503870916234391` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001510 has offset 0).

The definition of A001510 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)*(a(n-1)-1)` (program `A001510.P13508503870916234391`, by `A001510.P13508503870916234391.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001510.P13508503870916234391

`2*a(n-1)*(a(n-1)-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001510

/-- `2*a(n-1)*(a(n-1)-1)` -/
def P13508503870916234391.Spec : Prop :=
  ∀ n, P13508503870916234391.a n = A001510 n

theorem P13508503870916234391.correct : P13508503870916234391.Spec := by
  intro n
  simp only [A001510]

end A001510

/-! ## A001510.P4979965246704284935

`(A000032(2^n)+1)/2`
-/

namespace A001510.P4979965246704284935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (2 ^ n) + 1 : ℚ) / 2

end

end A001510.P4979965246704284935

namespace A001510

/-- `(A000032(2^n)+1)/2` -/
def P4979965246704284935.Spec : Prop :=
  ∀ n, P4979965246704284935.a n = (A001510 n : ℚ)

end A001510

/-! ## A001510.P14754637326116435332

`ceil(ϕ^2^n/2)`
-/

namespace A001510.P14754637326116435332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.goldenRatio ^ 2 ^ n / 2⌉

end

end A001510.P14754637326116435332

namespace A001510

/-- `ceil(ϕ^2^n/2)` -/
def P14754637326116435332.Spec : Prop :=
  ∀ n, P14754637326116435332.a n = A001510 n

end A001510

/-! ## A001510.P4939630818764765839

`4*C(a(n-1), 2)` with `a(0)=1, a(1)=2`
-/

namespace A001510.P4939630818764765839
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * Nat.choose (a (n - 1)) 2

end

end A001510.P4939630818764765839

namespace A001510

/-- `4*C(a(n-1), 2)` -/
def P4939630818764765839.Spec : Prop :=
  ∀ n, (P4939630818764765839.a n : ℤ) = A001510 n

end A001510

/-! ## A001510.P6976900281887517248

`record[4*C(T(n-2,k-1), 2)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A001510.P6976900281887517248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 2] fun n f1 =>
  4 * Nat.choose (SequenceMachineLib.triUp2Left f1 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001510.P6976900281887517248

namespace A001510

/-- `record[4*C(T(n-2,k-1), 2)]` -/
def P6976900281887517248.Spec : Prop :=
  ∀ n, (P6976900281887517248.a n : ℤ) = A001510 n

end A001510

/-!
# A001511: The ruler function: exponent of the highest power of 2 dividing 2n. Equivalently, the 2-adic valuation of 2n.

The programs for A001511, the canonical program `A001511.P17146462531039486101` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001511 has offset 1).

The definition of A001511 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A001511.anchor (n : ℕ) (hn : 1 ≤ n) : A001511 n = (padicValNat 2 n + 1 : ℕ)` in `Proof.A001.A001511`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001511.P16231080862580759384

`val(n+1, 2)+1`
-/

namespace A001511.P16231080862580759384
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2 + 1

end

end A001511.P16231080862580759384

namespace A001511

/-- `val(n+1, 2)+1` -/
def P16231080862580759384.Spec : Prop :=
  ∀ n, (P16231080862580759384.a n : ℤ) = A001511 (n + 1)

end A001511

/-! ## A001511.P1823532722157659096

`log2((xor(2*(n+1), 2*(n+1)-1)+1)/2)`
-/

namespace A001511.P1823532722157659096
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((Int.xor (2 * (n + 1) : ℤ) ((2 * (n + 1) : ℤ) - 1) + 1 : ℚ) / 2 : ℝ)

end

end A001511.P1823532722157659096

namespace A001511

/-- `log2((xor(2*(n+1), 2*(n+1)-1)+1)/2)` -/
def P1823532722157659096.Spec : Prop :=
  ∀ n, P1823532722157659096.a n = (A001511 (n + 1) : ℝ)

end A001511

/-! ## A001511.P14036201776046571368

`∑{#}[floor(log2(n+1)), floor((n+1)/2^#)-floor(n/2^#)]`
-/

namespace A001511.P14036201776046571368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (⌊(n + 1 : ℚ) / (2 ^ k : ℚ)⌋ - ⌊(n : ℚ) / (2 ^ k : ℚ)⌋)

end

end A001511.P14036201776046571368

namespace A001511

/-- `∑{#}[floor(log2(n+1)), floor((n+1)/2^#)-floor(n/2^#)]` -/
def P14036201776046571368.Spec : Prop :=
  ∀ n, P14036201776046571368.a n = A001511 (n + 1)

end A001511

/-! ## A001511.P9085973052526145827

`a(n-1)+(-1)^(n+1)*a(floor((n+1)/2)-1)` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A001511.P9085973052526145827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  a (n - 1) + (-1) ^ (n + 1) * a (⌊(n + 1 : ℚ) / 2⌋ - 1).toNat

end

end A001511.P9085973052526145827

namespace A001511

/-- `a(n-1)+(-1)^(n+1)*a(floor((n+1)/2)-1)` -/
def P9085973052526145827.Spec : Prop :=
  ∀ n, P9085973052526145827.a n = A001511 (n + 1)

end A001511

/-! ## A001511.P1508912547284914581

`A007814(n+1)+1`
-/

namespace A001511.P1508912547284914581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (n + 1) + 1

end

end A001511.P1508912547284914581

namespace A001511

/-- `A007814(n+1)+1` -/
def P1508912547284914581.Spec : Prop :=
  ∀ n, P1508912547284914581.a n = A001511 (n + 1)

end A001511

/-! ## A001511.P17146462531039486101

`log2(A006519(n+1))+1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A001511

/-- `log2(A006519(n+1))+1` -/
def P17146462531039486101.Spec : Prop :=
  ∀ n, P17146462531039486101.a n = (A001511 (n + 1) : ℝ)

end A001511

/-! ## A001511.P2400228804204566041

`2-A000120(n+1)+A000120(n)`
-/

namespace A001511.P2400228804204566041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A000120 (n + 1) + A000120 n

end

end A001511.P2400228804204566041

namespace A001511

/-- `2-A000120(n+1)+A000120(n)` -/
def P2400228804204566041.Spec : Prop :=
  ∀ n, P2400228804204566041.a n = A001511 (n + 1)

end A001511

/-! ## A001511.P960494588725935454

`A000005(n+1)/A001227(n+1)`
-/

namespace A001511.P960494588725935454
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (A001227 (n + 1) : ℚ)

end

end A001511.P960494588725935454

namespace A001511

/-- `A000005(n+1)/A001227(n+1)` -/
def P960494588725935454.Spec : Prop :=
  ∀ n, P960494588725935454.a n = (A001511 (n + 1) : ℚ)

end A001511

/-! ## A001511.P2587603500761833952

`A181988(n+1)/A003602(n+1)`
-/

namespace A001511.P2587603500761833952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181988 (n + 1) : ℚ) / (A003602 (n + 1) : ℚ)

end

end A001511.P2587603500761833952

namespace A001511

/-- `A181988(n+1)/A003602(n+1)` -/
def P2587603500761833952.Spec : Prop :=
  ∀ n, P2587603500761833952.a n = (A001511 (n + 1) : ℚ)

end A001511

/-! ## A001511.P17671785711008742478

`1+A183063(n+1)/A001227(n+1)`
-/

namespace A001511.P17671785711008742478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + (A183063 (n + 1) : ℚ) / (A001227 (n + 1) : ℚ)

end

end A001511.P17671785711008742478

namespace A001511

/-- `1+A183063(n+1)/A001227(n+1)` -/
def P17671785711008742478.Spec : Prop :=
  ∀ n, P17671785711008742478.a n = (A001511 (n + 1) : ℚ)

end A001511

/-! ## A001511.P16434794215062767590

`1+log2(abs(A003188(n+1)-A003188(n)))`
-/

namespace A001511.P16434794215062767590
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  1 + Real.logb 2 (|A003188 (n + 1) - A003188 n| : ℝ)

end

end A001511.P16434794215062767590

namespace A001511

/-- `1+log2(abs(A003188(n+1)-A003188(n)))` -/
def P16434794215062767590.Spec : Prop :=
  ∀ n, P16434794215062767590.a n = (A001511 (n + 1) : ℝ)

end A001511

/-! ## A001511.P9105117747428066136

`1/2*(∑{d}[2*(n+1), A069517(#)]-1)`
-/

namespace A001511.P9105117747428066136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((∑ d ∈ Nat.divisors (f1 n), A069517 d - 1 : ℤ) : ℚ)

end

end A001511.P9105117747428066136

namespace A001511

/-- `1/2*(∑{d}[2*(n+1), A069517(#)]-1)` -/
def P9105117747428066136.Spec : Prop :=
  ∀ n, P9105117747428066136.a n = (A001511 (n + 1) : ℚ)

end A001511

/-! ## A001511.P3406948332763790225

`A050603(2*n)`
-/

namespace A001511.P3406948332763790225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050603 (2 * n)

end

end A001511.P3406948332763790225

namespace A001511

/-- `A050603(2*n)` -/
def P3406948332763790225.Spec : Prop :=
  ∀ n, P3406948332763790225.a n = A001511 (n + 1)

end A001511

/-! ## A001511.P1725535923407965479

`A094267(2*n)`
-/

namespace A001511.P1725535923407965479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094267 (2 * n)

end

end A001511.P1725535923407965479

namespace A001511

/-- `A094267(2*n)` -/
def P1725535923407965479.Spec : Prop :=
  ∀ n, P1725535923407965479.a n = A001511 (n + 1)

end A001511

/-! ## A001511.P8513358360561952467

`log2(A046161(n+1)/A046161(n))`
-/

namespace A001511.P8513358360561952467
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((A046161 (n + 1) : ℚ) / (A046161 n : ℚ) : ℝ)

end

end A001511.P8513358360561952467

namespace A001511

/-- `log2(A046161(n+1)/A046161(n))` -/
def P8513358360561952467.Spec : Prop :=
  ∀ n, P8513358360561952467.a n = (A001511 (n + 1) : ℝ)

end A001511

/-! ## A001511.P16938428087518459360

`val(record[abs(xor(n, -2))], 2)`
-/

namespace A001511.P16938428087518459360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat 2

end

end A001511.P16938428087518459360

namespace A001511

/-- `val(record[abs(xor(n, -2))], 2)` -/
def P16938428087518459360.Spec : Prop :=
  ∀ n, (P16938428087518459360.a n : ℤ) = A001511 (n + 1)

end A001511

/-! ## A001511.P18011875682134873573

`val(∑[2*or(3, n)], 2)`
-/

namespace A001511.P18011875682134873573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.lor 3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A001511.P18011875682134873573

namespace A001511

/-- `val(∑[2*or(3, n)], 2)` -/
def P18011875682134873573.Spec : Prop :=
  ∀ n, (P18011875682134873573.a n : ℤ) = A001511 (n + 1)

end A001511

/-! ## A001511.P1623277430812394425

`log2(xor(n, n+1)+1)`
-/

namespace A001511.P1623277430812394425
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.xor n (n + 1) + 1 : ℝ)

end

end A001511.P1623277430812394425

namespace A001511

/-- `log2(xor(n, n+1)+1)` -/
def P1623277430812394425.Spec : Prop :=
  ∀ n, P1623277430812394425.a n = (A001511 (n + 1) : ℝ)

end A001511

/-! ## A001511.P9321151280286439546

`val(1-Δ[-n²], 2)`
-/

namespace A001511.P9321151280286439546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n ^ 2 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 - (f1 (n + 1) - f1 n)).toNat 2

end

end A001511.P9321151280286439546

namespace A001511

/-- `val(1-Δ[-n²], 2)` -/
def P9321151280286439546.Spec : Prop :=
  ∀ n, (P9321151280286439546.a n : ℤ) = A001511 (n + 1)

end A001511

/-! ## A001511.P14003332449571210645

`∑{e}[xor(n, -(n+2)), #]`
-/

namespace A001511.P14003332449571210645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n + 2 : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A001511.P14003332449571210645

namespace A001511

/-- `∑{e}[xor(n, -(n+2)), #]` -/
def P14003332449571210645.Spec : Prop :=
  ∀ n, (P14003332449571210645.a n : ℤ) = A001511 (n + 1)

end A001511

/-!
# A001512: a(n) = (5*n+1)*(5*n+2)*(5*n+3)*(5*n+4).

The programs for A001512, the canonical program `A001512.P9157317935228116840` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001512 has offset 0).

The definition of A001512 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5*n+1)*(5*n+2)*(5*n+3)*(5*n+4)` (program `A001512.P9157317935228116840`, by `A001512.P9157317935228116840.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001512.P9157317935228116840

`(5*n+1)*(5*n+2)*(5*n+3)*(5*n+4)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001512

/-- `(5*n+1)*(5*n+2)*(5*n+3)*(5*n+4)` -/
def P9157317935228116840.Spec : Prop :=
  ∀ n, (P9157317935228116840.a n : ℤ) = A001512 n

theorem P9157317935228116840.correct : P9157317935228116840.Spec := by
  intro n
  simp only [A001512]

end A001512

/-! ## A001512.P16384613867246761504

`4*6*C(5*n+4, 4)`
-/

namespace A001512.P16384613867246761504
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (6 * Nat.choose (5 * n + 4) 4)

end

end A001512.P16384613867246761504

namespace A001512

/-- `4*6*C(5*n+4, 4)` -/
def P16384613867246761504.Spec : Prop :=
  ∀ n, (P16384613867246761504.a n : ℤ) = A001512 n

/-- Found by the tactic `unfold_references`. -/
theorem P16384613867246761504.correct : P16384613867246761504.Spec := by
  intro n
  simp only [A001512, Nat.add_sub_cancel, A001512.P16384613867246761504.a, A001512.P9157317935228116840.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001512

/-! ## A001512.P17778394844800331870

`(A001545(n)+1)²-1`
-/

namespace A001512.P17778394844800331870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001545 n + 1) ^ 2 - 1

end

end A001512.P17778394844800331870

namespace A001512

/-- `(A001545(n)+1)²-1` -/
def P17778394844800331870.Spec : Prop :=
  ∀ n, P17778394844800331870.a n = A001512 n

/-- Found by the tactic `unfold_references`. -/
theorem P17778394844800331870.correct : P17778394844800331870.Spec := by
  intro n
  simp only [A001512, Nat.add_sub_cancel, A001512.P17778394844800331870.a, A001512.P9157317935228116840.a, A001545, A001545.P4596200827424455748.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001512

/-! ## A001512.P16934861401561176970

`(1-A177059(n))²-1`
-/

namespace A001512.P16934861401561176970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A177059 n) ^ 2 - 1

end

end A001512.P16934861401561176970

namespace A001512

/-- `(1-A177059(n))²-1` -/
def P16934861401561176970.Spec : Prop :=
  ∀ n, P16934861401561176970.a n = A001512 n

/-- Found by the tactic `unfold_references`. -/
theorem P16934861401561176970.correct : P16934861401561176970.Spec := by
  intro n
  simp only [A001512, Nat.add_sub_cancel, A001512.P16934861401561176970.a, A001512.P9157317935228116840.a, A177059, A177059.P11129240338913351021.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001512

/-! ## A001512.P14410295188552586039

`(A001539(n)+A001504(n))²-1`
-/

namespace A001512.P14410295188552586039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001539 n + A001504 n) ^ 2 - 1

end

end A001512.P14410295188552586039

namespace A001512

/-- `(A001539(n)+A001504(n))²-1` -/
def P14410295188552586039.Spec : Prop :=
  ∀ n, P14410295188552586039.a n = A001512 n

/-- Found by the tactic `unfold_references`. -/
theorem P14410295188552586039.correct : P14410295188552586039.Spec := by
  intro n
  simp only [A001512, Nat.add_sub_cancel, A001512.P14410295188552586039.a, A001512.P9157317935228116840.a, A001504, A001504.P13639601878872911563.a, A001539, A001539.P2367673173120689746.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001512

/-! ## A001512.P15075568144850858796

`A001509(n)+A001509(n)*A016885(n)`
-/

namespace A001512.P15075568144850858796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001509 n + A001509 n * A016885 n

end

end A001512.P15075568144850858796

namespace A001512

/-- `A001509(n)+A001509(n)*A016885(n)` -/
def P15075568144850858796.Spec : Prop :=
  ∀ n, P15075568144850858796.a n = A001512 n

/-- Found by the tactic `unfold_references`. -/
theorem P15075568144850858796.correct : P15075568144850858796.Spec := by
  intro n
  simp only [A001512, Nat.add_sub_cancel, A001512.P15075568144850858796.a, A001512.P9157317935228116840.a, A001509, A001509.P5920101036534358201.a, A016885, A016885.P12442016633976001399.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001512

/-! ## A001512.P2538378877004856430

`A001509(n)*A008587(n+1)-A001509(n)`
-/

namespace A001512.P2538378877004856430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001509 n * A008587 (n + 1) - A001509 n

end

end A001512.P2538378877004856430

namespace A001512

/-- `A001509(n)*A008587(n+1)-A001509(n)` -/
def P2538378877004856430.Spec : Prop :=
  ∀ n, P2538378877004856430.a n = A001512 n

/-- Found by the tactic `unfold_references`. -/
theorem P2538378877004856430.correct : P2538378877004856430.Spec := by
  intro n
  simp only [A001512, Nat.add_sub_cancel, A001512.P2538378877004856430.a, A001512.P9157317935228116840.a, A001509, A001509.P5920101036534358201.a, A008587, A008587.P15238079008432610842.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001512

/-! ## A001512.P17970546669333187415

`A052762(5*n+4)`
-/

namespace A001512.P17970546669333187415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052762 (5 * n + 4)

end

end A001512.P17970546669333187415

namespace A001512

/-- `A052762(5*n+4)` -/
def P17970546669333187415.Spec : Prop :=
  ∀ n, P17970546669333187415.a n = A001512 n

/-- Found by the tactic `unfold_references`. -/
theorem P17970546669333187415.correct : P17970546669333187415.Spec := by
  intro n
  simp only [A001512, Nat.add_sub_cancel, A001512.P17970546669333187415.a, A001512.P9157317935228116840.a, A052762, A052762.P17182617027547716710.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001512

/-! ## A001512.P3075896937037538758

`A028387(5*n+1)²-1`
-/

namespace A001512.P3075896937037538758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 (5 * n + 1) ^ 2 - 1

end

end A001512.P3075896937037538758

namespace A001512

/-- `A028387(5*n+1)²-1` -/
def P3075896937037538758.Spec : Prop :=
  ∀ n, P3075896937037538758.a n = A001512 n

/-- Found by the tactic `unfold_references`. -/
theorem P3075896937037538758.correct : P3075896937037538758.Spec := by
  intro n
  simp only [A001512, Nat.add_sub_cancel, A001512.P3075896937037538758.a, A001512.P9157317935228116840.a, A028387, A028387.P5954590561330899546.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001512

/-! ## A001512.P9257385238529572592

`A158874(5*n+1)/(n+1)`
-/

namespace A001512.P9257385238529572592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A158874 (5 * n + 1) : ℚ) / (n + 1 : ℚ)

end

end A001512.P9257385238529572592

namespace A001512

/-- `A158874(5*n+1)/(n+1)` -/
def P9257385238529572592.Spec : Prop :=
  ∀ n, P9257385238529572592.a n = (A001512 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9257385238529572592.correct : P9257385238529572592.Spec := by
  intro n
  simp only [A001512, Nat.add_sub_cancel, A001512.P9257385238529572592.a, A001512.P9157317935228116840.a, A158874, A158874.P5308552197139117171.a, A000389, A000389.P15450220129395289428.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001512

/-! ## A001512.P12094707238016521945

`A052787(A008706(n+1))/A008706(n+1)`
-/

namespace A001512.P12094707238016521945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052787 (A008706 (n + 1)).toNat : ℚ) / (A008706 (n + 1) : ℚ)

end

end A001512.P12094707238016521945

namespace A001512

/-- `A052787(A008706(n+1))/A008706(n+1)` -/
def P12094707238016521945.Spec : Prop :=
  ∀ n, P12094707238016521945.a n = (A001512 n : ℚ)

end A001512

/-! ## A001512.P2087115880829631320

`A117465(10*n+6)`
-/

namespace A001512.P2087115880829631320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117465 (10 * n + 6)

end

end A001512.P2087115880829631320

namespace A001512

/-- `A117465(10*n+6)` -/
def P2087115880829631320.Spec : Prop :=
  ∀ n, P2087115880829631320.a n = A001512 n

end A001512

/-! ## A001512.P13406207321744127953

`A004652(A017329(n))²-A017329(n)²`
-/

namespace A001512.P13406207321744127953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 (A017329 n).toNat ^ 2 - A017329 n ^ 2

end

end A001512.P13406207321744127953

namespace A001512

/-- `A004652(A017329(n))²-A017329(n)²` -/
def P13406207321744127953.Spec : Prop :=
  ∀ n, P13406207321744127953.a n = A001512 n

end A001512

/-!
# A001513: a(n) = (6*n+1)*(6*n+5).

The programs for A001513, the canonical program `A001513.P5743200650267435422` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001513 has offset 0).

The definition of A001513 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(6*n+1)*(6*n+5)` (program `A001513.P5743200650267435422`, by `A001513.P5743200650267435422.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001513.P4991068777717066050

`72*n+a(n-1)` with `a(0)=5`
-/

namespace A001513.P4991068777717066050
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  72 * n + a (n - 1)

end

end A001513.P4991068777717066050

namespace A001513

/-- `72*n+a(n-1)` -/
def P4991068777717066050.Spec : Prop :=
  ∀ n, (P4991068777717066050.a n : ℤ) = A001513 n

/-- Found by the tactic `induction_first_order`. -/
theorem P4991068777717066050.correct : P4991068777717066050.Spec := by
  intro n
  induction n with
  | zero => simp [A001513, A001513.P4991068777717066050.a, A001513.P5743200650267435422.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A001513, Nat.add_sub_cancel, A001513.P4991068777717066050.a, A001513.P5743200650267435422.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A001513

/-! ## A001513.P833586384660173258

`ogf((5+62x+5x^2)/(1-3x+3x^2-x^3))`
-/

namespace A001513.P833586384660173258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 62, 5] [1, -3, 3, -1] n

end

end A001513.P833586384660173258

namespace A001513

/-- `ogf((5+62x+5x^2)/(1-3x+3x^2-x^3))` -/
def P833586384660173258.Spec : Prop :=
  ∀ n, P833586384660173258.a n = A001513 n

/-- Found by the tactic `generating_function`. -/
theorem P833586384660173258.correct : P833586384660173258.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001513, Nat.add_sub_cancel, A001513.P833586384660173258.a, A001513.P5743200650267435422.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001513

/-! ## A001513.P5743200650267435422

`(6*n+1)*(6*n+5)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001513

/-- `(6*n+1)*(6*n+5)` -/
def P5743200650267435422.Spec : Prop :=
  ∀ n, (P5743200650267435422.a n : ℤ) = A001513 n

theorem P5743200650267435422.correct : P5743200650267435422.Spec := by
  intro n
  simp only [A001513]

end A001513

/-! ## A001513.P16414227285222854069

`or(5, ∑[72*n])`
-/

namespace A001513.P16414227285222854069
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  72 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 5 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001513.P16414227285222854069

namespace A001513

/-- `or(5, ∑[72*n])` -/
def P16414227285222854069.Spec : Prop :=
  ∀ n, (P16414227285222854069.a n : ℤ) = A001513 n

end A001513

/-! ## A001513.P9581929991747427288

`xor(5, ∑[72*n])`
-/

namespace A001513.P9581929991747427288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  72 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 5 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001513.P9581929991747427288

namespace A001513

/-- `xor(5, ∑[72*n])` -/
def P9581929991747427288.Spec : Prop :=
  ∀ n, (P9581929991747427288.a n : ℤ) = A001513 n

end A001513

/-! ## A001513.P14949728004440739533

`filter[n²-4, gcd(6, #)]`
-/

namespace A001513.P14949728004440739533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.gcd 6 (f1 j) = 1) n)

end

end A001513.P14949728004440739533

namespace A001513

/-- `filter[n²-4, gcd(6, #)]` -/
def P14949728004440739533.Spec : Prop :=
  ∀ n, P14949728004440739533.a n = A001513 n

end A001513

/-! ## A001513.P2233651719859192486

`72*C(n+1, 2)+5`
-/

namespace A001513.P2233651719859192486
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  72 * Nat.choose (n + 1) 2 + 5

end

end A001513.P2233651719859192486

namespace A001513

/-- `72*C(n+1, 2)+5` -/
def P2233651719859192486.Spec : Prop :=
  ∀ n, (P2233651719859192486.a n : ℤ) = A001513 n

/-- Found by the tactic `unfold_references`. -/
theorem P2233651719859192486.correct : P2233651719859192486.Spec := by
  intro n
  simp only [A001513, Nat.add_sub_cancel, A001513.P2233651719859192486.a, A001513.P5743200650267435422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001513

/-! ## A001513.P7683428251037393462

`36*lcm(n, n+1)+5`
-/

namespace A001513.P7683428251037393462
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  36 * Nat.lcm n (n + 1) + 5

end

end A001513.P7683428251037393462

namespace A001513

/-- `36*lcm(n, n+1)+5` -/
def P7683428251037393462.Spec : Prop :=
  ∀ n, (P7683428251037393462.a n : ℤ) = A001513 n

end A001513

/-! ## A001513.P16332276318089964403

`xor(1, 6*n+2)²-4`
-/

namespace A001513.P16332276318089964403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (6 * n + 2) ^ 2 : ℤ) - 4

end

end A001513.P16332276318089964403

namespace A001513

/-- `xor(1, 6*n+2)²-4` -/
def P16332276318089964403.Spec : Prop :=
  ∀ n, P16332276318089964403.a n = A001513 n

end A001513

/-! ## A001513.P12666107637508761337

`A144410(n)-3`
-/

namespace A001513.P12666107637508761337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144410 n - 3

end

end A001513.P12666107637508761337

namespace A001513

/-- `A144410(n)-3` -/
def P12666107637508761337.Spec : Prop :=
  ∀ n, P12666107637508761337.a n = A001513 n

/-- Found by the tactic `unfold_references`. -/
theorem P12666107637508761337.correct : P12666107637508761337.Spec := by
  intro n
  simp only [A001513, Nat.add_sub_cancel, A001513.P12666107637508761337.a, A001513.P5743200650267435422.a, A144410, A144410.P8365255097243004447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001513

/-! ## A001513.P12340863096036730276

`A016946(n)-4`
-/

namespace A001513.P12340863096036730276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016946 n - 4

end

end A001513.P12340863096036730276

namespace A001513

/-- `A016946(n)-4` -/
def P12340863096036730276.Spec : Prop :=
  ∀ n, P12340863096036730276.a n = A001513 n

/-- Found by the tactic `unfold_references`. -/
theorem P12340863096036730276.correct : P12340863096036730276.Spec := by
  intro n
  simp only [A001513, Nat.add_sub_cancel, A001513.P12340863096036730276.a, A001513.P5743200650267435422.a, A016946, A016946.P16494615086453922637.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001513

/-! ## A001513.P16170400204840715529

`A016945(n)²-4`
-/

namespace A001513.P16170400204840715529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016945 n ^ 2 - 4

end

end A001513.P16170400204840715529

namespace A001513

/-- `A016945(n)²-4` -/
def P16170400204840715529.Spec : Prop :=
  ∀ n, P16170400204840715529.a n = A001513 n

/-- Found by the tactic `unfold_references`. -/
theorem P16170400204840715529.correct : P16170400204840715529.Spec := by
  intro n
  simp only [A001513, Nat.add_sub_cancel, A001513.P16170400204840715529.a, A001513.P5743200650267435422.a, A016945, A016945.P12463160785118576711.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001513

/-! ## A001513.P6147537532948315152

`sqrt(A016948(n))-4`
-/

namespace A001513.P6147537532948315152
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A016948 n : ℝ) - 4

end

end A001513.P6147537532948315152

namespace A001513

/-- `sqrt(A016948(n))-4` -/
def P6147537532948315152.Spec : Prop :=
  ∀ n, P6147537532948315152.a n = (A001513 n : ℝ)

end A001513

/-! ## A001513.P6363511192204340396

`2*A162940(n)+5`
-/

namespace A001513.P6363511192204340396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A162940 n + 5

end

end A001513.P6363511192204340396

namespace A001513

/-- `2*A162940(n)+5` -/
def P6363511192204340396.Spec : Prop :=
  ∀ n, P6363511192204340396.a n = A001513 n

/-- Found by the tactic `unfold_references`. -/
theorem P6363511192204340396.correct : P6363511192204340396.Spec := by
  intro n
  simp only [A001513, Nat.add_sub_cancel, A001513.P6363511192204340396.a, A001513.P5743200650267435422.a, A162940, A162940.P6076576400821307123.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001513

/-! ## A001513.P3191414418245579698

`4*A001504(n)-3`
-/

namespace A001513.P3191414418245579698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A001504 n - 3

end

end A001513.P3191414418245579698

namespace A001513

/-- `4*A001504(n)-3` -/
def P3191414418245579698.Spec : Prop :=
  ∀ n, P3191414418245579698.a n = A001513 n

/-- Found by the tactic `unfold_references`. -/
theorem P3191414418245579698.correct : P3191414418245579698.Spec := by
  intro n
  simp only [A001513, Nat.add_sub_cancel, A001513.P3191414418245579698.a, A001513.P5743200650267435422.a, A001504, A001504.P13639601878872911563.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001513

/-! ## A001513.P7632166072832337628

`4*A163758(n)+5`
-/

namespace A001513.P7632166072832337628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A163758 n + 5

end

end A001513.P7632166072832337628

namespace A001513

/-- `4*A163758(n)+5` -/
def P7632166072832337628.Spec : Prop :=
  ∀ n, P7632166072832337628.a n = A001513 n

/-- Found by the tactic `unfold_references`. -/
theorem P7632166072832337628.correct : P7632166072832337628.Spec := by
  intro n
  simp only [A001513, Nat.add_sub_cancel, A001513.P7632166072832337628.a, A001513.P5743200650267435422.a, A163758, A163758.P16330388119460632135.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001513

/-! ## A001513.P16960345400531755694

`A017594(n)/4-4`
-/

namespace A001513.P16960345400531755694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017594 n : ℚ) / 4 - 4

end

end A001513.P16960345400531755694

namespace A001513

/-- `A017594(n)/4-4` -/
def P16960345400531755694.Spec : Prop :=
  ∀ n, P16960345400531755694.a n = (A001513 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16960345400531755694.correct : P16960345400531755694.Spec := by
  intro n
  simp only [A001513, Nat.add_sub_cancel, A001513.P16960345400531755694.a, A001513.P5743200650267435422.a, A017594, A017594.P9971712820933043582.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001513

/-! ## A001513.P7872586645918809045

`4*A069131(n+1)+1`
-/

namespace A001513.P7872586645918809045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A069131 (n + 1) + 1

end

end A001513.P7872586645918809045

namespace A001513

/-- `4*A069131(n+1)+1` -/
def P7872586645918809045.Spec : Prop :=
  ∀ n, P7872586645918809045.a n = A001513 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7872586645918809045.correct : P7872586645918809045.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001513] [A001513.P7872586645918809045.a, A001513.P5743200650267435422.a] [A069131, A069131.P15314971307123032816.a]

end A001513

/-! ## A001513.P7434754440008582565

`3*A069190(n+1)+2`
-/

namespace A001513.P7434754440008582565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A069190 (n + 1) + 2

end

end A001513.P7434754440008582565

namespace A001513

/-- `3*A069190(n+1)+2` -/
def P7434754440008582565.Spec : Prop :=
  ∀ n, P7434754440008582565.a n = A001513 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7434754440008582565.correct : P7434754440008582565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001513] [A001513.P7434754440008582565.a, A001513.P5743200650267435422.a] [A069190, A069190.P7174808803043212073.a]

end A001513

/-! ## A001513.P10631708722236998651

`2*A195316(n+1)+3`
-/

namespace A001513.P10631708722236998651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A195316 (n + 1) + 3

end

end A001513.P10631708722236998651

namespace A001513

/-- `2*A195316(n+1)+3` -/
def P10631708722236998651.Spec : Prop :=
  ∀ n, P10631708722236998651.a n = A001513 n

/-- Found by the tactic `unfold_references`. -/
theorem P10631708722236998651.correct : P10631708722236998651.Spec := by
  intro n
  simp only [A001513, Nat.add_sub_cancel, A001513.P10631708722236998651.a, A001513.P5743200650267435422.a, A195316, A195316.P1586365391160239288.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001513

/-!
# A001514: Bessel polynomial {y_n}'(1).

The programs for A001514, there is no canonical definition to state claims against.
-/

/-! ## A001514.P12069220272956802337

`(A144647(n)-A001515(n))/2`
-/

namespace A001514.P12069220272956802337
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144647 n - A001515 n : ℚ) / 2

end

end A001514.P12069220272956802337

/-! ## A001514.P4299862875168387101

`A001515(n+1)-(n+2)*A144301(n+1)`
-/

namespace A001514.P4299862875168387101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001515 (n + 1) - (n + 2 : ℤ) * A144301 (n + 1)

end

end A001514.P4299862875168387101

/-! ## A001514.P16037325223602404076

`A144505(A034856(1+n))-A000007(n)`
-/

namespace A001514.P16037325223602404076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144505 (A034856 (1 + n)).toNat - A000007 n

end

end A001514.P16037325223602404076

/-! ## A001514.P7839182488964164659

`lcm(A062157(n), A144505(A034856(n+1)))`
-/

namespace A001514.P7839182488964164659
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A062157 n) (A144505 (A034856 (n + 1)).toNat)

end

end A001514.P7839182488964164659

/-! ## A001514.P3767924895887236211

`and(A057428(n), A144505(A034856(n+1)))`
-/

namespace A001514.P3767924895887236211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 n) (A144505 (A034856 (n + 1)).toNat)

end

end A001514.P3767924895887236211

/-! ## A001514.P1408292517242968596

`char[A324346(n)]*A144505(A034856(n+1))`
-/

namespace A001514.P1408292517242968596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324346 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A144505 (A034856 (n + 1)).toNat

end

end A001514.P1408292517242968596

/-! ## A001514.P9920749234196673318

`A144505(A034856(n+1))-A008683((n+1)²)`
-/

namespace A001514.P9920749234196673318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144505 (A034856 (n + 1)).toNat - A008683 ((n + 1) ^ 2)

end

end A001514.P9920749234196673318

/-!
# A001515: Bessel polynomial y_n(x) evaluated at x=1.

The programs for A001515, the canonical program `A001515.P13632434155631710170` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001515 has offset 0).

The definition of A001515 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001515.P13632434155631710170

`(2*n-1)*a(n-1)+a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001515

/-- `(2*n-1)*a(n-1)+a(n-2)` -/
def P13632434155631710170.Spec : Prop :=
  ∀ n, P13632434155631710170.a n = A001515 n

theorem P13632434155631710170.correct : P13632434155631710170.Spec := by
  intro n
  simp only [A001515]

end A001515

/-! ## A001515.P1494904269197104801

`A144301(n+1)`
-/

namespace A001515.P1494904269197104801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144301 (n + 1)

end

end A001515.P1494904269197104801

namespace A001515

/-- `A144301(n+1)` -/
def P1494904269197104801.Spec : Prop :=
  ∀ n, P1494904269197104801.a n = A001515 n

end A001515

/-! ## A001515.P8312842997349772293

`A105749(n)/n!`
-/

namespace A001515.P8312842997349772293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105749 n : ℚ) / (Nat.factorial n : ℚ)

end

end A001515.P8312842997349772293

namespace A001515

/-- `A105749(n)/n!` -/
def P8312842997349772293.Spec : Prop :=
  ∀ n, P8312842997349772293.a n = (A001515 n : ℚ)

end A001515

/-! ## A001515.P7076562977986924919

`∑{#}[n, (n+#)!/((n-#)!*#!*2^#)]`
-/

namespace A001515.P7076562977986924919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial (n + k) : ℚ) / (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat * Nat.factorial k * 2 ^ k : ℚ)

end

end A001515.P7076562977986924919

namespace A001515

/-- `∑{#}[n, (n+#)!/((n-#)!*#!*2^#)]` -/
def P7076562977986924919.Spec : Prop :=
  ∀ n, P7076562977986924919.a n = (A001515 n : ℚ)

end A001515

/-! ## A001515.P15616769325455530655

`∑{#}[n, C(n+#, 2*#)*(2*#)!/(#!*2^#)]`
-/

namespace A001515.P15616769325455530655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + k) (2 * k) * Nat.factorial (2 * k) : ℚ) / (Nat.factorial k * 2 ^ k : ℚ)

end

end A001515.P15616769325455530655

namespace A001515

/-- `∑{#}[n, C(n+#, 2*#)*(2*#)!/(#!*2^#)]` -/
def P15616769325455530655.Spec : Prop :=
  ∀ n, P15616769325455530655.a n = (A001515 n : ℚ)

end A001515

/-! ## A001515.P16521506237888740340

`a(n-2)-(1-2*n)*a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A001515.P16521506237888740340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) - (1 - (2 * n : ℤ)) * a (n - 1)

end

end A001515.P16521506237888740340

namespace A001515

/-- `a(n-2)-(1-2*n)*a(n-1)` -/
def P16521506237888740340.Spec : Prop :=
  ∀ n, P16521506237888740340.a n = A001515 n

end A001515

/-! ## A001515.P14243981421004436159

`∑{#}[n, C(n+#, #)*C(n, #)*#!/2^#]`
-/

namespace A001515.P14243981421004436159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + k) k * Nat.choose n k : ℚ) * ((Nat.factorial k : ℚ) / (2 ^ k : ℚ))

end

end A001515.P14243981421004436159

namespace A001515

/-- `∑{#}[n, C(n+#, #)*C(n, #)*#!/2^#]` -/
def P14243981421004436159.Spec : Prop :=
  ∀ n, P14243981421004436159.a n = (A001515 n : ℚ)

end A001515

/-! ## A001515.P18324727127123684513

`record[A144502(n)]`
-/

namespace A001515.P18324727127123684513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144502 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001515.P18324727127123684513

namespace A001515

/-- `record[A144502(n)]` -/
def P18324727127123684513.Spec : Prop :=
  ∀ n, P18324727127123684513.a n = A001515 n

end A001515

/-! ## A001515.P747109860919578023

`A144502(∑[n+1])`
-/

namespace A001515.P747109860919578023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144502 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001515.P747109860919578023

namespace A001515

/-- `A144502(∑[n+1])` -/
def P747109860919578023.Spec : Prop :=
  ∀ n, P747109860919578023.a n = A001515 n

end A001515

/-! ## A001515.P12585312655536388028

`A144505(∑[n+1])`
-/

namespace A001515.P12585312655536388028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144505 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001515.P12585312655536388028

namespace A001515

/-- `A144505(∑[n+1])` -/
def P12585312655536388028.Spec : Prop :=
  ∀ n, P12585312655536388028.a n = A001515 n

end A001515

/-!
# A001516: Bessel polynomial {y_n}''(1).

The programs for A001516, there is no canonical definition to state claims against.
-/

/-! ## A001516.P8539511224759071090

`2*A144659(n)`
-/

namespace A001516.P8539511224759071090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A144659 n

end

end A001516.P8539511224759071090

/-! ## A001516.P2581694964965941299

`6*A144507(n+3)`
-/

namespace A001516.P2581694964965941299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A144507 (n + 3)

end

end A001516.P2581694964965941299

/-! ## A001516.P827602777164165491

`A144659(gcd(n, n))+A144659(n)`
-/

namespace A001516.P827602777164165491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144659 (Nat.gcd n n) + A144659 n

end

end A001516.P827602777164165491

/-! ## A001516.P15901643518371430251

`A144659(A028310(n))+A144659(n)`
-/

namespace A001516.P15901643518371430251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144659 (A028310 n).toNat + A144659 n

end

end A001516.P15901643518371430251

/-! ## A001516.P2009381829483177293

`A144659(A033619(n+1))+A144659(n)`
-/

namespace A001516.P2009381829483177293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144659 (A033619 (n + 1)).toNat + A144659 n

end

end A001516.P2009381829483177293

/-! ## A001516.P5887719134764191643

`A144659(A130734(n+1))+A144659(n)`
-/

namespace A001516.P5887719134764191643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144659 (A130734 (n + 1)).toNat + A144659 n

end

end A001516.P5887719134764191643

/-! ## A001516.P9178514236635081969

`A144659(n)+A144659(n)%A001518(n)`
-/

namespace A001516.P9178514236635081969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144659 n + Int.tmod (A144659 n) (A001518 n)

end

end A001516.P9178514236635081969

/-!
# A001517: Bessel polynomials y_n(x) (see A001498) evaluated at 2.

The programs for A001517, the canonical program `A001517.P12125180970183693212` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001517 has offset 0).

The definition of A001517 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001517.P7722131292798338487

`∑{#}[n, C(n, #)*C(n+#, #)*#!]`
-/

namespace A001517.P7722131292798338487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose (n + k) k * Nat.factorial k

end

end A001517.P7722131292798338487

namespace A001517

/-- `∑{#}[n, C(n, #)*C(n+#, #)*#!]` -/
def P7722131292798338487.Spec : Prop :=
  ∀ n, (P7722131292798338487.a n : ℤ) = A001517 n

end A001517

/-! ## A001517.P12125180970183693212

`(4*n-2)*a(n-1)+a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001517

/-- `(4*n-2)*a(n-1)+a(n-2)` -/
def P12125180970183693212.Spec : Prop :=
  ∀ n, P12125180970183693212.a n = A001517 n

theorem P12125180970183693212.correct : P12125180970183693212.Spec := by
  intro n
  simp only [A001517]

end A001517

/-! ## A001517.P420589418197921782

`∑{#}[n, (n+#)!/(#!*(n-#)!)]`
-/

namespace A001517.P420589418197921782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial (n + k) : ℚ) / (Nat.factorial k * Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ)

end

end A001517.P420589418197921782

namespace A001517

/-- `∑{#}[n, (n+#)!/(#!*(n-#)!)]` -/
def P420589418197921782.Spec : Prop :=
  ∀ n, P420589418197921782.a n = (A001517 n : ℚ)

end A001517

/-! ## A001517.P15556085603659186543

`a(n-2)-(2-4*n)*a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A001517.P15556085603659186543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) - (2 - (4 * n : ℤ)) * a (n - 1)

end

end A001517.P15556085603659186543

namespace A001517

/-- `a(n-2)-(2-4*n)*a(n-1)` -/
def P15556085603659186543.Spec : Prop :=
  ∀ n, P15556085603659186543.a n = A001517 n

end A001517

/-! ## A001517.P12015698360964619192

`record[A316773(n)]`
-/

namespace A001517.P12015698360964619192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316773 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001517.P12015698360964619192

namespace A001517

/-- `record[A316773(n)]` -/
def P12015698360964619192.Spec : Prop :=
  ∀ n, P12015698360964619192.a n = A001517 n

end A001517

/-! ## A001517.P18193822387481460043

`A080893(n+1)`
-/

namespace A001517.P18193822387481460043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080893 (n + 1)

end

end A001517.P18193822387481460043

namespace A001517

/-- `A080893(n+1)` -/
def P18193822387481460043.Spec : Prop :=
  ∀ n, P18193822387481460043.a n = A001517 n

end A001517

/-! ## A001517.P9401042585572480390

`A113873(3*n)`
-/

namespace A001517.P9401042585572480390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113873 (3 * n)

end

end A001517.P9401042585572480390

namespace A001517

/-- `A113873(3*n)` -/
def P9401042585572480390.Spec : Prop :=
  ∀ n, P9401042585572480390.a n = A001517 n

end A001517

/-! ## A001517.P16846766752245159835

`A316773(∑[n+1])`
-/

namespace A001517.P16846766752245159835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316773 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001517.P16846766752245159835

namespace A001517

/-- `A316773(∑[n+1])` -/
def P16846766752245159835.Spec : Prop :=
  ∀ n, P16846766752245159835.a n = A001517 n

end A001517

/-! ## A001517.P90806204691252886

`2*A278070(n)-a(n-1)` with `a(0)=1`
-/

namespace A001517.P90806204691252886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A278070 n - a (n - 1)

end

end A001517.P90806204691252886

namespace A001517

/-- `2*A278070(n)-a(n-1)` -/
def P90806204691252886.Spec : Prop :=
  ∀ n, P90806204691252886.a n = A001517 n

end A001517

/-! ## A001517.P7737011199701177344

`ratio[A080893(n)]*A080893(n)`
-/

namespace A001517.P7737011199701177344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080893 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A080893 n : ℚ)

end

end A001517.P7737011199701177344

namespace A001517

/-- `ratio[A080893(n)]*A080893(n)` -/
def P7737011199701177344.Spec : Prop :=
  ∀ n, P7737011199701177344.a n = (A001517 n : ℚ)

end A001517

/-!
# A001518: Bessel polynomial y_n(3).

The programs for A001518, the canonical program `A001518.P11161519913064035911` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001518 has offset 0).

The definition of A001518 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001518.P11161519913064035911

`3*(2*n-1)*a(n-1)+a(n-2)` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001518

/-- `3*(2*n-1)*a(n-1)+a(n-2)` -/
def P11161519913064035911.Spec : Prop :=
  ∀ n, P11161519913064035911.a n = A001518 n

theorem P11161519913064035911.correct : P11161519913064035911.Spec := by
  intro n
  simp only [A001518]

end A001518

/-!
# A001519: a(n) = 3*a(n-1) - a(n-2) for n >= 2, with a(0) = a(1) = 1.

The programs for A001519, the canonical program `A001519.P3024448327137573148` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001519 has offset 0).

The definition of A001519 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-a(n-2)` (program `A001519.P3024448327137573148`, by `A001519.P3024448327137573148.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001519.P10040205949304240524

`ogf((1-2x)/(1-3x+x^2))`
-/

namespace A001519.P10040205949304240524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, -3, 1] n

end

end A001519.P10040205949304240524

namespace A001519

/-- `ogf((1-2x)/(1-3x+x^2))` -/
def P10040205949304240524.Spec : Prop :=
  ∀ n, P10040205949304240524.a n = A001519 n

/-- Found by the tactic `generating_function`. -/
theorem P10040205949304240524.correct : P10040205949304240524.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001519, Nat.add_sub_cancel, A001519.P10040205949304240524.a, A001519.P3024448327137573148.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001519

/-! ## A001519.P3024448327137573148

`3*a(n-1)-a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001519

/-- `3*a(n-1)-a(n-2)` -/
def P3024448327137573148.Spec : Prop :=
  ∀ n, P3024448327137573148.a n = A001519 n

theorem P3024448327137573148.correct : P3024448327137573148.Spec := by
  intro n
  simp only [A001519]

end A001519

/-! ## A001519.P4127049120401798796

`A001906(n+1)-2*A001906(n)`
-/

namespace A001519.P4127049120401798796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) - 2 * A001906 n

end

end A001519.P4127049120401798796

namespace A001519

/-- `A001906(n+1)-2*A001906(n)` -/
def P4127049120401798796.Spec : Prop :=
  ∀ n, P4127049120401798796.a n = A001519 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4127049120401798796.correct : P4127049120401798796.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001519] [A001519.P4127049120401798796.a, A001519.P3024448327137573148.a] [A001906, A001906.P15149022156944616941.a]

end A001519

/-! ## A001519.P11573080728973904674

`(A000032(2*n)-A000045(2*n))/2`
-/

namespace A001519.P11573080728973904674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (2 * n) - A000045 (2 * n) : ℚ) / 2

end

end A001519.P11573080728973904674

namespace A001519

/-- `(A000032(2*n)-A000045(2*n))/2` -/
def P11573080728973904674.Spec : Prop :=
  ∀ n, P11573080728973904674.a n = (A001519 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11573080728973904674.correct : P11573080728973904674.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001519] [A001519.P11573080728973904674.a, A001519.P3024448327137573148.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A001519

/-! ## A001519.P15942352073235330870

`floor(ϕ²*a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A001519.P15942352073235330870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌊Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌋

end

end A001519.P15942352073235330870

namespace A001519

/-- `floor(ϕ²*a(n-1))` -/
def P15942352073235330870.Spec : Prop :=
  ∀ n, P15942352073235330870.a n = A001519 n

end A001519

/-! ## A001519.P666297215598002704

`round(ϕ²*a(n-1))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A001519.P666297215598002704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 * (a (n - 1) : ℝ))

end

end A001519.P666297215598002704

namespace A001519

/-- `round(ϕ²*a(n-1))` -/
def P666297215598002704.Spec : Prop :=
  ∀ n, P666297215598002704.a n = A001519 n

end A001519

/-! ## A001519.P7861087702882315061

`floor(ϕ*ϕ*a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A001519.P7861087702882315061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌊Real.goldenRatio * (Real.goldenRatio * (a (n - 1) : ℝ))⌋

end

end A001519.P7861087702882315061

namespace A001519

/-- `floor(ϕ*ϕ*a(n-1))` -/
def P7861087702882315061.Spec : Prop :=
  ∀ n, P7861087702882315061.a n = A001519 n

end A001519

/-! ## A001519.P9587700194588747173

`∑[ceil(ϕ²*a(n-1))]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A001519.P9587700194588747173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  ⌈Real.goldenRatio ^ 2 * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001519.P9587700194588747173

namespace A001519

/-- `∑[ceil(ϕ²*a(n-1))]` -/
def P9587700194588747173.Spec : Prop :=
  ∀ n, P9587700194588747173.a n = A001519 n

end A001519

/-! ## A001519.P15359238073798843049

`lcm(3, a(n-1))-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A001519.P15359238073798843049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (Int.lcm 3 (a (n - 1)) : ℤ) - a (n - 2)

end

end A001519.P15359238073798843049

namespace A001519

/-- `lcm(3, a(n-1))-a(n-2)` -/
def P15359238073798843049.Spec : Prop :=
  ∀ n, P15359238073798843049.a n = A001519 n

end A001519

/-! ## A001519.P7881001376888815319

`Δ[record[a(n-2)+2-a(n-1)]]` with `a(0)=1, a(1)=1`
-/

namespace A001519.P7881001376888815319
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  f2 (n - 2) + (2 - f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001519.P7881001376888815319

namespace A001519

/-- `Δ[record[a(n-2)+2-a(n-1)]]` -/
def P7881001376888815319.Spec : Prop :=
  ∀ n, P7881001376888815319.a n = A001519 n

end A001519

/-! ## A001519.P2032503381175300167

`a(n-1)+a(n-1)+a(n-1)-a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A001519.P2032503381175300167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - a (n - 2)))

end

end A001519.P2032503381175300167

namespace A001519

/-- `a(n-1)+a(n-1)+a(n-1)-a(n-2)` -/
def P2032503381175300167.Spec : Prop :=
  ∀ n, P2032503381175300167.a n = A001519 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2032503381175300167.correct : P2032503381175300167.Spec := by
  intro n
  simp only [A001519, Nat.add_sub_cancel, A001519.P2032503381175300167.a, A001519.P3024448327137573148.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001519

/-! ## A001519.P3593636741175642747

`a(n-1)-(a(n-2)-a(n-1)-a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A001519.P3593636741175642747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - (a (n - 2) - a (n - 1) - a (n - 1))

end

end A001519.P3593636741175642747

namespace A001519

/-- `a(n-1)-(a(n-2)-a(n-1)-a(n-1))` -/
def P3593636741175642747.Spec : Prop :=
  ∀ n, P3593636741175642747.a n = A001519 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3593636741175642747.correct : P3593636741175642747.Spec := by
  intro n
  simp only [A001519, Nat.add_sub_cancel, A001519.P3593636741175642747.a, A001519.P3024448327137573148.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001519

/-! ## A001519.P8353119104681395085

`A032908(n)-1`
-/

namespace A001519.P8353119104681395085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032908 n - 1

end

end A001519.P8353119104681395085

namespace A001519

/-- `A032908(n)-1` -/
def P8353119104681395085.Spec : Prop :=
  ∀ n, P8353119104681395085.a n = A001519 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8353119104681395085.correct : P8353119104681395085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001519] [A001519.P8353119104681395085.a, A001519.P3024448327137573148.a] [A032908, A032908.P15819255478356776617.a]

end A001519

/-! ## A001519.P15350897854169866635

`A212804(2*n)`
-/

namespace A001519.P15350897854169866635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (2 * n)

end

end A001519.P15350897854169866635

namespace A001519

/-- `A212804(2*n)` -/
def P15350897854169866635.Spec : Prop :=
  ∀ n, P15350897854169866635.a n = A001519 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15350897854169866635.correct : P15350897854169866635.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001519] [A001519.P15350897854169866635.a, A001519.P3024448327137573148.a] [A212804, A212804.P11720252403142705008.a]

end A001519

/-! ## A001519.P9543888370532364654

`A247309(3*n)`
-/

namespace A001519.P9543888370532364654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247309 (3 * n)

end

end A001519.P9543888370532364654

namespace A001519

/-- `A247309(3*n)` -/
def P9543888370532364654.Spec : Prop :=
  ∀ n, P9543888370532364654.a n = A001519 n

end A001519

/-! ## A001519.P4666909526853938222

`A247049(6*n)`
-/

namespace A001519.P4666909526853938222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247049 (6 * n)

end

end A001519.P4666909526853938222

namespace A001519

/-- `A247049(6*n)` -/
def P4666909526853938222.Spec : Prop :=
  ∀ n, P4666909526853938222.a n = A001519 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4666909526853938222.correct : P4666909526853938222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001519] [A001519.P4666909526853938222.a, A001519.P3024448327137573148.a] [A247049, A247049.P13080191214481174710.a]

end A001519

/-! ## A001519.P9085962276995718108

`Δ[A078024(2*n)]`
-/

namespace A001519.P9085962276995718108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078024 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001519.P9085962276995718108

namespace A001519

/-- `Δ[A078024(2*n)]` -/
def P9085962276995718108.Spec : Prop :=
  ∀ n, P9085962276995718108.a n = A001519 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9085962276995718108.correct : P9085962276995718108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001519] [A001519.P9085962276995718108.f1, A001519.P9085962276995718108.a, A001519.P3024448327137573148.a] [A078024, A078024.P4218849441744300319.a]

end A001519

/-! ## A001519.P9068192483315428845

`A293064(n+1)+1`
-/

namespace A001519.P9068192483315428845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293064 (n + 1) + 1

end

end A001519.P9068192483315428845

namespace A001519

/-- `A293064(n+1)+1` -/
def P9068192483315428845.Spec : Prop :=
  ∀ n, P9068192483315428845.a n = A001519 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9068192483315428845.correct : P9068192483315428845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001519] [A001519.P9068192483315428845.a, A001519.P3024448327137573148.a] [A293064, A293064.P2457053488063224355.a]

end A001519

/-! ## A001519.P15261279856301873479

`A119282(2*n)+1`
-/

namespace A001519.P15261279856301873479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119282 (2 * n) + 1

end

end A001519.P15261279856301873479

namespace A001519

/-- `A119282(2*n)+1` -/
def P15261279856301873479.Spec : Prop :=
  ∀ n, P15261279856301873479.a n = A001519 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15261279856301873479.correct : P15261279856301873479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001519] [A001519.P15261279856301873479.a, A001519.P3024448327137573148.a] [A119282, A119282.P657726413145377931.a]

end A001519

/-!
# A001520: a(n) = (6*n+1)*(6*n+3)*(6*n+5).

The programs for A001520, the canonical program `A001520.P13270336560716681699` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001520 has offset 0).

The definition of A001520 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(6*n+1)*(6*n+3)*(6*n+5)` (program `A001520.P13270336560716681699`, by `A001520.P13270336560716681699.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001520.P4842971856655947551

`ogf((15+633x+633x^2+15x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A001520.P4842971856655947551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [15, 633, 633, 15] [1, -4, 6, -4, 1] n

end

end A001520.P4842971856655947551

namespace A001520

/-- `ogf((15+633x+633x^2+15x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P4842971856655947551.Spec : Prop :=
  ∀ n, P4842971856655947551.a n = A001520 n

/-- Found by the tactic `generating_function`. -/
theorem P4842971856655947551.correct : P4842971856655947551.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001520, Nat.add_sub_cancel, A001520.P4842971856655947551.a, A001520.P13270336560716681699.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001520

/-! ## A001520.P13270336560716681699

`(6*n+1)*(6*n+3)*(6*n+5)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001520

/-- `(6*n+1)*(6*n+3)*(6*n+5)` -/
def P13270336560716681699.Spec : Prop :=
  ∀ n, (P13270336560716681699.a n : ℤ) = A001520 n

theorem P13270336560716681699.correct : P13270336560716681699.Spec := by
  intro n
  simp only [A001520]

end A001520

/-! ## A001520.P12908440457161000808

`lcm(A001513(n), A016945(n))`
-/

namespace A001520.P12908440457161000808
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001513 n) (A016945 n)

end

end A001520.P12908440457161000808

namespace A001520

/-- `lcm(A001513(n), A016945(n))` -/
def P12908440457161000808.Spec : Prop :=
  ∀ n, (P12908440457161000808.a n : ℤ) = A001520 n

end A001520

/-! ## A001520.P7785684148530498101

`A016947(n)-A073762(n+1)`
-/

namespace A001520.P7785684148530498101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016947 n - A073762 (n + 1)

end

end A001520.P7785684148530498101

namespace A001520

/-- `A016947(n)-A073762(n+1)` -/
def P7785684148530498101.Spec : Prop :=
  ∀ n, P7785684148530498101.a n = A001520 n

/-- Found by the tactic `unfold_references`. -/
theorem P7785684148530498101.correct : P7785684148530498101.Spec := by
  intro n
  simp only [A001520, Nat.add_sub_cancel, A001520.P7785684148530498101.a, A001520.P13270336560716681699.a, A016947, A016947.P4365293070950782915.a, A073762, A073762.P2466953430987671134.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001520

/-! ## A001520.P15821640735414374732

`A016947(n)-Δ[A158463(n)]`
-/

namespace A001520.P15821640735414374732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016947 n - (f1 (n + 1) - f1 n)

end

end A001520.P15821640735414374732

namespace A001520

/-- `A016947(n)-Δ[A158463(n)]` -/
def P15821640735414374732.Spec : Prop :=
  ∀ n, P15821640735414374732.a n = A001520 n

/-- Found by the tactic `unfold_references`. -/
theorem P15821640735414374732.correct : P15821640735414374732.Spec := by
  intro n
  simp only [A001520, Nat.add_sub_cancel, A001520.P15821640735414374732.f1, A001520.P15821640735414374732.a, A001520.P13270336560716681699.a, A016947, A016947.P4365293070950782915.a, A158463, A158463.P7007655217700314725.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001520

/-! ## A001520.P13888352808758807312

`record[A047270(n+1)*A142599(n+1)]`
-/

namespace A001520.P13888352808758807312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047270 (n + 1) * A142599 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001520.P13888352808758807312

namespace A001520

/-- `record[A047270(n+1)*A142599(n+1)]` -/
def P13888352808758807312.Spec : Prop :=
  ∀ n, P13888352808758807312.a n = A001520 n

end A001520

/-! ## A001520.P8434362769850956963

`A061550(3*n)`
-/

namespace A001520.P8434362769850956963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061550 (3 * n)

end

end A001520.P8434362769850956963

namespace A001520

/-- `A061550(3*n)` -/
def P8434362769850956963.Spec : Prop :=
  ∀ n, P8434362769850956963.a n = A001520 n

/-- Found by the tactic `unfold_references`. -/
theorem P8434362769850956963.correct : P8434362769850956963.Spec := by
  intro n
  simp only [A001520, Nat.add_sub_cancel, A001520.P8434362769850956963.a, A001520.P13270336560716681699.a, A061550, A061550.P11575397276040476215.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001520

/-! ## A001520.P14878264028182476133

`A370912(4*n+2*n+1)`
-/

namespace A001520.P14878264028182476133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370912 (4 * n + (2 * n + 1))

end

end A001520.P14878264028182476133

namespace A001520

/-- `A370912(4*n+2*n+1)` -/
def P14878264028182476133.Spec : Prop :=
  ∀ n, P14878264028182476133.a n = A001520 n

/-- Found by the tactic `unfold_references`. -/
theorem P14878264028182476133.correct : P14878264028182476133.Spec := by
  intro n
  simp only [A001520, Nat.add_sub_cancel, A001520.P14878264028182476133.a, A001520.P13270336560716681699.a, A370912, A370912.P13249200892205574452.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001520

/-! ## A001520.P312263369536737041

`A121670(6*n+3)-(6*n+3)`
-/

namespace A001520.P312263369536737041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121670 (6 * n + 3) - (6 * n + 3 : ℤ)

end

end A001520.P312263369536737041

namespace A001520

/-- `A121670(6*n+3)-(6*n+3)` -/
def P312263369536737041.Spec : Prop :=
  ∀ n, P312263369536737041.a n = A001520 n

/-- Found by the tactic `unfold_references`. -/
theorem P312263369536737041.correct : P312263369536737041.Spec := by
  intro n
  simp only [A001520, Nat.add_sub_cancel, A001520.P312263369536737041.a, A001520.P13270336560716681699.a, A121670, A121670.P867872710961214995.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001520

/-! ## A001520.P16769425799431734268

`lcm(6*n+3, A171621(6*n+3))`
-/

namespace A001520.P16769425799431734268
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (6 * n + 3 : ℤ) (A171621 (6 * n + 3))

end

end A001520.P16769425799431734268

namespace A001520

/-- `lcm(6*n+3, A171621(6*n+3))` -/
def P16769425799431734268.Spec : Prop :=
  ∀ n, (P16769425799431734268.a n : ℤ) = A001520 n

end A001520

/-! ## A001520.P17905153664532494285

`A090197(A016921(n))+A016921(2*n)`
-/

namespace A001520.P17905153664532494285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090197 (A016921 n).toNat + A016921 (2 * n)

end

end A001520.P17905153664532494285

namespace A001520

/-- `A090197(A016921(n))+A016921(2*n)` -/
def P17905153664532494285.Spec : Prop :=
  ∀ n, P17905153664532494285.a n = A001520 n

end A001520

/-! ## A001520.P15611673168662262808

`record[A061037(A068219(n+1))*A068219(n+1)]`
-/

namespace A001520.P15611673168662262808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061037 (A068219 (n + 1)).toNat * A068219 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001520.P15611673168662262808

namespace A001520

/-- `record[A061037(A068219(n+1))*A068219(n+1)]` -/
def P15611673168662262808.Spec : Prop :=
  ∀ n, P15611673168662262808.a n = A001520 n

end A001520

/-! ## A001520.P3659743709730014125

`A034828(12*n+6)-A073762(n+1)`
-/

namespace A001520.P3659743709730014125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034828 (12 * n + 6) - A073762 (n + 1)

end

end A001520.P3659743709730014125

namespace A001520

/-- `A034828(12*n+6)-A073762(n+1)` -/
def P3659743709730014125.Spec : Prop :=
  ∀ n, P3659743709730014125.a n = A001520 n

end A001520

/-!
# A001521: a(1) = 1; thereafter a(n+1) = floor(sqrt(2*a(n)*(a(n)+1))).

The programs for A001521, the canonical program `A001521.P14387190889647212559` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001521 has offset 1).

The definition of A001521 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 663 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001521.P18329163047749545198

`∑[round(2^(n/2-1))]`
-/

namespace A001521.P18329163047749545198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℝ) ^ ((n : ℚ) / 2 - 1 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001521.P18329163047749545198

namespace A001521

/-- `∑[round(2^(n/2-1))]` -/
def P18329163047749545198.Spec : Prop :=
  ∀ n, P18329163047749545198.a n = A001521 (n + 1)

end A001521

/-! ## A001521.P17091045243735365787

`A116601(n+1)+A017912(n)`
-/

namespace A001521.P17091045243735365787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116601 (n + 1) + A017912 n

end

end A001521.P17091045243735365787

namespace A001521

/-- `A116601(n+1)+A017912(n)` -/
def P17091045243735365787.Spec : Prop :=
  ∀ n, P17091045243735365787.a n = A001521 (n + 1)

end A001521

/-! ## A001521.P14387190889647212559

`floor(A017910(n)+A017910(n+1)/2)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A001521

/-- `floor(A017910(n)+A017910(n+1)/2)` -/
def P14387190889647212559.Spec : Prop :=
  ∀ n, P14387190889647212559.a n = A001521 (n + 1)

theorem P14387190889647212559.correct : P14387190889647212559.Spec := by
  intro n
  simp only [A001521, Nat.add_sub_cancel]

end A001521

/-! ## A001521.P6329311721066171521

`floor(A091522(n+1)/3)`
-/

namespace A001521.P6329311721066171521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A091522 (n + 1) : ℚ) / 3⌋

end

end A001521.P6329311721066171521

namespace A001521

/-- `floor(A091522(n+1)/3)` -/
def P6329311721066171521.Spec : Prop :=
  ∀ n, P6329311721066171521.a n = A001521 (n + 1)

end A001521

/-! ## A001521.P520305058627839684

`floor(A091523(n+1)/5)`
-/

namespace A001521.P520305058627839684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A091523 (n + 1) : ℚ) / 5⌋

end

end A001521.P520305058627839684

namespace A001521

/-- `floor(A091523(n+1)/5)` -/
def P520305058627839684.Spec : Prop :=
  ∀ n, P520305058627839684.a n = A001521 (n + 1)

end A001521

/-! ## A001521.P12275784652551236198

`floor(2*sqrt(C(a(n-1)+1, 2)))` with `a(0)=1`
-/

namespace A001521.P12275784652551236198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊2 * Real.sqrt (Nat.choose (a (n - 1) + 1).toNat 2 : ℝ)⌋

end

end A001521.P12275784652551236198

namespace A001521

/-- `floor(2*sqrt(C(a(n-1)+1, 2)))` -/
def P12275784652551236198.Spec : Prop :=
  ∀ n, P12275784652551236198.a n = A001521 (n + 1)

end A001521

/-! ## A001521.P7067211442527415367

`floor(sqrt(2*(a(n-1)+a(n-1)²)))` with `a(0)=1`
-/

namespace A001521.P7067211442527415367
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.sqrt (2 * (a (n - 1) + a (n - 1) ^ 2))

end

end A001521.P7067211442527415367

namespace A001521

/-- `floor(sqrt(2*(a(n-1)+a(n-1)²)))` -/
def P7067211442527415367.Spec : Prop :=
  ∀ n, (P7067211442527415367.a n : ℤ) = A001521 (n + 1)

end A001521

/-! ## A001521.P18011081855517090329

`A191432(∑[n]+1)`
-/

namespace A001521.P18011081855517090329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191432 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A001521.P18011081855517090329

namespace A001521

/-- `A191432(∑[n]+1)` -/
def P18011081855517090329.Spec : Prop :=
  ∀ n, P18011081855517090329.a n = A001521 (n + 1)

end A001521

/-!
# A001522: Number of n-stacks with strictly receding walls, or the number of Type A partitions of n in the sense of Auluck (1951).

The programs for A001522, there is no canonical definition to state claims against.
-/

/-! ## A001522.P3387660510346485836

`A000041(n)-A064428(n)%A000041(n)`
-/

namespace A001522.P3387660510346485836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - Int.tmod (A064428 n) (A000041 n)

end

end A001522.P3387660510346485836

/-! ## A001522.P17851344477389443386

`A035363(2*n)-A064428(A028310(n))`
-/

namespace A001522.P17851344477389443386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n) - A064428 (A028310 n).toNat

end

end A001522.P17851344477389443386

/-! ## A001522.P12885475909663235267

`A300788(abs(1-2*n))`
-/

namespace A001522.P12885475909663235267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300788 |1 - (2 * n : ℤ)|.toNat

end

end A001522.P12885475909663235267

/-! ## A001522.P3275253094882448979

`A188674(n)+A374782(n)-A064428(n)`
-/

namespace A001522.P3275253094882448979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188674 n + (A374782 n - A064428 n)

end

end A001522.P3275253094882448979

/-! ## A001522.P12659602283262633831

`A064428(n)+A188674(n)-A188674(n+1)`
-/

namespace A001522.P12659602283262633831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064428 n + (A188674 n - A188674 (n + 1))

end

end A001522.P12659602283262633831

/-! ## A001522.P6952615109899791

`A352833(abs(1-n)+n+2)`
-/

namespace A001522.P6952615109899791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352833 (|1 - (n : ℤ)| + (n + 2 : ℤ)).toNat

end

end A001522.P6952615109899791

/-! ## A001522.P10221335191954679319

`A352833(2*n+1)+A000007(n)`
-/

namespace A001522.P10221335191954679319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352833 (2 * n + 1) + A000007 n

end

end A001522.P10221335191954679319

/-! ## A001522.P15194942177941007266

`A114088(A058331(n))`
-/

namespace A001522.P15194942177941007266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114088 (A058331 n).toNat

end

end A001522.P15194942177941007266

/-! ## A001522.P17693997852300517345

`A396143(4*∑[n])`
-/

namespace A001522.P17693997852300517345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396143 (4 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A001522.P17693997852300517345

/-!
# A001523: Number of stacks, or planar partitions of n; also number of weakly unimodal compositions of n.

The programs for A001523, there is no canonical definition to state claims against.
-/

/-! ## A001523.P8159058403085143874

`A000007(n)+A006330(n)-A114921(n)`
-/

namespace A001523.P8159058403085143874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A006330 n - A114921 n)

end

end A001523.P8159058403085143874

/-! ## A001523.P10307528081356024733

`A000712(n)+A006330(n)*A057428(n)`
-/

namespace A001523.P10307528081356024733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n + A006330 n * A057428 n

end

end A001523.P10307528081356024733

/-! ## A001523.P12586637589262617015

`A000712(n)-A006330(n)*A057427(n)`
-/

namespace A001523.P12586637589262617015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - A006330 n * A057427 n

end

end A001523.P12586637589262617015

/-! ## A001523.P6443751871535885900

`A342528(n-1)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A001523.P6443751871535885900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A342528 (n - 1) + a (n - 1)

end

end A001523.P6443751871535885900

/-! ## A001523.P10810633079609557582

`A011782(n)-A115981(n)`
-/

namespace A001523.P10810633079609557582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A115981 n

end

end A001523.P10810633079609557582

/-! ## A001523.P5652215667183236562

`A332726(n)+A332727(n)-A115981(n)`
-/

namespace A001523.P5652215667183236562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332726 n + (A332727 n - A115981 n)

end

end A001523.P5652215667183236562

/-! ## A001523.P9084251265697709431

`A332836(n)+A332871(n)-A115981(n)`
-/

namespace A001523.P9084251265697709431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332836 n + (A332871 n - A115981 n)

end

end A001523.P9084251265697709431

/-! ## A001523.P14087448335451088711

`A335470(n)+A335471(n)-A115981(n)`
-/

namespace A001523.P14087448335451088711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335470 n + (A335471 n - A115981 n)

end

end A001523.P14087448335451088711

/-! ## A001523.P7145818046937448248

`A000712(n)-and(A000225(n), A006330(n))`
-/

namespace A001523.P7145818046937448248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - Int.land (A000225 n) (A006330 n)

end

end A001523.P7145818046937448248

/-! ## A001523.P12457292702096725383

`A006330(n)-and(A000225(n), A114921(n))`
-/

namespace A001523.P12457292702096725383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006330 n - Int.land (A000225 n) (A114921 n)

end

end A001523.P12457292702096725383

/-! ## A001523.P11586199719620901787

`A335472(n)+A335473(n)-A115981(n)`
-/

namespace A001523.P11586199719620901787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335472 n + (A335473 n - A115981 n)

end

end A001523.P11586199719620901787

/-! ## A001523.P8020861554861105686

`A059623(∑[n]+1)`
-/

namespace A001523.P8020861554861105686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059623 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A001523.P8020861554861105686

/-!
# A001524: Number of stacks, or arrangements of n pennies in contiguous rows, each touching 2 in row below.

The programs for A001524, there is no canonical definition to state claims against.
-/

/-! ## A001524.P11242473919745082008

`A143184(1+abs(1-n))-A340659(n)`
-/

namespace A001524.P11242473919745082008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143184 (1 + |1 - (n : ℤ)|).toNat - A340659 n

end

end A001524.P11242473919745082008

/-! ## A001524.P7881209315365197426

`A000007(n)+A143184(n)-A340659(n)`
-/

namespace A001524.P7881209315365197426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A143184 n - A340659 n)

end

end A001524.P7881209315365197426

/-! ## A001524.P9061985897306428152

`gcd(A143184(n)-A340659(n), A130706(n))`
-/

namespace A001524.P9061985897306428152
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A143184 n - A340659 n) (A130706 n)

end

end A001524.P9061985897306428152

/-! ## A001524.P6191466551963723285

`A036987(2*n)+A143184(n)-A340659(n)`
-/

namespace A001524.P6191466551963723285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (2 * n) + (A143184 n - A340659 n)

end

end A001524.P6191466551963723285

/-! ## A001524.P6683221023163046023

`and(1, A055932(n+1))+A143184(n)-A340659(n)`
-/

namespace A001524.P6683221023163046023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A055932 (n + 1)) + (A143184 n - A340659 n)

end

end A001524.P6683221023163046023

/-!
# A001525: a(n) = (3n)!/(3!n!).

The programs for A001525, the canonical program `A001525.P3295657892788346840` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001525 has offset 1).

The definition of A001525 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001525.P3295657892788346840

`(3*(n+1))!/(3!*(n+1)!)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001525

/-- `(3*(n+1))!/(3!*(n+1)!)` -/
def P3295657892788346840.Spec : Prop :=
  ∀ n, P3295657892788346840.a n = (A001525 (n + 1) : ℚ)

end A001525

/-! ## A001525.P9262260061491112204

`3*(3*n+1)*(3*n+2)*a(n-1)` with `a(0)=1`
-/

namespace A001525.P9262260061491112204
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * ((3 * n + 1) * ((3 * n + 2) * a (n - 1)))

end

end A001525.P9262260061491112204

namespace A001525

/-- `3*(3*n+1)*(3*n+2)*a(n-1)` -/
def P9262260061491112204.Spec : Prop :=
  ∀ n, (P9262260061491112204.a n : ℤ) = A001525 (n + 1)

end A001525

/-! ## A001525.P10474704163580040105

`A355990(3*(n+1))`
-/

namespace A001525.P10474704163580040105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355990 (3 * (n + 1))

end

end A001525.P10474704163580040105

namespace A001525

/-- `A355990(3*(n+1))` -/
def P10474704163580040105.Spec : Prop :=
  ∀ n, P10474704163580040105.a n = A001525 (n + 1)

end A001525

/-! ## A001525.P6970509384753705936

`A093434(n+1)/3`
-/

namespace A001525.P6970509384753705936
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093434 (n + 1) : ℚ) / 3

end

end A001525.P6970509384753705936

namespace A001525

/-- `A093434(n+1)/3` -/
def P6970509384753705936.Spec : Prop :=
  ∀ n, P6970509384753705936.a n = (A001525 (n + 1) : ℚ)

end A001525

/-! ## A001525.P2748030730436284689

`A064350(n+1)/6`
-/

namespace A001525.P2748030730436284689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064350 (n + 1) : ℚ) / 6

end

end A001525.P2748030730436284689

namespace A001525

/-- `A064350(n+1)/6` -/
def P2748030730436284689.Spec : Prop :=
  ∀ n, P2748030730436284689.a n = (A001525 (n + 1) : ℚ)

end A001525

/-!
# A001526: a(n) = (7*n+1)*(7*n+6).

The programs for A001526, the canonical program `A001526.P12617765537680755072` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001526 has offset 0).

The definition of A001526 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7*n+1)*(7*n+6)` (program `A001526.P12617765537680755072`, by `A001526.P12617765537680755072.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001526.P10536274130935233496

`98*n+a(n-1)` with `a(0)=6`
-/

namespace A001526.P10536274130935233496
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6] fun n a =>
  98 * n + a (n - 1)

end

end A001526.P10536274130935233496

namespace A001526

/-- `98*n+a(n-1)` -/
def P10536274130935233496.Spec : Prop :=
  ∀ n, (P10536274130935233496.a n : ℤ) = A001526 n

/-- Found by the tactic `induction_first_order`. -/
theorem P10536274130935233496.correct : P10536274130935233496.Spec := by
  intro n
  induction n with
  | zero => simp [A001526, A001526.P10536274130935233496.a, A001526.P12617765537680755072.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A001526, Nat.add_sub_cancel, A001526.P10536274130935233496.a, A001526.P12617765537680755072.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A001526

/-! ## A001526.P16922969987230285788

`ogf((6+86x+6x^2)/(1-3x+3x^2-x^3))`
-/

namespace A001526.P16922969987230285788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 86, 6] [1, -3, 3, -1] n

end

end A001526.P16922969987230285788

namespace A001526

/-- `ogf((6+86x+6x^2)/(1-3x+3x^2-x^3))` -/
def P16922969987230285788.Spec : Prop :=
  ∀ n, P16922969987230285788.a n = A001526 n

/-- Found by the tactic `generating_function`. -/
theorem P16922969987230285788.correct : P16922969987230285788.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001526, Nat.add_sub_cancel, A001526.P16922969987230285788.a, A001526.P12617765537680755072.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001526

/-! ## A001526.P12617765537680755072

`(7*n+1)*(7*n+6)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001526

/-- `(7*n+1)*(7*n+6)` -/
def P12617765537680755072.Spec : Prop :=
  ∀ n, (P12617765537680755072.a n : ℤ) = A001526 n

theorem P12617765537680755072.correct : P12617765537680755072.Spec := by
  intro n
  simp only [A001526]

end A001526

/-! ## A001526.P12327773198332698401

`98*C(n+1, 2)+6`
-/

namespace A001526.P12327773198332698401
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  98 * Nat.choose (n + 1) 2 + 6

end

end A001526.P12327773198332698401

namespace A001526

/-- `98*C(n+1, 2)+6` -/
def P12327773198332698401.Spec : Prop :=
  ∀ n, (P12327773198332698401.a n : ℤ) = A001526 n

/-- Found by the tactic `unfold_references`. -/
theorem P12327773198332698401.correct : P12327773198332698401.Spec := by
  intro n
  simp only [A001526, Nat.add_sub_cancel, A001526.P12327773198332698401.a, A001526.P12617765537680755072.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001526

/-! ## A001526.P11095732323414267216

`∑[a(n-1)+98]+6` with `a(0)=0`
-/

namespace A001526.P11095732323414267216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + 98

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 6

end

end A001526.P11095732323414267216

namespace A001526

/-- `∑[a(n-1)+98]+6` -/
def P11095732323414267216.Spec : Prop :=
  ∀ n, (P11095732323414267216.a n : ℤ) = A001526 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11095732323414267216.correct : P11095732323414267216.Spec := by
  sequence_tactic Tactics.keepers_merged [A001526] [A001526.P11095732323414267216.f1, A001526.P11095732323414267216.a, A001526.P12617765537680755072.a] []

end A001526

/-! ## A001526.P7515398312979606100

`A177060(n)-4`
-/

namespace A001526.P7515398312979606100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177060 n - 4

end

end A001526.P7515398312979606100

namespace A001526

/-- `A177060(n)-4` -/
def P7515398312979606100.Spec : Prop :=
  ∀ n, P7515398312979606100.a n = A001526 n

/-- Found by the tactic `unfold_references`. -/
theorem P7515398312979606100.correct : P7515398312979606100.Spec := by
  intro n
  simp only [A001526, Nat.add_sub_cancel, A001526.P7515398312979606100.a, A001526.P12617765537680755072.a, A177060, A177060.P646170667136550175.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001526

/-! ## A001526.P5385119316634583114

`A177071(n)-6`
-/

namespace A001526.P5385119316634583114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177071 n - 6

end

end A001526.P5385119316634583114

namespace A001526

/-- `A177071(n)-6` -/
def P5385119316634583114.Spec : Prop :=
  ∀ n, P5385119316634583114.a n = A001526 n

/-- Found by the tactic `unfold_references`. -/
theorem P5385119316634583114.correct : P5385119316634583114.Spec := by
  intro n
  simp only [A001526, Nat.add_sub_cancel, A001526.P5385119316634583114.a, A001526.P12617765537680755072.a, A177071, A177071.P183334433867899260.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001526

/-! ## A001526.P13433084594123412720

`A162942(n)+A061792(n)`
-/

namespace A001526.P13433084594123412720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162942 n + A061792 n

end

end A001526.P13433084594123412720

namespace A001526

/-- `A162942(n)+A061792(n)` -/
def P13433084594123412720.Spec : Prop :=
  ∀ n, P13433084594123412720.a n = A001526 n

end A001526

/-! ## A001526.P7243590906184221272

`A001533(n)-A389799(n+1)`
-/

namespace A001526.P7243590906184221272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001533 n - A389799 (n + 1)

end

end A001526.P7243590906184221272

namespace A001526

/-- `A001533(n)-A389799(n+1)` -/
def P7243590906184221272.Spec : Prop :=
  ∀ n, P7243590906184221272.a n = A001526 n

/-- Found by the tactic `unfold_references`. -/
theorem P7243590906184221272.correct : P7243590906184221272.Spec := by
  intro n
  simp only [A001526, Nat.add_sub_cancel, A001526.P7243590906184221272.a, A001526.P12617765537680755072.a, A001533, A001533.P14335588399281398662.a, A389799, A389799.P12456178853448985860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001526

/-! ## A001526.P6579645483816475626

`A158481(n+1)-A158066(n+1)`
-/

namespace A001526.P6579645483816475626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158481 (n + 1) - A158066 (n + 1)

end

end A001526.P6579645483816475626

namespace A001526

/-- `A158481(n+1)-A158066(n+1)` -/
def P6579645483816475626.Spec : Prop :=
  ∀ n, P6579645483816475626.a n = A001526 n

/-- Found by the tactic `unfold_references`. -/
theorem P6579645483816475626.correct : P6579645483816475626.Spec := by
  intro n
  simp only [A001526, Nat.add_sub_cancel, A001526.P6579645483816475626.a, A001526.P12617765537680755072.a, A158066, A158066.P2753047191672300220.a, A158481, A158481.P8766630387398262047.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001526

/-! ## A001526.P1887169107101444603

`A016993(n)+A016993(n)*A017041(n)`
-/

namespace A001526.P1887169107101444603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016993 n + A016993 n * A017041 n

end

end A001526.P1887169107101444603

namespace A001526

/-- `A016993(n)+A016993(n)*A017041(n)` -/
def P1887169107101444603.Spec : Prop :=
  ∀ n, P1887169107101444603.a n = A001526 n

/-- Found by the tactic `unfold_references`. -/
theorem P1887169107101444603.correct : P1887169107101444603.Spec := by
  intro n
  simp only [A001526, Nat.add_sub_cancel, A001526.P1887169107101444603.a, A001526.P12617765537680755072.a, A016993, A016993.P16783903167149097063.a, A017041, A017041.P2403978402019689245.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001526

/-! ## A001526.P11332571188584825335

`A017005(n)*A017053(n)-A017053(n)`
-/

namespace A001526.P11332571188584825335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017005 n * A017053 n - A017053 n

end

end A001526.P11332571188584825335

namespace A001526

/-- `A017005(n)*A017053(n)-A017053(n)` -/
def P11332571188584825335.Spec : Prop :=
  ∀ n, P11332571188584825335.a n = A001526 n

/-- Found by the tactic `unfold_references`. -/
theorem P11332571188584825335.correct : P11332571188584825335.Spec := by
  intro n
  simp only [A001526, Nat.add_sub_cancel, A001526.P11332571188584825335.a, A001526.P12617765537680755072.a, A017005, A017005.P14585839201288811509.a, A017053, A017053.P7458143650627556555.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001526

/-! ## A001526.P17020799020374841109

`A016993(n)*A017055(n)/A017054(n)`
-/

namespace A001526.P17020799020374841109
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016993 n * A017055 n : ℚ) / (A017054 n : ℚ)

end

end A001526.P17020799020374841109

namespace A001526

/-- `A016993(n)*A017055(n)/A017054(n)` -/
def P17020799020374841109.Spec : Prop :=
  ∀ n, P17020799020374841109.a n = (A001526 n : ℚ)

end A001526

/-! ## A001526.P14022046113568676337

`A016993(n)*A017057(n)/A017056(n)`
-/

namespace A001526.P14022046113568676337
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016993 n * A017057 n : ℚ) / (A017056 n : ℚ)

end

end A001526.P14022046113568676337

namespace A001526

/-- `A016993(n)*A017057(n)/A017056(n)` -/
def P14022046113568676337.Spec : Prop :=
  ∀ n, P14022046113568676337.a n = (A001526 n : ℚ)

end A001526

/-! ## A001526.P18362940569926014234

`A016993(n)*A017058(n)/A017057(n)`
-/

namespace A001526.P18362940569926014234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016993 n * A017058 n : ℚ) / (A017057 n : ℚ)

end

end A001526.P18362940569926014234

namespace A001526

/-- `A016993(n)*A017058(n)/A017057(n)` -/
def P18362940569926014234.Spec : Prop :=
  ∀ n, P18362940569926014234.a n = (A001526 n : ℚ)

end A001526

/-! ## A001526.P9062350444753339413

`A017030(n)-A017017(n+1)`
-/

namespace A001526.P9062350444753339413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017030 n - A017017 (n + 1)

end

end A001526.P9062350444753339413

namespace A001526

/-- `A017030(n)-A017017(n+1)` -/
def P9062350444753339413.Spec : Prop :=
  ∀ n, P9062350444753339413.a n = A001526 n

/-- Found by the tactic `unfold_references`. -/
theorem P9062350444753339413.correct : P9062350444753339413.Spec := by
  intro n
  simp only [A001526, Nat.add_sub_cancel, A001526.P9062350444753339413.a, A001526.P12617765537680755072.a, A017017, A017017.P16632027915442464889.a, A017030, A017030.P16321582997434012825.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001526

/-! ## A001526.P12241823884551935723

`A104675(7*n)`
-/

namespace A001526.P12241823884551935723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104675 (7 * n)

end

end A001526.P12241823884551935723

namespace A001526

/-- `A104675(7*n)` -/
def P12241823884551935723.Spec : Prop :=
  ∀ n, P12241823884551935723.a n = A001526 n

end A001526

/-! ## A001526.P11580570001608896592

`A028557(A016993(n))`
-/

namespace A001526.P11580570001608896592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028557 (A016993 n).toNat

end

end A001526.P11580570001608896592

namespace A001526

/-- `A028557(A016993(n))` -/
def P11580570001608896592.Spec : Prop :=
  ∀ n, P11580570001608896592.a n = A001526 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11580570001608896592.correct : P11580570001608896592.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001526] [A001526.P11580570001608896592.a, A001526.P12617765537680755072.a] [A016993, A016993.P16783903167149097063.a, A028557, A028557.P14629390258788046737.a]

end A001526

/-!
# A001527: a(n) = 2 * Sum_{i=0..n} C(2^n-1, i).

The programs for A001527, the canonical program `A001527.P4127342261488260909` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001527 has offset 0).

The definition of A001527 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*∑{#}[n, C(2^n-1, #)]` (program `A001527.P4127342261488260909`, by `A001527.P4127342261488260909.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001527.P4127342261488260909

`2*∑{#}[n, C(2^n-1, #)]`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001527

/-- `2*∑{#}[n, C(2^n-1, #)]` -/
def P4127342261488260909.Spec : Prop :=
  ∀ n, (P4127342261488260909.a n : ℤ) = A001527 n

theorem P4127342261488260909.correct : P4127342261488260909.Spec := by
  intro n
  simp only [A001527]

end A001527

/-! ## A001527.P17953493608188899469

`2*A046855(n)`
-/

namespace A001527.P17953493608188899469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A046855 n

end

end A001527.P17953493608188899469

namespace A001527

/-- `2*A046855(n)` -/
def P17953493608188899469.Spec : Prop :=
  ∀ n, P17953493608188899469.a n = A001527 n

/-- Found by the tactic `unfold_references`. -/
theorem P17953493608188899469.correct : P17953493608188899469.Spec := by
  intro n
  simp only [A001527, Nat.add_sub_cancel, A001527.P17953493608188899469.a, A001527.P4127342261488260909.f1, A001527.P4127342261488260909.a, A046855, A046855.P13873496689391215128.f1, A046855.P13873496689391215128.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001527

/-! ## A001527.P2044667416464540335

`A136556(n)+A066384(n)`
-/

namespace A001527.P2044667416464540335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136556 n + A066384 n

end

end A001527.P2044667416464540335

namespace A001527

/-- `A136556(n)+A066384(n)` -/
def P2044667416464540335.Spec : Prop :=
  ∀ n, P2044667416464540335.a n = A001527 n

end A001527

/-! ## A001527.P3933273858647845307

`A046855(n)+A046855(A256577(n))`
-/

namespace A001527.P3933273858647845307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046855 n + A046855 (A256577 n).toNat

end

end A001527.P3933273858647845307

namespace A001527

/-- `A046855(n)+A046855(A256577(n))` -/
def P3933273858647845307.Spec : Prop :=
  ∀ n, P3933273858647845307.a n = A001527 n

end A001527

/-! ## A001527.P14235991433725502985

`A046855(A004885(n+1))+A046855(n)`
-/

namespace A001527.P14235991433725502985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046855 (A004885 (n + 1)).toNat + A046855 n

end

end A001527.P14235991433725502985

namespace A001527

/-- `A046855(A004885(n+1))+A046855(n)` -/
def P14235991433725502985.Spec : Prop :=
  ∀ n, P14235991433725502985.a n = A001527 n

end A001527

/-!
# A001528: NPN-equivalence classes of switching functions of exactly n variables.

The programs for A001528, there is no canonical definition to state claims against.
-/

/-! ## A001528.P1623828802088813686

`A000618(n)-A317795(n)`
-/

namespace A001528.P1623828802088813686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000618 n - A317795 n

end

end A001528.P1623828802088813686

/-!
# A001529: Number of NPN-equivalence classes of threshold functions of n or fewer variables.

The programs for A001529, there is no canonical definition to state claims against.
-/

/-! ## A001529.P342862277359295666

`∑[A001530(n)]`
-/

namespace A001529.P342862277359295666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001530 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001529.P342862277359295666

/-! ## A001529.P3459297265800673710

`A001530(n)+a(A235049(n))` with `a(0)=1`
-/

namespace A001529.P3459297265800673710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001530 n + a (A235049 n).toNat

end

end A001529.P3459297265800673710

/-! ## A001529.P12729204609488054384

`or(A073757(n+1), A103221(A126201(n+1)))`
-/

namespace A001529.P12729204609488054384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A073757 (n + 1)) (A103221 (A126201 (n + 1)).toNat)

end

end A001529.P12729204609488054384

/-!
# A001530: NPN-equivalence classes of threshold functions of exactly n variables.

The programs for A001530, there is no canonical definition to state claims against.
-/

/-! ## A001530.P3129449941056545417

`Δ[A001529(A235049(n))%A001529(n)]`
-/

namespace A001530.P3129449941056545417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001529 (A235049 n).toNat) (A001529 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001530.P3129449941056545417

/-! ## A001530.P2113754071496150198

`A097755(A351437(n))`
-/

namespace A001530.P2113754071496150198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097755 (A351437 n).toNat

end

end A001530.P2113754071496150198

/-! ## A001530.P16691129743070642059

`A243866(xor(A244133(n), A380365(n)))`
-/

namespace A001530.P16691129743070642059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243866 (Int.xor (A244133 n) (A380365 n)).toNat

end

end A001530.P16691129743070642059

/-!
# A001532: Number of NP-equivalence classes of self-dual threshold functions of n or fewer variables; number of majority (i.e., decisive and weighted) games with n players.

The programs for A001532, there is no canonical definition to state claims against.
-/

/-! ## A001532.P10080694676749632337

`∑[A003184(1+n)]`
-/

namespace A001532.P10080694676749632337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003184 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001532.P10080694676749632337

/-! ## A001532.P17631440061628605511

`A003184(n+1)+a(A235049(n))` with `a(0)=1`
-/

namespace A001532.P17631440061628605511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003184 (n + 1) + a (A235049 n).toNat

end

end A001532.P17631440061628605511

/-!
# A001533: a(n) = (8*n+1)*(8*n+7).

The programs for A001533, the canonical program `A001533.P14335588399281398662` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001533 has offset 0).

The definition of A001533 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(8*n+1)*(8*n+7)` (program `A001533.P14335588399281398662`, by `A001533.P14335588399281398662.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001533.P17828855880961022348

`128*n+a(n-1)` with `a(0)=7`
-/

namespace A001533.P17828855880961022348
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7] fun n a =>
  128 * n + a (n - 1)

end

end A001533.P17828855880961022348

namespace A001533

/-- `128*n+a(n-1)` -/
def P17828855880961022348.Spec : Prop :=
  ∀ n, (P17828855880961022348.a n : ℤ) = A001533 n

/-- Found by the tactic `induction_first_order`. -/
theorem P17828855880961022348.correct : P17828855880961022348.Spec := by
  intro n
  induction n with
  | zero => simp [A001533, A001533.P17828855880961022348.a, A001533.P14335588399281398662.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A001533, Nat.add_sub_cancel, A001533.P17828855880961022348.a, A001533.P14335588399281398662.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A001533

/-! ## A001533.P6739264471974640714

`ogf((7+114x+7x^2)/(1-3x+3x^2-x^3))`
-/

namespace A001533.P6739264471974640714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 114, 7] [1, -3, 3, -1] n

end

end A001533.P6739264471974640714

namespace A001533

/-- `ogf((7+114x+7x^2)/(1-3x+3x^2-x^3))` -/
def P6739264471974640714.Spec : Prop :=
  ∀ n, P6739264471974640714.a n = A001533 n

/-- Found by the tactic `generating_function`. -/
theorem P6739264471974640714.correct : P6739264471974640714.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001533, Nat.add_sub_cancel, A001533.P6739264471974640714.a, A001533.P14335588399281398662.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001533

/-! ## A001533.P14335588399281398662

`(8*n+1)*(8*n+7)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001533

/-- `(8*n+1)*(8*n+7)` -/
def P14335588399281398662.Spec : Prop :=
  ∀ n, (P14335588399281398662.a n : ℤ) = A001533 n

theorem P14335588399281398662.correct : P14335588399281398662.Spec := by
  intro n
  simp only [A001533]

end A001533

/-! ## A001533.P17461961260843728101

`4*A001539(n)-5`
-/

namespace A001533.P17461961260843728101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A001539 n - 5

end

end A001533.P17461961260843728101

namespace A001533

/-- `4*A001539(n)-5` -/
def P17461961260843728101.Spec : Prop :=
  ∀ n, P17461961260843728101.a n = A001533 n

/-- Found by the tactic `unfold_references`. -/
theorem P17461961260843728101.correct : P17461961260843728101.Spec := by
  intro n
  simp only [A001533, Nat.add_sub_cancel, A001533.P17461961260843728101.a, A001533.P14335588399281398662.a, A001539, A001539.P2367673173120689746.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001533

/-! ## A001533.P2437994850455257945

`A028560(8*n+1)`
-/

namespace A001533.P2437994850455257945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028560 (8 * n + 1)

end

end A001533.P2437994850455257945

namespace A001533

/-- `A028560(8*n+1)` -/
def P2437994850455257945.Spec : Prop :=
  ∀ n, P2437994850455257945.a n = A001533 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2437994850455257945.correct : P2437994850455257945.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001533] [A001533.P2437994850455257945.a, A001533.P14335588399281398662.a] []

end A001533

/-! ## A001533.P1847215325336025848

`record[lcm(4, n+1)²-9]`
-/

namespace A001533.P1847215325336025848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 4 (n + 1) ^ 2 : ℤ) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001533.P1847215325336025848

namespace A001533

/-- `record[lcm(4, n+1)²-9]` -/
def P1847215325336025848.Spec : Prop :=
  ∀ n, P1847215325336025848.a n = A001533 n

end A001533

/-! ## A001533.P13523171719739441510

`∑[n*(2%a(n-1))^7]` with `a(0)=7`
-/

namespace A001533.P13523171719739441510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7] fun n f1 =>
  n * (2 % f1 (n - 1)) ^ 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001533.P13523171719739441510

namespace A001533

/-- `∑[n*(2%a(n-1))^7]` -/
def P13523171719739441510.Spec : Prop :=
  ∀ n, (P13523171719739441510.a n : ℤ) = A001533 n

end A001533

/-! ## A001533.P12503157767262784234

`A177065(n)-8`
-/

namespace A001533.P12503157767262784234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177065 n - 8

end

end A001533.P12503157767262784234

namespace A001533

/-- `A177065(n)-8` -/
def P12503157767262784234.Spec : Prop :=
  ∀ n, P12503157767262784234.a n = A001533 n

/-- Found by the tactic `unfold_references`. -/
theorem P12503157767262784234.correct : P12503157767262784234.Spec := by
  intro n
  simp only [A001533, Nat.add_sub_cancel, A001533.P12503157767262784234.a, A001533.P14335588399281398662.a, A177065, A177065.P13952455461040547032.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001533

/-! ## A001533.P13690081001827534220

`A017114(n)-9`
-/

namespace A001533.P13690081001827534220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017114 n - 9

end

end A001533.P13690081001827534220

namespace A001533

/-- `A017114(n)-9` -/
def P13690081001827534220.Spec : Prop :=
  ∀ n, P13690081001827534220.a n = A001533 n

/-- Found by the tactic `unfold_references`. -/
theorem P13690081001827534220.correct : P13690081001827534220.Spec := by
  intro n
  simp only [A001533, Nat.add_sub_cancel, A001533.P13690081001827534220.a, A001533.P14335588399281398662.a, A017114, A017114.P12795076234335230901.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001533

/-! ## A001533.P11020535622452812952

`4*A195315(n+1)+3`
-/

namespace A001533.P11020535622452812952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A195315 (n + 1) + 3

end

end A001533.P11020535622452812952

namespace A001533

/-- `4*A195315(n+1)+3` -/
def P11020535622452812952.Spec : Prop :=
  ∀ n, P11020535622452812952.a n = A001533 n

/-- Found by the tactic `unfold_references`. -/
theorem P11020535622452812952.correct : P11020535622452812952.Spec := by
  intro n
  simp only [A001533, Nat.add_sub_cancel, A001533.P11020535622452812952.a, A001533.P14335588399281398662.a, A195315, A195315.P11583310332755118474.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001533

/-! ## A001533.P523004094142519073

`A001546(n)/A177065(n)`
-/

namespace A001533.P523004094142519073
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001546 n : ℚ) / (A177065 n : ℚ)

end

end A001533.P523004094142519073

namespace A001533

/-- `A001546(n)/A177065(n)` -/
def P523004094142519073.Spec : Prop :=
  ∀ n, P523004094142519073.a n = (A001533 n : ℚ)

end A001533

/-! ## A001533.P6263404404758139393

`A389799(n+1)+A001526(n)`
-/

namespace A001533.P6263404404758139393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389799 (n + 1) + A001526 n

end

end A001533.P6263404404758139393

namespace A001533

/-- `A389799(n+1)+A001526(n)` -/
def P6263404404758139393.Spec : Prop :=
  ∀ n, P6263404404758139393.a n = A001533 n

/-- Found by the tactic `unfold_references`. -/
theorem P6263404404758139393.correct : P6263404404758139393.Spec := by
  intro n
  simp only [A001533, Nat.add_sub_cancel, A001533.P6263404404758139393.a, A001533.P14335588399281398662.a, A001526, A001526.P12617765537680755072.a, A389799, A389799.P12456178853448985860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001533

/-! ## A001533.P5169048747966993508

`A017152(n)%A158684(n+1)`
-/

namespace A001533.P5169048747966993508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017152 n) (A158684 (n + 1))

end

end A001533.P5169048747966993508

namespace A001533

/-- `A017152(n)%A158684(n+1)` -/
def P5169048747966993508.Spec : Prop :=
  ∀ n, P5169048747966993508.a n = A001533 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5169048747966993508.correct : P5169048747966993508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001533] [A001533.P5169048747966993508.a, A001533.P14335588399281398662.a] [A017152, A017152.P9456559348915766175.a, A158684, A158684.P12772694682750737315.a]

end A001533

/-! ## A001533.P15019965664497954197

`A158684(n+1)-A157330(n+1)`
-/

namespace A001533.P15019965664497954197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158684 (n + 1) - A157330 (n + 1)

end

end A001533.P15019965664497954197

namespace A001533

/-- `A158684(n+1)-A157330(n+1)` -/
def P15019965664497954197.Spec : Prop :=
  ∀ n, P15019965664497954197.a n = A001533 n

/-- Found by the tactic `unfold_references`. -/
theorem P15019965664497954197.correct : P15019965664497954197.Spec := by
  intro n
  simp only [A001533, Nat.add_sub_cancel, A001533.P15019965664497954197.a, A001533.P14335588399281398662.a, A157330, A157330.P9870751338187584580.a, A158684, A158684.P12772694682750737315.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001533

/-! ## A001533.P4592529508072330999

`A158488(n+1)-A158071(n+1)`
-/

namespace A001533.P4592529508072330999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158488 (n + 1) - A158071 (n + 1)

end

end A001533.P4592529508072330999

namespace A001533

/-- `A158488(n+1)-A158071(n+1)` -/
def P4592529508072330999.Spec : Prop :=
  ∀ n, P4592529508072330999.a n = A001533 n

/-- Found by the tactic `unfold_references`. -/
theorem P4592529508072330999.correct : P4592529508072330999.Spec := by
  intro n
  simp only [A001533, Nat.add_sub_cancel, A001533.P4592529508072330999.a, A001533.P14335588399281398662.a, A158071, A158071.P6996563464088219361.a, A158488, A158488.P2870730553209654808.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001533

/-! ## A001533.P454304941991975649

`A141759(2*n)-8`
-/

namespace A001533.P454304941991975649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141759 (2 * n) - 8

end

end A001533.P454304941991975649

namespace A001533

/-- `A141759(2*n)-8` -/
def P454304941991975649.Spec : Prop :=
  ∀ n, P454304941991975649.a n = A001533 n

/-- Found by the tactic `unfold_references`. -/
theorem P454304941991975649.correct : P454304941991975649.Spec := by
  intro n
  simp only [A001533, Nat.add_sub_cancel, A001533.P454304941991975649.a, A001533.P14335588399281398662.a, A141759, A141759.P7052951860497148321.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001533

/-! ## A001533.P5161562389538078713

`A114444(2*n)+7`
-/

namespace A001533.P5161562389538078713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114444 (2 * n) + 7

end

end A001533.P5161562389538078713

namespace A001533

/-- `A114444(2*n)+7` -/
def P5161562389538078713.Spec : Prop :=
  ∀ n, P5161562389538078713.a n = A001533 n

/-- Found by the tactic `unfold_references`. -/
theorem P5161562389538078713.correct : P5161562389538078713.Spec := by
  intro n
  simp only [A001533, Nat.add_sub_cancel, A001533.P5161562389538078713.a, A001533.P14335588399281398662.a, A114444, A114444.P13670265799180391886.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001533

/-! ## A001533.P17358717418573626729

`A174994(2*n)-9`
-/

namespace A001533.P17358717418573626729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174994 (2 * n) - 9

end

end A001533.P17358717418573626729

namespace A001533

/-- `A174994(2*n)-9` -/
def P17358717418573626729.Spec : Prop :=
  ∀ n, P17358717418573626729.a n = A001533 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17358717418573626729.correct : P17358717418573626729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001533] [A001533.P17358717418573626729.a, A001533.P14335588399281398662.a] [A174994, A174994.P6941636954525028030.a]

end A001533

/-! ## A001533.P2773085064827893987

`A158443(2*n+1)-5`
-/

namespace A001533.P2773085064827893987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158443 (2 * n + 1) - 5

end

end A001533.P2773085064827893987

namespace A001533

/-- `A158443(2*n+1)-5` -/
def P2773085064827893987.Spec : Prop :=
  ∀ n, P2773085064827893987.a n = A001533 n

/-- Found by the tactic `unfold_references`. -/
theorem P2773085064827893987.correct : P2773085064827893987.Spec := by
  intro n
  simp only [A001533, Nat.add_sub_cancel, A001533.P2773085064827893987.a, A001533.P14335588399281398662.a, A158443, A158443.P14699209223972058803.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001533

/-! ## A001533.P5041773065243279875

`A016802(2*n+1)-9`
-/

namespace A001533.P5041773065243279875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016802 (2 * n + 1) - 9

end

end A001533.P5041773065243279875

namespace A001533

/-- `A016802(2*n+1)-9` -/
def P5041773065243279875.Spec : Prop :=
  ∀ n, P5041773065243279875.a n = A001533 n

/-- Found by the tactic `unfold_references`. -/
theorem P5041773065243279875.correct : P5041773065243279875.Spec := by
  intro n
  simp only [A001533, Nat.add_sub_cancel, A001533.P5041773065243279875.a, A001533.P14335588399281398662.a, A016802, A016802.P8146297889048034948.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001533

/-!
# A001534: a(n) = (9*n+1)*(9*n+8).

The programs for A001534, the canonical program `A001534.P15553985815723360597` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001534 has offset 0).

The definition of A001534 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(9*n+1)*(9*n+8)` (program `A001534.P15553985815723360597`, by `A001534.P15553985815723360597.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001534.P13279585884787547502

`162*n+a(n-1)` with `a(0)=8`
-/

namespace A001534.P13279585884787547502
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [8] fun n a =>
  162 * n + a (n - 1)

end

end A001534.P13279585884787547502

namespace A001534

/-- `162*n+a(n-1)` -/
def P13279585884787547502.Spec : Prop :=
  ∀ n, (P13279585884787547502.a n : ℤ) = A001534 n

/-- Found by the tactic `induction_first_order`. -/
theorem P13279585884787547502.correct : P13279585884787547502.Spec := by
  intro n
  induction n with
  | zero => simp [A001534, A001534.P13279585884787547502.a, A001534.P15553985815723360597.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A001534, Nat.add_sub_cancel, A001534.P13279585884787547502.a, A001534.P15553985815723360597.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A001534

/-! ## A001534.P5743669905242193454

`ogf((8+146x+8x^2)/(1-3x+3x^2-x^3))`
-/

namespace A001534.P5743669905242193454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 146, 8] [1, -3, 3, -1] n

end

end A001534.P5743669905242193454

namespace A001534

/-- `ogf((8+146x+8x^2)/(1-3x+3x^2-x^3))` -/
def P5743669905242193454.Spec : Prop :=
  ∀ n, P5743669905242193454.a n = A001534 n

/-- Found by the tactic `generating_function`. -/
theorem P5743669905242193454.correct : P5743669905242193454.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001534, Nat.add_sub_cancel, A001534.P5743669905242193454.a, A001534.P15553985815723360597.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001534

/-! ## A001534.P15553985815723360597

`(9*n+1)*(9*n+8)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001534

/-- `(9*n+1)*(9*n+8)` -/
def P15553985815723360597.Spec : Prop :=
  ∀ n, (P15553985815723360597.a n : ℤ) = A001534 n

theorem P15553985815723360597.correct : P15553985815723360597.Spec := by
  intro n
  simp only [A001534]

end A001534

/-! ## A001534.P13911667706323392536

`A177072(n)-6`
-/

namespace A001534.P13911667706323392536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177072 n - 6

end

end A001534.P13911667706323392536

namespace A001534

/-- `A177072(n)-6` -/
def P13911667706323392536.Spec : Prop :=
  ∀ n, P13911667706323392536.a n = A001534 n

/-- Found by the tactic `unfold_references`. -/
theorem P13911667706323392536.correct : P13911667706323392536.Spec := by
  intro n
  simp only [A001534, Nat.add_sub_cancel, A001534.P13911667706323392536.a, A001534.P15553985815723360597.a, A177072, A177072.P1995508505510612793.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001534

/-! ## A001534.P8966567714784234244

`A157888(n+1)-A158123(n+1)`
-/

namespace A001534.P8966567714784234244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157888 (n + 1) - A158123 (n + 1)

end

end A001534.P8966567714784234244

namespace A001534

/-- `A157888(n+1)-A158123(n+1)` -/
def P8966567714784234244.Spec : Prop :=
  ∀ n, P8966567714784234244.a n = A001534 n

/-- Found by the tactic `unfold_references`. -/
theorem P8966567714784234244.correct : P8966567714784234244.Spec := by
  intro n
  simp only [A001534, Nat.add_sub_cancel, A001534.P8966567714784234244.a, A001534.P15553985815723360597.a, A157888, A157888.P15328883257316002746.a, A158123, A158123.P7632629272765465271.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001534

/-! ## A001534.P11935994236226928017

`A017257(n)+A008591(n)*A017257(n)`
-/

namespace A001534.P11935994236226928017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017257 n + A008591 n * A017257 n

end

end A001534.P11935994236226928017

namespace A001534

/-- `A017257(n)+A008591(n)*A017257(n)` -/
def P11935994236226928017.Spec : Prop :=
  ∀ n, P11935994236226928017.a n = A001534 n

/-- Found by the tactic `unfold_references`. -/
theorem P11935994236226928017.correct : P11935994236226928017.Spec := by
  intro n
  simp only [A001534, Nat.add_sub_cancel, A001534.P11935994236226928017.a, A001534.P15553985815723360597.a, A008591, A008591.P8937864482545511630.a, A017257, A017257.P3330609659631501478.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001534

/-! ## A001534.P11589604858527767819

`A017173(n)+A017173(n)*A017245(n)`
-/

namespace A001534.P11589604858527767819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017173 n + A017173 n * A017245 n

end

end A001534.P11589604858527767819

namespace A001534

/-- `A017173(n)+A017173(n)*A017245(n)` -/
def P11589604858527767819.Spec : Prop :=
  ∀ n, P11589604858527767819.a n = A001534 n

/-- Found by the tactic `unfold_references`. -/
theorem P11589604858527767819.correct : P11589604858527767819.Spec := by
  intro n
  simp only [A001534, Nat.add_sub_cancel, A001534.P11589604858527767819.a, A001534.P15553985815723360597.a, A017173, A017173.P17951010485655810208.a, A017245, A017245.P13986592314876826789.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001534

/-! ## A001534.P12248720525777126289

`A017185(n)*A017257(n)-A017257(n)`
-/

namespace A001534.P12248720525777126289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017185 n * A017257 n - A017257 n

end

end A001534.P12248720525777126289

namespace A001534

/-- `A017185(n)*A017257(n)-A017257(n)` -/
def P12248720525777126289.Spec : Prop :=
  ∀ n, P12248720525777126289.a n = A001534 n

/-- Found by the tactic `unfold_references`. -/
theorem P12248720525777126289.correct : P12248720525777126289.Spec := by
  intro n
  simp only [A001534, Nat.add_sub_cancel, A001534.P12248720525777126289.a, A001534.P15553985815723360597.a, A017185, A017185.P12174419037402659888.a, A017257, A017257.P3330609659631501478.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001534

/-! ## A001534.P11061375651078122738

`Δ[9*A027468(n)]*n+8`
-/

namespace A001534.P11061375651078122738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A027468 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (n : ℤ) + 8

end

end A001534.P11061375651078122738

namespace A001534

/-- `Δ[9*A027468(n)]*n+8` -/
def P11061375651078122738.Spec : Prop :=
  ∀ n, P11061375651078122738.a n = A001534 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11061375651078122738.correct : P11061375651078122738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001534] [A001534.P11061375651078122738.f1, A001534.P11061375651078122738.a, A001534.P15553985815723360597.a] [A027468, A027468.P13680370174338496106.a]

end A001534

/-! ## A001534.P17214556088582946655

`A008591(n+1)*A017173(n)-A017173(n)`
-/

namespace A001534.P17214556088582946655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008591 (n + 1) * A017173 n - A017173 n

end

end A001534.P17214556088582946655

namespace A001534

/-- `A008591(n+1)*A017173(n)-A017173(n)` -/
def P17214556088582946655.Spec : Prop :=
  ∀ n, P17214556088582946655.a n = A001534 n

/-- Found by the tactic `unfold_references`. -/
theorem P17214556088582946655.correct : P17214556088582946655.Spec := by
  intro n
  simp only [A001534, Nat.add_sub_cancel, A001534.P17214556088582946655.a, A001534.P15553985815723360597.a, A008591, A008591.P8937864482545511630.a, A017173, A017173.P17951010485655810208.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001534

/-! ## A001534.P17630548756507981064

`A017234(n)-A017173(A008585(n+1))`
-/

namespace A001534.P17630548756507981064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017234 n - A017173 (A008585 (n + 1)).toNat

end

end A001534.P17630548756507981064

namespace A001534

/-- `A017234(n)-A017173(A008585(n+1))` -/
def P17630548756507981064.Spec : Prop :=
  ∀ n, P17630548756507981064.a n = A001534 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17630548756507981064.correct : P17630548756507981064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001534] [A001534.P17630548756507981064.a, A001534.P15553985815723360597.a] [A008585, A008585.P13732812384316341435.a, A017173, A017173.P17951010485655810208.a, A017234, A017234.P12830955371013100798.a]

end A001534

/-! ## A001534.P11661501677846784208

`A017222(n)-A016789(A016789(n+1))`
-/

namespace A001534.P11661501677846784208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017222 n - A016789 (A016789 (n + 1)).toNat

end

end A001534.P11661501677846784208

namespace A001534

/-- `A017222(n)-A016789(A016789(n+1))` -/
def P11661501677846784208.Spec : Prop :=
  ∀ n, P11661501677846784208.a n = A001534 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11661501677846784208.correct : P11661501677846784208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001534] [A001534.P11661501677846784208.a, A001534.P15553985815723360597.a] [A016789, A016789.P8277564872725303677.a, A017222, A017222.P1298584065895099024.a]

end A001534

/-! ## A001534.P917791143797985081

`A028563(A017173(n))`
-/

namespace A001534.P917791143797985081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028563 (A017173 n).toNat

end

end A001534.P917791143797985081

namespace A001534

/-- `A028563(A017173(n))` -/
def P917791143797985081.Spec : Prop :=
  ∀ n, P917791143797985081.a n = A001534 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P917791143797985081.correct : P917791143797985081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001534] [A001534.P917791143797985081.a, A001534.P15553985815723360597.a] [A017173, A017173.P17951010485655810208.a, A028563, A028563.P15186121141906373506.a]

end A001534

/-! ## A001534.P9328726371058345136

`A017257(n)+n*A008591(A017257(n))`
-/

namespace A001534.P9328726371058345136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017257 n + (n : ℤ) * A008591 (A017257 n).toNat

end

end A001534.P9328726371058345136

namespace A001534

/-- `A017257(n)+n*A008591(A017257(n))` -/
def P9328726371058345136.Spec : Prop :=
  ∀ n, P9328726371058345136.a n = A001534 n

end A001534

/-!
# A001535: a(n) = (10n+1)*(10n+9).

The programs for A001535, the canonical program `A001535.P12452821338296333738` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001535 has offset 0).

The definition of A001535 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(10*n+1)*(10*n+9)` (program `A001535.P12452821338296333738`, by `A001535.P12452821338296333738.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001535.P16219878605890713733

`ogf((9+182x+9x^2)/(1-3x+3x^2-x^3))`
-/

namespace A001535.P16219878605890713733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, 182, 9] [1, -3, 3, -1] n

end

end A001535.P16219878605890713733

namespace A001535

/-- `ogf((9+182x+9x^2)/(1-3x+3x^2-x^3))` -/
def P16219878605890713733.Spec : Prop :=
  ∀ n, P16219878605890713733.a n = A001535 n

/-- Found by the tactic `generating_function`. -/
theorem P16219878605890713733.correct : P16219878605890713733.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001535, Nat.add_sub_cancel, A001535.P16219878605890713733.a, A001535.P12452821338296333738.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001535

/-! ## A001535.P12452821338296333738

`(10*n+1)*(10*n+9)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001535

/-- `(10*n+1)*(10*n+9)` -/
def P12452821338296333738.Spec : Prop :=
  ∀ n, (P12452821338296333738.a n : ℤ) = A001535 n

theorem P12452821338296333738.correct : P12452821338296333738.Spec := by
  intro n
  simp only [A001535]

end A001535

/-! ## A001535.P13223794894139834958

`A017330(n)-16`
-/

namespace A001535.P13223794894139834958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017330 n - 16

end

end A001535.P13223794894139834958

namespace A001535

/-- `A017330(n)-16` -/
def P13223794894139834958.Spec : Prop :=
  ∀ n, P13223794894139834958.a n = A001535 n

/-- Found by the tactic `unfold_references`. -/
theorem P13223794894139834958.correct : P13223794894139834958.Spec := by
  intro n
  simp only [A001535, Nat.add_sub_cancel, A001535.P13223794894139834958.a, A001535.P12452821338296333738.a, A017330, A017330.P10434817311625232981.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001535

/-! ## A001535.P4875097920637395262

`A017329(n)²-16`
-/

namespace A001535.P4875097920637395262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017329 n ^ 2 - 16

end

end A001535.P4875097920637395262

namespace A001535

/-- `A017329(n)²-16` -/
def P4875097920637395262.Spec : Prop :=
  ∀ n, P4875097920637395262.a n = A001535 n

/-- Found by the tactic `unfold_references`. -/
theorem P4875097920637395262.correct : P4875097920637395262.Spec := by
  intro n
  simp only [A001535, Nat.add_sub_cancel, A001535.P4875097920637395262.a, A001535.P12452821338296333738.a, A017329, A017329.P13641332030280969901.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001535

/-! ## A001535.P3056042140675892647

`5*A195317(n+1)+4`
-/

namespace A001535.P3056042140675892647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A195317 (n + 1) + 4

end

end A001535.P3056042140675892647

namespace A001535

/-- `5*A195317(n+1)+4` -/
def P3056042140675892647.Spec : Prop :=
  ∀ n, P3056042140675892647.a n = A001535 n

/-- Found by the tactic `unfold_references`. -/
theorem P3056042140675892647.correct : P3056042140675892647.Spec := by
  intro n
  simp only [A001535, Nat.add_sub_cancel, A001535.P3056042140675892647.a, A001535.P12452821338296333738.a, A195317, A195317.P14364024188265800422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001535

/-! ## A001535.P17758249672470507299

`A317095(n)+A017306(n)`
-/

namespace A001535.P17758249672470507299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317095 n + A017306 n

end

end A001535.P17758249672470507299

namespace A001535

/-- `A317095(n)+A017306(n)` -/
def P17758249672470507299.Spec : Prop :=
  ∀ n, P17758249672470507299.a n = A001535 n

/-- Found by the tactic `unfold_references`. -/
theorem P17758249672470507299.correct : P17758249672470507299.Spec := by
  intro n
  simp only [A001535, Nat.add_sub_cancel, A001535.P17758249672470507299.a, A001535.P12452821338296333738.a, A017306, A017306.P4754400106784477427.a, A317095, A317095.P1083006563003922456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001535

/-! ## A001535.P7504403664921558370

`lcm(A017281(n), A017377(n))`
-/

namespace A001535.P7504403664921558370
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A017281 n) (A017377 n)

end

end A001535.P7504403664921558370

namespace A001535

/-- `lcm(A017281(n), A017377(n))` -/
def P7504403664921558370.Spec : Prop :=
  ∀ n, (P7504403664921558370.a n : ℤ) = A001535 n

end A001535

/-! ## A001535.P14905479457600618902

`A017377(n)+A008592(n)*A017377(n)`
-/

namespace A001535.P14905479457600618902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017377 n + A008592 n * A017377 n

end

end A001535.P14905479457600618902

namespace A001535

/-- `A017377(n)+A008592(n)*A017377(n)` -/
def P14905479457600618902.Spec : Prop :=
  ∀ n, P14905479457600618902.a n = A001535 n

/-- Found by the tactic `unfold_references`. -/
theorem P14905479457600618902.correct : P14905479457600618902.Spec := by
  intro n
  simp only [A001535, Nat.add_sub_cancel, A001535.P14905479457600618902.a, A001535.P12452821338296333738.a, A008592, A008592.P4981059802862696142.a, A017377, A017377.P8985772118360569930.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001535

/-! ## A001535.P17470724695532219470

`A017281(n)+A017281(n)*A017365(n)`
-/

namespace A001535.P17470724695532219470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017281 n + A017281 n * A017365 n

end

end A001535.P17470724695532219470

namespace A001535

/-- `A017281(n)+A017281(n)*A017365(n)` -/
def P17470724695532219470.Spec : Prop :=
  ∀ n, P17470724695532219470.a n = A001535 n

/-- Found by the tactic `unfold_references`. -/
theorem P17470724695532219470.correct : P17470724695532219470.Spec := by
  intro n
  simp only [A001535, Nat.add_sub_cancel, A001535.P17470724695532219470.a, A001535.P12452821338296333738.a, A017281, A017281.P12372910670058171543.a, A017365, A017365.P3452265278948084008.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001535

/-! ## A001535.P9767265652578670042

`A017293(n)*A017377(n)-A017377(n)`
-/

namespace A001535.P9767265652578670042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017293 n * A017377 n - A017377 n

end

end A001535.P9767265652578670042

namespace A001535

/-- `A017293(n)*A017377(n)-A017377(n)` -/
def P9767265652578670042.Spec : Prop :=
  ∀ n, P9767265652578670042.a n = A001535 n

/-- Found by the tactic `unfold_references`. -/
theorem P9767265652578670042.correct : P9767265652578670042.Spec := by
  intro n
  simp only [A001535, Nat.add_sub_cancel, A001535.P9767265652578670042.a, A001535.P12452821338296333738.a, A017293, A017293.P18006279673560884615.a, A017377, A017377.P8985772118360569930.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001535

/-! ## A001535.P9712511152236606990

`A017283(n)*A017377(n)/A017282(n)`
-/

namespace A001535.P9712511152236606990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017283 n * A017377 n : ℚ) / (A017282 n : ℚ)

end

end A001535.P9712511152236606990

namespace A001535

/-- `A017283(n)*A017377(n)/A017282(n)` -/
def P9712511152236606990.Spec : Prop :=
  ∀ n, P9712511152236606990.a n = (A001535 n : ℚ)

end A001535

/-! ## A001535.P2038673908075624435

`A008592(n+1)*A017281(n)-A017281(n)`
-/

namespace A001535.P2038673908075624435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 (n + 1) * A017281 n - A017281 n

end

end A001535.P2038673908075624435

namespace A001535

/-- `A008592(n+1)*A017281(n)-A017281(n)` -/
def P2038673908075624435.Spec : Prop :=
  ∀ n, P2038673908075624435.a n = A001535 n

/-- Found by the tactic `unfold_references`. -/
theorem P2038673908075624435.correct : P2038673908075624435.Spec := by
  intro n
  simp only [A001535, Nat.add_sub_cancel, A001535.P2038673908075624435.a, A001535.P12452821338296333738.a, A008592, A008592.P4981059802862696142.a, A017281, A017281.P12372910670058171543.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001535

/-! ## A001535.P8505616247698704074

`A145923(5*n)`
-/

namespace A001535.P8505616247698704074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145923 (5 * n)

end

end A001535.P8505616247698704074

namespace A001535

/-- `A145923(5*n)` -/
def P8505616247698704074.Spec : Prop :=
  ∀ n, P8505616247698704074.a n = A001535 n

/-- Found by the tactic `unfold_references`. -/
theorem P8505616247698704074.correct : P8505616247698704074.Spec := by
  intro n
  simp only [A001535, Nat.add_sub_cancel, A001535.P8505616247698704074.a, A001535.P12452821338296333738.a, A145923, A145923.P7531917158050139915.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001535

/-! ## A001535.P15609074238703790159

`A028566(10*n+1)`
-/

namespace A001535.P15609074238703790159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028566 (10 * n + 1)

end

end A001535.P15609074238703790159

namespace A001535

/-- `A028566(10*n+1)` -/
def P15609074238703790159.Spec : Prop :=
  ∀ n, P15609074238703790159.a n = A001535 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15609074238703790159.correct : P15609074238703790159.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001535] [A001535.P15609074238703790159.a, A001535.P12452821338296333738.a] []

end A001535

/-! ## A001535.P9190559508535018984

`A061041(5*(2*n+1))`
-/

namespace A001535.P9190559508535018984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061041 (5 * (2 * n + 1))

end

end A001535.P9190559508535018984

namespace A001535

/-- `A061041(5*(2*n+1))` -/
def P9190559508535018984.Spec : Prop :=
  ∀ n, P9190559508535018984.a n = A001535 n

end A001535

/-! ## A001535.P3998336871398278824

`A174680(5*(2*n+1))`
-/

namespace A001535.P3998336871398278824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174680 (5 * (2 * n + 1))

end

end A001535.P3998336871398278824

namespace A001535

/-- `A174680(5*(2*n+1))` -/
def P3998336871398278824.Spec : Prop :=
  ∀ n, P3998336871398278824.a n = A001535 n

end A001535

/-! ## A001535.P9021228227814378130

`A225948(5*(2*n+1))`
-/

namespace A001535.P9021228227814378130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225948 (5 * (2 * n + 1))

end

end A001535.P9021228227814378130

namespace A001535

/-- `A225948(5*(2*n+1))` -/
def P9021228227814378130.Spec : Prop :=
  ∀ n, P9021228227814378130.a n = A001535 n

end A001535

/-! ## A001535.P7751324153203693580

`A277384(5*(2*n+1))`
-/

namespace A001535.P7751324153203693580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277384 (5 * (2 * n + 1))

end

end A001535.P7751324153203693580

namespace A001535

/-- `A277384(5*(2*n+1))` -/
def P7751324153203693580.Spec : Prop :=
  ∀ n, P7751324153203693580.a n = A001535 n

end A001535

/-!
# A001536: a(n) = (11*n+1)*(11*n+10).

The programs for A001536, the canonical program `A001536.P8020118159744092333` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001536 has offset 0).

The definition of A001536 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(11*n+1)*(11*n+10)` (program `A001536.P8020118159744092333`, by `A001536.P8020118159744092333.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001536.P454410282333167122

`242*n+a(n-1)` with `a(0)=10`
-/

namespace A001536.P454410282333167122
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [10] fun n a =>
  242 * n + a (n - 1)

end

end A001536.P454410282333167122

namespace A001536

/-- `242*n+a(n-1)` -/
def P454410282333167122.Spec : Prop :=
  ∀ n, (P454410282333167122.a n : ℤ) = A001536 n

/-- Found by the tactic `induction_first_order`. -/
theorem P454410282333167122.correct : P454410282333167122.Spec := by
  intro n
  induction n with
  | zero => simp [A001536, A001536.P454410282333167122.a, A001536.P8020118159744092333.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A001536, Nat.add_sub_cancel, A001536.P454410282333167122.a, A001536.P8020118159744092333.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A001536

/-! ## A001536.P7848076132547921747

`ogf((10+222x+10x^2)/(1-3x+3x^2-x^3))`
-/

namespace A001536.P7848076132547921747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, 222, 10] [1, -3, 3, -1] n

end

end A001536.P7848076132547921747

namespace A001536

/-- `ogf((10+222x+10x^2)/(1-3x+3x^2-x^3))` -/
def P7848076132547921747.Spec : Prop :=
  ∀ n, P7848076132547921747.a n = A001536 n

/-- Found by the tactic `generating_function`. -/
theorem P7848076132547921747.correct : P7848076132547921747.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001536, Nat.add_sub_cancel, A001536.P7848076132547921747.a, A001536.P8020118159744092333.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001536

/-! ## A001536.P8020118159744092333

`(11*n+1)*(11*n+10)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001536

/-- `(11*n+1)*(11*n+10)` -/
def P8020118159744092333.Spec : Prop :=
  ∀ n, (P8020118159744092333.a n : ℤ) = A001536 n

theorem P8020118159744092333.correct : P8020118159744092333.Spec := by
  intro n
  simp only [A001536]

end A001536

/-! ## A001536.P13128739638284587242

`2*11*11*A000217(n)+10`
-/

namespace A001536.P13128739638284587242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (11 * (11 * A000217 n)) + 10

end

end A001536.P13128739638284587242

namespace A001536

/-- `2*11*11*A000217(n)+10` -/
def P13128739638284587242.Spec : Prop :=
  ∀ n, P13128739638284587242.a n = A001536 n

/-- Found by the tactic `unfold_references`. -/
theorem P13128739638284587242.correct : P13128739638284587242.Spec := by
  intro n
  simp only [A001536, Nat.add_sub_cancel, A001536.P13128739638284587242.a, A001536.P8020118159744092333.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001536

/-! ## A001536.P15102728021169463464

`A017509(n)+A008593(n)*A017509(n)`
-/

namespace A001536.P15102728021169463464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017509 n + A008593 n * A017509 n

end

end A001536.P15102728021169463464

namespace A001536

/-- `A017509(n)+A008593(n)*A017509(n)` -/
def P15102728021169463464.Spec : Prop :=
  ∀ n, P15102728021169463464.a n = A001536 n

/-- Found by the tactic `unfold_references`. -/
theorem P15102728021169463464.correct : P15102728021169463464.Spec := by
  intro n
  simp only [A001536, Nat.add_sub_cancel, A001536.P15102728021169463464.a, A001536.P8020118159744092333.a, A008593, A008593.P2680892499938115192.a, A017509, A017509.P7373483985674399481.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001536

/-! ## A001536.P7478785572736171438

`A017401(n)+A017401(n)*A017497(n)`
-/

namespace A001536.P7478785572736171438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017401 n + A017401 n * A017497 n

end

end A001536.P7478785572736171438

namespace A001536

/-- `A017401(n)+A017401(n)*A017497(n)` -/
def P7478785572736171438.Spec : Prop :=
  ∀ n, P7478785572736171438.a n = A001536 n

/-- Found by the tactic `unfold_references`. -/
theorem P7478785572736171438.correct : P7478785572736171438.Spec := by
  intro n
  simp only [A001536, Nat.add_sub_cancel, A001536.P7478785572736171438.a, A001536.P8020118159744092333.a, A017401, A017401.P13777489390994228607.a, A017497, A017497.P15469120572134644275.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001536

/-! ## A001536.P4952195984145705155

`A017413(n)*A017509(n)-A017509(n)`
-/

namespace A001536.P4952195984145705155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017413 n * A017509 n - A017509 n

end

end A001536.P4952195984145705155

namespace A001536

/-- `A017413(n)*A017509(n)-A017509(n)` -/
def P4952195984145705155.Spec : Prop :=
  ∀ n, P4952195984145705155.a n = A001536 n

/-- Found by the tactic `unfold_references`. -/
theorem P4952195984145705155.correct : P4952195984145705155.Spec := by
  intro n
  simp only [A001536, Nat.add_sub_cancel, A001536.P4952195984145705155.a, A001536.P8020118159744092333.a, A017413, A017413.P11529384767991400928.a, A017509, A017509.P7373483985674399481.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001536

/-! ## A001536.P5847746670291310332

`A017401(n)*A017511(n)/A017510(n)`
-/

namespace A001536.P5847746670291310332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017401 n * A017511 n : ℚ) / (A017510 n : ℚ)

end

end A001536.P5847746670291310332

namespace A001536

/-- `A017401(n)*A017511(n)/A017510(n)` -/
def P5847746670291310332.Spec : Prop :=
  ∀ n, P5847746670291310332.a n = (A001536 n : ℚ)

end A001536

/-! ## A001536.P3299288705711055394

`A017401(n)*A017512(n)/A017511(n)`
-/

namespace A001536.P3299288705711055394
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017401 n * A017512 n : ℚ) / (A017511 n : ℚ)

end

end A001536.P3299288705711055394

namespace A001536

/-- `A017401(n)*A017512(n)/A017511(n)` -/
def P3299288705711055394.Spec : Prop :=
  ∀ n, P3299288705711055394.a n = (A001536 n : ℚ)

end A001536

/-! ## A001536.P7302170175428038445

`A008593(n+1)*A017401(n)-A017401(n)`
-/

namespace A001536.P7302170175428038445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008593 (n + 1) * A017401 n - A017401 n

end

end A001536.P7302170175428038445

namespace A001536

/-- `A008593(n+1)*A017401(n)-A017401(n)` -/
def P7302170175428038445.Spec : Prop :=
  ∀ n, P7302170175428038445.a n = A001536 n

/-- Found by the tactic `unfold_references`. -/
theorem P7302170175428038445.correct : P7302170175428038445.Spec := by
  intro n
  simp only [A001536, Nat.add_sub_cancel, A001536.P7302170175428038445.a, A001536.P8020118159744092333.a, A008593, A008593.P2680892499938115192.a, A017401, A017401.P13777489390994228607.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001536

/-! ## A001536.P10115310656350219821

`A017425(n)*A017497(n)-A017461(n+1)`
-/

namespace A001536.P10115310656350219821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017425 n * A017497 n - A017461 (n + 1)

end

end A001536.P10115310656350219821

namespace A001536

/-- `A017425(n)*A017497(n)-A017461(n+1)` -/
def P10115310656350219821.Spec : Prop :=
  ∀ n, P10115310656350219821.a n = A001536 n

/-- Found by the tactic `unfold_references`. -/
theorem P10115310656350219821.correct : P10115310656350219821.Spec := by
  intro n
  simp only [A001536, Nat.add_sub_cancel, A001536.P10115310656350219821.a, A001536.P8020118159744092333.a, A017425, A017425.P2855568862637286375.a, A017461, A017461.P14513907222713688530.a, A017497, A017497.P15469120572134644275.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001536

/-! ## A001536.P18403243931945290704

`A028569(11*n+1)`
-/

namespace A001536.P18403243931945290704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028569 (11 * n + 1)

end

end A001536.P18403243931945290704

namespace A001536

/-- `A028569(11*n+1)` -/
def P18403243931945290704.Spec : Prop :=
  ∀ n, P18403243931945290704.a n = A001536 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P18403243931945290704.correct : P18403243931945290704.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001536] [A001536.P18403243931945290704.a, A001536.P8020118159744092333.a] []

end A001536

/-! ## A001536.P10511876172105325470

`A017510(n)-A008591(A017509(n))`
-/

namespace A001536.P10511876172105325470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017510 n - A008591 (A017509 n).toNat

end

end A001536.P10511876172105325470

namespace A001536

/-- `A017510(n)-A008591(A017509(n))` -/
def P10511876172105325470.Spec : Prop :=
  ∀ n, P10511876172105325470.a n = A001536 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10511876172105325470.correct : P10511876172105325470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001536] [A001536.P10511876172105325470.a, A001536.P8020118159744092333.a] [A008591, A008591.P8937864482545511630.a, A017509, A017509.P7373483985674399481.a, A017510, A017510.P5520538972762125414.a]

end A001536

/-! ## A001536.P7281289866456782910

`∑[A008593(A008593(2*n))]+10`
-/

namespace A001536.P7281289866456782910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008593 (A008593 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 10

end

end A001536.P7281289866456782910

namespace A001536

/-- `∑[A008593(A008593(2*n))]+10` -/
def P7281289866456782910.Spec : Prop :=
  ∀ n, P7281289866456782910.a n = A001536 n

end A001536

/-!
# A001538: a(n) = (12*n+1)*(12*n+11).

The programs for A001538, the canonical program `A001538.P9993227814495907394` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001538 has offset 0).

The definition of A001538 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(12*n+1)*(12*n+11)` (program `A001538.P9993227814495907394`, by `A001538.P9993227814495907394.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001538.P9977131712451006748

`288*n+a(n-1)` with `a(0)=11`
-/

namespace A001538.P9977131712451006748
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [11] fun n a =>
  288 * n + a (n - 1)

end

end A001538.P9977131712451006748

namespace A001538

/-- `288*n+a(n-1)` -/
def P9977131712451006748.Spec : Prop :=
  ∀ n, (P9977131712451006748.a n : ℤ) = A001538 n

/-- Found by the tactic `induction_first_order`. -/
theorem P9977131712451006748.correct : P9977131712451006748.Spec := by
  intro n
  induction n with
  | zero => simp [A001538, A001538.P9977131712451006748.a, A001538.P9993227814495907394.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A001538, Nat.add_sub_cancel, A001538.P9977131712451006748.a, A001538.P9993227814495907394.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A001538

/-! ## A001538.P17152968709708214110

`ogf((11+266x+11x^2)/(1-3x+3x^2-x^3))`
-/

namespace A001538.P17152968709708214110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [11, 266, 11] [1, -3, 3, -1] n

end

end A001538.P17152968709708214110

namespace A001538

/-- `ogf((11+266x+11x^2)/(1-3x+3x^2-x^3))` -/
def P17152968709708214110.Spec : Prop :=
  ∀ n, P17152968709708214110.a n = A001538 n

/-- Found by the tactic `generating_function`. -/
theorem P17152968709708214110.correct : P17152968709708214110.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001538, Nat.add_sub_cancel, A001538.P17152968709708214110.a, A001538.P9993227814495907394.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001538

/-! ## A001538.P9993227814495907394

`(12*n+1)*(12*n+11)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001538

/-- `(12*n+1)*(12*n+11)` -/
def P9993227814495907394.Spec : Prop :=
  ∀ n, (P9993227814495907394.a n : ℤ) = A001538 n

theorem P9993227814495907394.correct : P9993227814495907394.Spec := by
  intro n
  simp only [A001538]

end A001538

/-! ## A001538.P11435445855392635440

`(9*A001533(n)-19)/4`
-/

namespace A001538.P11435445855392635440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * A001533 n - 19 : ℚ) / 4

end

end A001538.P11435445855392635440

namespace A001538

/-- `(9*A001533(n)-19)/4` -/
def P11435445855392635440.Spec : Prop :=
  ∀ n, P11435445855392635440.a n = (A001538 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11435445855392635440.correct : P11435445855392635440.Spec := by
  intro n
  simp only [A001538, Nat.add_sub_cancel, A001538.P11435445855392635440.a, A001538.P9993227814495907394.a, A001533, A001533.P14335588399281398662.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001538

/-! ## A001538.P2468619240656717292

`or(11, ∑[n]*288)`
-/

namespace A001538.P2468619240656717292
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 11 ((∑ j ∈ Finset.range (n + 1), f1 j) * 288)

end

end A001538.P2468619240656717292

namespace A001538

/-- `or(11, ∑[n]*288)` -/
def P2468619240656717292.Spec : Prop :=
  ∀ n, (P2468619240656717292.a n : ℤ) = A001538 n

end A001538

/-! ## A001538.P7809481971089268655

`A017605(n)²-A142241(n+1)`
-/

namespace A001538.P7809481971089268655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017605 n ^ 2 - A142241 (n + 1)

end

end A001538.P7809481971089268655

namespace A001538

/-- `A017605(n)²-A142241(n+1)` -/
def P7809481971089268655.Spec : Prop :=
  ∀ n, P7809481971089268655.a n = A001538 n

/-- Found by the tactic `unfold_references`. -/
theorem P7809481971089268655.correct : P7809481971089268655.Spec := by
  intro n
  simp only [A001538, Nat.add_sub_cancel, A001538.P7809481971089268655.a, A001538.P9993227814495907394.a, A017605, A017605.P12903970419572684084.a, A142241, A142241.P12254409372412646352.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001538

/-! ## A001538.P13127050581810379578

`A017653(n)+A008594(n)*A017653(n)`
-/

namespace A001538.P13127050581810379578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017653 n + A008594 n * A017653 n

end

end A001538.P13127050581810379578

namespace A001538

/-- `A017653(n)+A008594(n)*A017653(n)` -/
def P13127050581810379578.Spec : Prop :=
  ∀ n, P13127050581810379578.a n = A001538 n

/-- Found by the tactic `unfold_references`. -/
theorem P13127050581810379578.correct : P13127050581810379578.Spec := by
  intro n
  simp only [A001538, Nat.add_sub_cancel, A001538.P13127050581810379578.a, A001538.P9993227814495907394.a, A008594, A008594.P9877215682521385096.a, A017653, A017653.P10378373051193972998.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001538

/-! ## A001538.P239660579131233872

`A017533(n)+A017533(n)*A017641(n)`
-/

namespace A001538.P239660579131233872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017533 n + A017533 n * A017641 n

end

end A001538.P239660579131233872

namespace A001538

/-- `A017533(n)+A017533(n)*A017641(n)` -/
def P239660579131233872.Spec : Prop :=
  ∀ n, P239660579131233872.a n = A001538 n

/-- Found by the tactic `unfold_references`. -/
theorem P239660579131233872.correct : P239660579131233872.Spec := by
  intro n
  simp only [A001538, Nat.add_sub_cancel, A001538.P239660579131233872.a, A001538.P9993227814495907394.a, A017533, A017533.P146508076441825746.a, A017641, A017641.P7179824184075428685.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001538

/-! ## A001538.P11750149941097297764

`A017545(n)*A017653(n)-A017653(n)`
-/

namespace A001538.P11750149941097297764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017545 n * A017653 n - A017653 n

end

end A001538.P11750149941097297764

namespace A001538

/-- `A017545(n)*A017653(n)-A017653(n)` -/
def P11750149941097297764.Spec : Prop :=
  ∀ n, P11750149941097297764.a n = A001538 n

/-- Found by the tactic `unfold_references`. -/
theorem P11750149941097297764.correct : P11750149941097297764.Spec := by
  intro n
  simp only [A001538, Nat.add_sub_cancel, A001538.P11750149941097297764.a, A001538.P9993227814495907394.a, A017545, A017545.P14965093399951293214.a, A017653, A017653.P10378373051193972998.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001538

/-! ## A001538.P2364867914819001591

`A008594(n+1)*A017533(n)-A017533(n)`
-/

namespace A001538.P2364867914819001591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008594 (n + 1) * A017533 n - A017533 n

end

end A001538.P2364867914819001591

namespace A001538

/-- `A008594(n+1)*A017533(n)-A017533(n)` -/
def P2364867914819001591.Spec : Prop :=
  ∀ n, P2364867914819001591.a n = A001538 n

/-- Found by the tactic `unfold_references`. -/
theorem P2364867914819001591.correct : P2364867914819001591.Spec := by
  intro n
  simp only [A001538, Nat.add_sub_cancel, A001538.P2364867914819001591.a, A001538.P9993227814495907394.a, A008594, A008594.P9877215682521385096.a, A017533, A017533.P146508076441825746.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001538

/-! ## A001538.P11147843651608638443

`A158637(n+1)-A158480(A016921(n+1))`
-/

namespace A001538.P11147843651608638443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158637 (n + 1) - A158480 (A016921 (n + 1)).toNat

end

end A001538.P11147843651608638443

namespace A001538

/-- `A158637(n+1)-A158480(A016921(n+1))` -/
def P11147843651608638443.Spec : Prop :=
  ∀ n, P11147843651608638443.a n = A001538 n

end A001538

/-! ## A001538.P1361534217875521714

`A098603(A017533(n))`
-/

namespace A001538.P1361534217875521714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098603 (A017533 n).toNat

end

end A001538.P1361534217875521714

namespace A001538

/-- `A098603(A017533(n))` -/
def P1361534217875521714.Spec : Prop :=
  ∀ n, P1361534217875521714.a n = A001538 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1361534217875521714.correct : P1361534217875521714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001538] [A001538.P1361534217875521714.a, A001538.P9993227814495907394.a] [A017533, A017533.P146508076441825746.a, A098603, A098603.P15074787285242523117.a]

end A001538

/-! ## A001538.P12214300011955554836

`A017653(n)+n*A008594(A017653(n))`
-/

namespace A001538.P12214300011955554836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017653 n + (n : ℤ) * A008594 (A017653 n).toNat

end

end A001538.P12214300011955554836

namespace A001538

/-- `A017653(n)+n*A008594(A017653(n))` -/
def P12214300011955554836.Spec : Prop :=
  ∀ n, P12214300011955554836.a n = A001538 n

end A001538

/-!
# A001539: a(n) = (4*n+1)*(4*n+3).

The programs for A001539, the canonical program `A001539.P2367673173120689746` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001539 has offset 0).

The definition of A001539 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(4*n+1)*(4*n+3)` (program `A001539.P2367673173120689746`, by `A001539.P2367673173120689746.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001539.P9746637796377401797

`32*n+a(n-1)` with `a(0)=3`
-/

namespace A001539.P9746637796377401797
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  32 * n + a (n - 1)

end

end A001539.P9746637796377401797

namespace A001539

/-- `32*n+a(n-1)` -/
def P9746637796377401797.Spec : Prop :=
  ∀ n, (P9746637796377401797.a n : ℤ) = A001539 n

/-- Found by the tactic `induction_first_order`. -/
theorem P9746637796377401797.correct : P9746637796377401797.Spec := by
  intro n
  induction n with
  | zero => simp [A001539, A001539.P9746637796377401797.a, A001539.P2367673173120689746.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A001539, Nat.add_sub_cancel, A001539.P9746637796377401797.a, A001539.P2367673173120689746.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A001539

/-! ## A001539.P8140049692782121050

`ogf((3+26x+3x^2)/(1-3x+3x^2-x^3))`
-/

namespace A001539.P8140049692782121050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 26, 3] [1, -3, 3, -1] n

end

end A001539.P8140049692782121050

namespace A001539

/-- `ogf((3+26x+3x^2)/(1-3x+3x^2-x^3))` -/
def P8140049692782121050.Spec : Prop :=
  ∀ n, P8140049692782121050.a n = A001539 n

/-- Found by the tactic `generating_function`. -/
theorem P8140049692782121050.correct : P8140049692782121050.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001539, Nat.add_sub_cancel, A001539.P8140049692782121050.a, A001539.P2367673173120689746.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001539

/-! ## A001539.P2367673173120689746

`(4*n+1)*(4*n+3)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001539

/-- `(4*n+1)*(4*n+3)` -/
def P2367673173120689746.Spec : Prop :=
  ∀ n, (P2367673173120689746.a n : ℤ) = A001539 n

theorem P2367673173120689746.correct : P2367673173120689746.Spec := by
  intro n
  simp only [A001539]

end A001539

/-! ## A001539.P480974330987143290

`A016826(n)-1`
-/

namespace A001539.P480974330987143290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016826 n - 1

end

end A001539.P480974330987143290

namespace A001539

/-- `A016826(n)-1` -/
def P480974330987143290.Spec : Prop :=
  ∀ n, P480974330987143290.a n = A001539 n

/-- Found by the tactic `unfold_references`. -/
theorem P480974330987143290.correct : P480974330987143290.Spec := by
  intro n
  simp only [A001539, Nat.add_sub_cancel, A001539.P480974330987143290.a, A001539.P2367673173120689746.a, A016826, A016826.P3235835473290805917.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001539

/-! ## A001539.P6231452038693579045

`(A001533(n)+5)/4`
-/

namespace A001539.P6231452038693579045
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001533 n + 5 : ℚ) / 4

end

end A001539.P6231452038693579045

namespace A001539

/-- `(A001533(n)+5)/4` -/
def P6231452038693579045.Spec : Prop :=
  ∀ n, P6231452038693579045.a n = (A001539 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6231452038693579045.correct : P6231452038693579045.Spec := by
  intro n
  simp only [A001539, Nat.add_sub_cancel, A001539.P6231452038693579045.a, A001539.P2367673173120689746.a, A001533, A001533.P14335588399281398662.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001539

/-! ## A001539.P2298822498963509308

`(A001538(n)+16)/9`
-/

namespace A001539.P2298822498963509308
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001538 n + 16 : ℚ) / 9

end

end A001539.P2298822498963509308

namespace A001539

/-- `(A001538(n)+16)/9` -/
def P2298822498963509308.Spec : Prop :=
  ∀ n, P2298822498963509308.a n = (A001539 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2298822498963509308.correct : P2298822498963509308.Spec := by
  intro n
  simp only [A001539, Nat.add_sub_cancel, A001539.P2298822498963509308.a, A001539.P2367673173120689746.a, A001538, A001538.P9993227814495907394.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001539

/-! ## A001539.P12430191876992009687

`or(3, ∑[32*n])`
-/

namespace A001539.P12430191876992009687
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  32 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001539.P12430191876992009687

namespace A001539

/-- `or(3, ∑[32*n])` -/
def P12430191876992009687.Spec : Prop :=
  ∀ n, (P12430191876992009687.a n : ℤ) = A001539 n

end A001539

/-! ## A001539.P18042628425561828593

`xor(3, ∑[32*n])`
-/

namespace A001539.P18042628425561828593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  32 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001539.P18042628425561828593

namespace A001539

/-- `xor(3, ∑[32*n])` -/
def P18042628425561828593.Spec : Prop :=
  ∀ n, (P18042628425561828593.a n : ℤ) = A001539 n

end A001539

/-! ## A001539.P17519187694192776811

`filter[n²-1, and(5, #)]`
-/

namespace A001539.P17519187694192776811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.land 5 (f1 j) = 1) n)

end

end A001539.P17519187694192776811

namespace A001539

/-- `filter[n²-1, and(5, #)]` -/
def P17519187694192776811.Spec : Prop :=
  ∀ n, P17519187694192776811.a n = A001539 n

end A001539

/-! ## A001539.P11024485822575699273

`record[lcm(n+1, xor(3, n))]`
-/

namespace A001539.P11024485822575699273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (Nat.xor 3 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001539.P11024485822575699273

namespace A001539

/-- `record[lcm(n+1, xor(3, n))]` -/
def P11024485822575699273.Spec : Prop :=
  ∀ n, (P11024485822575699273.a n : ℤ) = A001539 n

end A001539

/-! ## A001539.P16639146746175303688

`record[xor(1, n)*xor(3, n)]`
-/

namespace A001539.P16639146746175303688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n * Nat.xor 3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001539.P16639146746175303688

namespace A001539

/-- `record[xor(1, n)*xor(3, n)]` -/
def P16639146746175303688.Spec : Prop :=
  ∀ n, (P16639146746175303688.a n : ℤ) = A001539 n

end A001539

/-! ## A001539.P1528010483858547350

`∑[a(n-1)+32]` with `a(0)=3, a(1)=32`
-/

namespace A001539.P1528010483858547350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 32] fun n f1 =>
  f1 (n - 1) + 32

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001539.P1528010483858547350

namespace A001539

/-- `∑[a(n-1)+32]` -/
def P1528010483858547350.Spec : Prop :=
  ∀ n, (P1528010483858547350.a n : ℤ) = A001539 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1528010483858547350.correct : P1528010483858547350.Spec := by
  sequence_tactic Tactics.keepers_merged [A001539] [A001539.P1528010483858547350.f1, A001539.P1528010483858547350.a, A001539.P2367673173120689746.a] []

end A001539

/-! ## A001539.P1792881113247031721

`record[lcm(2, 1-n)²-1]`
-/

namespace A001539.P1792881113247031721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (1 - (n : ℤ)) ^ 2 : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001539.P1792881113247031721

namespace A001539

/-- `record[lcm(2, 1-n)²-1]` -/
def P1792881113247031721.Spec : Prop :=
  ∀ n, P1792881113247031721.a n = A001539 n

end A001539

/-! ## A001539.P6426383247342860381

`-or(1, -(4*n+2)²)`
-/

namespace A001539.P6426383247342860381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 (-((4 * n + 2) ^ 2 : ℤ))

end

end A001539.P6426383247342860381

namespace A001539

/-- `-or(1, -(4*n+2)²)` -/
def P6426383247342860381.Spec : Prop :=
  ∀ n, P6426383247342860381.a n = A001539 n

end A001539

/-! ## A001539.P3846416430478739258

`filter[n*(n+2), and(5, #)²]`
-/

namespace A001539.P3846416430478739258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.land 5 (f1 j) ^ 2 = 1) n)

end

end A001539.P3846416430478739258

namespace A001539

/-- `filter[n*(n+2), and(5, #)²]` -/
def P3846416430478739258.Spec : Prop :=
  ∀ n, (P3846416430478739258.a n : ℤ) = A001539 n

end A001539

/-! ## A001539.P9430258824070032457

`3-4*∑[a(n-1)-8]` with `a(0)=0`
-/

namespace A001539.P9430258824070032457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - 4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001539.P9430258824070032457

namespace A001539

/-- `3-4*∑[a(n-1)-8]` -/
def P9430258824070032457.Spec : Prop :=
  ∀ n, P9430258824070032457.a n = A001539 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9430258824070032457.correct : P9430258824070032457.Spec := by
  sequence_tactic Tactics.keepers_merged [A001539] [A001539.P9430258824070032457.f1, A001539.P9430258824070032457.a, A001539.P2367673173120689746.a] []

end A001539

/-! ## A001539.P5216900252219327074

`A195315(n+1)+2`
-/

namespace A001539.P5216900252219327074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195315 (n + 1) + 2

end

end A001539.P5216900252219327074

namespace A001539

/-- `A195315(n+1)+2` -/
def P5216900252219327074.Spec : Prop :=
  ∀ n, P5216900252219327074.a n = A001539 n

/-- Found by the tactic `unfold_references`. -/
theorem P5216900252219327074.correct : P5216900252219327074.Spec := by
  intro n
  simp only [A001539, Nat.add_sub_cancel, A001539.P5216900252219327074.a, A001539.P2367673173120689746.a, A195315, A195315.P11583310332755118474.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001539

/-! ## A001539.P4829063782063095736

`2*A035008(n)+3`
-/

namespace A001539.P4829063782063095736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A035008 n + 3

end

end A001539.P4829063782063095736

namespace A001539

/-- `2*A035008(n)+3` -/
def P4829063782063095736.Spec : Prop :=
  ∀ n, P4829063782063095736.a n = A001539 n

/-- Found by the tactic `unfold_references`. -/
theorem P4829063782063095736.correct : P4829063782063095736.Spec := by
  intro n
  simp only [A001539, Nat.add_sub_cancel, A001539.P4829063782063095736.a, A001539.P2367673173120689746.a, A035008, A035008.P9220570800855289153.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001539

/-! ## A001539.P12606055390296049672

`4*A016754(n)-1`
-/

namespace A001539.P12606055390296049672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A016754 n - 1

end

end A001539.P12606055390296049672

namespace A001539

/-- `4*A016754(n)-1` -/
def P12606055390296049672.Spec : Prop :=
  ∀ n, P12606055390296049672.a n = A001539 n

/-- Found by the tactic `unfold_references`. -/
theorem P12606055390296049672.correct : P12606055390296049672.Spec := by
  intro n
  simp only [A001539, Nat.add_sub_cancel, A001539.P12606055390296049672.a, A001539.P2367673173120689746.a, A016754, A016754.P2987865549988322084.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001539

/-! ## A001539.P9721065787831720715

`A017114(n)/4-1`
-/

namespace A001539.P9721065787831720715
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017114 n : ℚ) / 4 - 1

end

end A001539.P9721065787831720715

namespace A001539

/-- `A017114(n)/4-1` -/
def P9721065787831720715.Spec : Prop :=
  ∀ n, P9721065787831720715.a n = (A001539 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9721065787831720715.correct : P9721065787831720715.Spec := by
  intro n
  simp only [A001539, Nat.add_sub_cancel, A001539.P9721065787831720715.a, A001539.P2367673173120689746.a, A017114, A017114.P12795076234335230901.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001539

/-!
# A001540: Number of transpositions needed to generate permutations of length n.

The programs for A001540, the canonical program `A001540.P3286702600432055028` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001540 has offset 1).

The definition of A001540 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001540.P3286702600432055028

`(n+1)*a(n-1)+n+1-(n+1)%2` with `a(0)=0`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001540

/-- `(n+1)*a(n-1)+n+1-(n+1)%2` -/
def P3286702600432055028.Spec : Prop :=
  ∀ n, P3286702600432055028.a n = A001540 (n + 1)

theorem P3286702600432055028.correct : P3286702600432055028.Spec := by
  intro n
  simp only [A001540, Nat.add_sub_cancel]

end A001540

/-! ## A001540.P13978750320362735963

`Δ[∑[or(1, a(n-1)*n)]-n]` with `a(0)=1`
-/

namespace A001540.P13978750320362735963
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  Nat.lor 1 (f2 (n - 1) * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001540.P13978750320362735963

namespace A001540

/-- `Δ[∑[or(1, a(n-1)*n)]-n]` -/
def P13978750320362735963.Spec : Prop :=
  ∀ n, P13978750320362735963.a n = A001540 (n + 1)

end A001540

/-! ## A001540.P5742814428800308325

`or(1, (n+1)*(a(n-1)+1))-1` with `a(0)=0`
-/

namespace A001540.P5742814428800308325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.lor 1 ((n + 1 : ℤ) * (a (n - 1) + 1)) - 1

end

end A001540.P5742814428800308325

namespace A001540

/-- `or(1, (n+1)*(a(n-1)+1))-1` -/
def P5742814428800308325.Spec : Prop :=
  ∀ n, P5742814428800308325.a n = A001540 (n + 1)

end A001540

/-! ## A001540.P13059743035028347235

`n*(a(n-1)+2+a(n-2))` with `a(0)=0, a(1)=2`
-/

namespace A001540.P13059743035028347235
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  n * (a (n - 1) + 2 + a (n - 2))

end

end A001540.P13059743035028347235

namespace A001540

/-- `n*(a(n-1)+2+a(n-2))` -/
def P13059743035028347235.Spec : Prop :=
  ∀ n, (P13059743035028347235.a n : ℤ) = A001540 (n + 1)

end A001540

/-! ## A001540.P6239099136859766790

`a(n-1)*(n+1)+A000035(n)+n` with `a(0)=0`
-/

namespace A001540.P6239099136859766790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) * (n + 1 : ℤ) + (A000035 n + (n : ℤ))

end

end A001540.P6239099136859766790

namespace A001540

/-- `a(n-1)*(n+1)+A000035(n)+n` -/
def P6239099136859766790.Spec : Prop :=
  ∀ n, P6239099136859766790.a n = A001540 (n + 1)

end A001540

/-! ## A001540.P3942921412795086148

`∑[A088128(n)-A000166(n)]`
-/

namespace A001540.P3942921412795086148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088128 n - A000166 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001540.P3942921412795086148

namespace A001540

/-- `∑[A088128(n)-A000166(n)]` -/
def P3942921412795086148.Spec : Prop :=
  ∀ n, P3942921412795086148.a n = A001540 (n + 1)

end A001540

/-! ## A001540.P12809471116645502351

`A088128(n)+A186763(n)-1`
-/

namespace A001540.P12809471116645502351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088128 n + (A186763 n - 1)

end

end A001540.P12809471116645502351

namespace A001540

/-- `A088128(n)+A186763(n)-1` -/
def P12809471116645502351.Spec : Prop :=
  ∀ n, P12809471116645502351.a n = A001540 (n + 1)

end A001540

/-! ## A001540.P17736151563000067351

`A000166(n+1)+A186763(n+1)-1`
-/

namespace A001540.P17736151563000067351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000166 (n + 1) + (A186763 (n + 1) - 1)

end

end A001540.P17736151563000067351

namespace A001540

/-- `A000166(n+1)+A186763(n+1)-1` -/
def P17736151563000067351.Spec : Prop :=
  ∀ n, P17736151563000067351.a n = A001540 (n + 1)

end A001540

/-! ## A001540.P6515349453413492877

`A000522(n+1)-(A186763(n+1)+1)`
-/

namespace A001540.P6515349453413492877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000522 (n + 1) - (A186763 (n + 1) + 1)

end

end A001540.P6515349453413492877

namespace A001540

/-- `A000522(n+1)-(A186763(n+1)+1)` -/
def P6515349453413492877.Spec : Prop :=
  ∀ n, P6515349453413492877.a n = A001540 (n + 1)

end A001540

/-!
# A001541: a(0) = 1, a(1) = 3; for n > 1, a(n) = 6*a(n-1) - a(n-2).

The programs for A001541, the canonical program `A001541.P3730671586373433410` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001541 has offset 0).

The definition of A001541 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)-a(n-2)` (program `A001541.P3730671586373433410`, by `A001541.P3730671586373433410.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001541.P13021891293071865708

`ogf((1-3x)/(1-6x+x^2))`
-/

namespace A001541.P13021891293071865708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -6, 1] n

end

end A001541.P13021891293071865708

namespace A001541

/-- `ogf((1-3x)/(1-6x+x^2))` -/
def P13021891293071865708.Spec : Prop :=
  ∀ n, P13021891293071865708.a n = A001541 n

/-- Found by the tactic `generating_function`. -/
theorem P13021891293071865708.correct : P13021891293071865708.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001541, Nat.add_sub_cancel, A001541.P13021891293071865708.a, A001541.P3730671586373433410.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001541

/-! ## A001541.P3730671586373433410

`6*a(n-1)-a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001541

/-- `6*a(n-1)-a(n-2)` -/
def P3730671586373433410.Spec : Prop :=
  ∀ n, P3730671586373433410.a n = A001541 n

theorem P3730671586373433410.correct : P3730671586373433410.Spec := by
  intro n
  simp only [A001541]

end A001541

/-! ## A001541.P16696150289870112409

`A001333(2*n)`
-/

namespace A001541.P16696150289870112409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (2 * n)

end

end A001541.P16696150289870112409

namespace A001541

/-- `A001333(2*n)` -/
def P16696150289870112409.Spec : Prop :=
  ∀ n, P16696150289870112409.a n = A001541 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16696150289870112409.correct : P16696150289870112409.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001541] [A001541.P16696150289870112409.a, A001541.P3730671586373433410.a] [A001333, A001333.P7655660048620087713.a]

end A001541

/-! ## A001541.P111045387730876610

`2*A001108(n)+1`
-/

namespace A001541.P111045387730876610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001108 n + 1

end

end A001541.P111045387730876610

namespace A001541

/-- `2*A001108(n)+1` -/
def P111045387730876610.Spec : Prop :=
  ∀ n, P111045387730876610.a n = A001541 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P111045387730876610.correct : P111045387730876610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001541] [A001541.P111045387730876610.a, A001541.P3730671586373433410.a] [A001108, A001108.P10275645002028030722.a]

end A001541

/-! ## A001541.P18384650205728273536

`A000129(n)²*4+(-1)^n`
-/

namespace A001541.P18384650205728273536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n ^ 2 * 4 + (-1) ^ n

end

end A001541.P18384650205728273536

namespace A001541

/-- `A000129(n)²*4+(-1)^n` -/
def P18384650205728273536.Spec : Prop :=
  ∀ n, P18384650205728273536.a n = A001541 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18384650205728273536.correct : P18384650205728273536.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001541] [A001541.P18384650205728273536.a, A001541.P3730671586373433410.a] [A000129, A000129.P3563729298025900801.a]

end A001541

/-! ## A001541.P4213853152711504458

`((3+2*sqrt(2))^n+(3-2*sqrt(2))^n)/2`
-/

namespace A001541.P4213853152711504458
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + 2 * Real.sqrt (2 : ℝ)) ^ n + (3 - 2 * Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A001541.P4213853152711504458

namespace A001541

/-- `((3+2*sqrt(2))^n+(3-2*sqrt(2))^n)/2` -/
def P4213853152711504458.Spec : Prop :=
  ∀ n, P4213853152711504458.a n = (A001541 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P4213853152711504458.correct : P4213853152711504458.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A001541, Nat.add_sub_cancel, A001541.P4213853152711504458.a, A001541.P3730671586373433410.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A001541, Nat.add_sub_cancel, A001541.P4213853152711504458.a, A001541.P3730671586373433410.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A001541

/-! ## A001541.P2335910493585668469

`cosh(n*log(3+2*sqrt(2)))`
-/

namespace A001541.P2335910493585668469
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cosh ((n : ℝ) * Real.log (3 + 2 * Real.sqrt (2 : ℝ)))

end

end A001541.P2335910493585668469

namespace A001541

/-- `cosh(n*log(3+2*sqrt(2)))` -/
def P2335910493585668469.Spec : Prop :=
  ∀ n, P2335910493585668469.a n = (A001541 n : ℝ)

end A001541

/-! ## A001541.P1657740491681204986

`sqrt(A055997(2*n+1))`
-/

namespace A001541.P1657740491681204986
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A055997 (2 * n + 1) : ℝ)

end

end A001541.P1657740491681204986

namespace A001541

/-- `sqrt(A055997(2*n+1))` -/
def P1657740491681204986.Spec : Prop :=
  ∀ n, P1657740491681204986.a n = (A001541 n : ℝ)

end A001541

/-! ## A001541.P14452785826412853448

`sqrt(8*A001109(n)²+1)`
-/

namespace A001541.P14452785826412853448
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (8 * A001109 n ^ 2 + 1 : ℝ)

end

end A001541.P14452785826412853448

namespace A001541

/-- `sqrt(8*A001109(n)²+1)` -/
def P14452785826412853448.Spec : Prop :=
  ∀ n, P14452785826412853448.a n = (A001541 n : ℝ)

end A001541

/-! ## A001541.P4620208246685597509

`floor(a(n-1)/(3-sqrt(8)))` with `a(0)=1, a(1)=3`
-/

namespace A001541.P4620208246685597509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  ⌊(a (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ))⌋

end

end A001541.P4620208246685597509

namespace A001541

/-- `floor(a(n-1)/(3-sqrt(8)))` -/
def P4620208246685597509.Spec : Prop :=
  ∀ n, P4620208246685597509.a n = A001541 n

end A001541

/-! ## A001541.P83927929817414651

`round(a(n-1)/(3-sqrt(8)))` with `a(0)=1, a(1)=3`
-/

namespace A001541.P83927929817414651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ)))

end

end A001541.P83927929817414651

namespace A001541

/-- `round(a(n-1)/(3-sqrt(8)))` -/
def P83927929817414651.Spec : Prop :=
  ∀ n, P83927929817414651.a n = A001541 n

end A001541

/-! ## A001541.P12542004837442342374

`∑{#}[n, C(2*n, 2*#)*2^#]`
-/

namespace A001541.P12542004837442342374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * n) (2 * k) * 2 ^ k

end

end A001541.P12542004837442342374

namespace A001541

/-- `∑{#}[n, C(2*n, 2*#)*2^#]` -/
def P12542004837442342374.Spec : Prop :=
  ∀ n, (P12542004837442342374.a n : ℤ) = A001541 n

end A001541

/-! ## A001541.P9136170800337473053

`record[a(n-2)-(a(n-1)+a(n-1))]` with `a(0)=1, a(1)=1`
-/

namespace A001541.P9136170800337473053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) - (f1 (n - 1) + f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001541.P9136170800337473053

namespace A001541

/-- `record[a(n-2)-(a(n-1)+a(n-1))]` -/
def P9136170800337473053.Spec : Prop :=
  ∀ n, P9136170800337473053.a n = A001541 n

end A001541

/-! ## A001541.P909100012265334888

`record[a(n-2)-a(n-1)-a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A001541.P909100012265334888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001541.P909100012265334888

namespace A001541

/-- `record[a(n-2)-a(n-1)-a(n-1)]` -/
def P909100012265334888.Spec : Prop :=
  ∀ n, P909100012265334888.a n = A001541 n

end A001541

/-! ## A001541.P3696384625970615471

`record[A123335(n)]`
-/

namespace A001541.P3696384625970615471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123335 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001541.P3696384625970615471

namespace A001541

/-- `record[A123335(n)]` -/
def P3696384625970615471.Spec : Prop :=
  ∀ n, P3696384625970615471.a n = A001541 n

end A001541

/-! ## A001541.P5851333844148689938

`A079496(2*n)`
-/

namespace A001541.P5851333844148689938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079496 (2 * n)

end

end A001541.P5851333844148689938

namespace A001541

/-- `A079496(2*n)` -/
def P5851333844148689938.Spec : Prop :=
  ∀ n, P5851333844148689938.a n = A001541 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5851333844148689938.correct : P5851333844148689938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001541] [A001541.P5851333844148689938.a, A001541.P3730671586373433410.a] [A079496, A079496.P13642259077477733113.a]

end A001541

/-! ## A001541.P17078043621141231351

`A123335(2*n)`
-/

namespace A001541.P17078043621141231351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123335 (2 * n)

end

end A001541.P17078043621141231351

namespace A001541

/-- `A123335(2*n)` -/
def P17078043621141231351.Spec : Prop :=
  ∀ n, P17078043621141231351.a n = A001541 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17078043621141231351.correct : P17078043621141231351.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001541] [A001541.P17078043621141231351.a, A001541.P3730671586373433410.a] [A123335, A123335.P5525109471307577526.a]

end A001541

/-! ## A001541.P1959898456366512629

`A119016(4*n)`
-/

namespace A001541.P1959898456366512629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119016 (4 * n)

end

end A001541.P1959898456366512629

namespace A001541

/-- `A119016(4*n)` -/
def P1959898456366512629.Spec : Prop :=
  ∀ n, P1959898456366512629.a n = A001541 n

end A001541

/-! ## A001541.P6056196408030580589

`A126354(Δ[n²])`
-/

namespace A001541.P6056196408030580589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126354 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A001541.P6056196408030580589

namespace A001541

/-- `A126354(Δ[n²])` -/
def P6056196408030580589.Spec : Prop :=
  ∀ n, P6056196408030580589.a n = A001541 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6056196408030580589.correct : P6056196408030580589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001541] [A001541.P6056196408030580589.f1, A001541.P6056196408030580589.a, A001541.P3730671586373433410.a] [A126354, A126354.P1283488276151876874.a]

end A001541

/-! ## A001541.P11954788008596475121

`record[A126354(n+1)]`
-/

namespace A001541.P11954788008596475121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126354 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001541.P11954788008596475121

namespace A001541

/-- `record[A126354(n+1)]` -/
def P11954788008596475121.Spec : Prop :=
  ∀ n, P11954788008596475121.a n = A001541 n

end A001541

/-!
# A001542: a(n) = 6*a(n-1) - a(n-2) for n > 1, a(0)=0 and a(1)=2.

The programs for A001542, the canonical program `A001542.P12377176778292333708` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001542 has offset 0).

The definition of A001542 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)-a(n-2)` (program `A001542.P12377176778292333708`, by `A001542.P12377176778292333708.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001542.P4943110519292076726

`ogf(2x/(1-6x+x^2))`
-/

namespace A001542.P4943110519292076726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -6, 1] n

end

end A001542.P4943110519292076726

namespace A001542

/-- `ogf(2x/(1-6x+x^2))` -/
def P4943110519292076726.Spec : Prop :=
  ∀ n, P4943110519292076726.a n = A001542 n

/-- Found by the tactic `generating_function`. -/
theorem P4943110519292076726.correct : P4943110519292076726.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001542, Nat.add_sub_cancel, A001542.P4943110519292076726.a, A001542.P12377176778292333708.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001542

/-! ## A001542.P12377176778292333708

`6*a(n-1)-a(n-2)` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001542

/-- `6*a(n-1)-a(n-2)` -/
def P12377176778292333708.Spec : Prop :=
  ∀ n, P12377176778292333708.a n = A001542 n

theorem P12377176778292333708.correct : P12377176778292333708.Spec := by
  intro n
  simp only [A001542]

end A001542

/-! ## A001542.P1226442091760080226

`2*A001109(n)`
-/

namespace A001542.P1226442091760080226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001109 n

end

end A001542.P1226442091760080226

namespace A001542

/-- `2*A001109(n)` -/
def P1226442091760080226.Spec : Prop :=
  ∀ n, P1226442091760080226.a n = A001542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1226442091760080226.correct : P1226442091760080226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001542] [A001542.P1226442091760080226.a, A001542.P12377176778292333708.a] [A001109, A001109.P14455961844001046772.a]

end A001542

/-! ## A001542.P9307866530953736202

`A000129(n)*A002203(n)`
-/

namespace A001542.P9307866530953736202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n * A002203 n

end

end A001542.P9307866530953736202

namespace A001542

/-- `A000129(n)*A002203(n)` -/
def P9307866530953736202.Spec : Prop :=
  ∀ n, P9307866530953736202.a n = A001542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9307866530953736202.correct : P9307866530953736202.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001542] [A001542.P9307866530953736202.a, A001542.P12377176778292333708.a] [A000129, A000129.P3563729298025900801.a, A002203, A002203.P17775519618444720850.a]

end A001542

/-! ## A001542.P5714026856896824515

`((3+2*sqrt(2))^n-(3-2*sqrt(2))^n)/(2*sqrt(2))`
-/

namespace A001542.P5714026856896824515
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + 2 * Real.sqrt (2 : ℝ)) ^ n - (3 - 2 * Real.sqrt (2 : ℝ)) ^ n) / (2 * Real.sqrt (2 : ℝ))

end

end A001542.P5714026856896824515

namespace A001542

/-- `((3+2*sqrt(2))^n-(3-2*sqrt(2))^n)/(2*sqrt(2))` -/
def P5714026856896824515.Spec : Prop :=
  ∀ n, P5714026856896824515.a n = (A001542 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P5714026856896824515.correct : P5714026856896824515.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A001542, Nat.add_sub_cancel, A001542.P5714026856896824515.a, A001542.P12377176778292333708.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A001542, Nat.add_sub_cancel, A001542.P5714026856896824515.a, A001542.P12377176778292333708.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A001542

/-! ## A001542.P804748199674182043

`A001652(n)+A046090(n)-A001653(n+1)`
-/

namespace A001542.P804748199674182043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001652 n + A046090 n - A001653 (n + 1)

end

end A001542.P804748199674182043

namespace A001542

/-- `A001652(n)+A046090(n)-A001653(n+1)` -/
def P804748199674182043.Spec : Prop :=
  ∀ n, P804748199674182043.a n = A001542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P804748199674182043.correct : P804748199674182043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001542] [A001542.P804748199674182043.a, A001542.P12377176778292333708.a] [A001652, A001652.P6132989287930925608.a, A001653, A001653.P8010489916102110827.a, A046090, A046090.P5392901098654976716.a]

end A001542

/-! ## A001542.P12789896342937606131

`round(a(n-1)/(3-sqrt(8)))` with `a(0)=0, a(1)=2`
-/

namespace A001542.P12789896342937606131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ)))

end

end A001542.P12789896342937606131

namespace A001542

/-- `round(a(n-1)/(3-sqrt(8)))` -/
def P12789896342937606131.Spec : Prop :=
  ∀ n, P12789896342937606131.a n = A001542 n

end A001542

/-! ## A001542.P6672574883487822166

`∑[floor(a(n-1)/(3-sqrt(8)))]` with `a(0)=0, a(1)=2, a(2)=10`
-/

namespace A001542.P6672574883487822166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 10] fun n f1 =>
  ⌊(f1 (n - 1) : ℝ) / (3 - Real.sqrt (8 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001542.P6672574883487822166

namespace A001542

/-- `∑[floor(a(n-1)/(3-sqrt(8)))]` -/
def P6672574883487822166.Spec : Prop :=
  ∀ n, P6672574883487822166.a n = A001542 n

end A001542

/-! ## A001542.P14592911418704455105

`∑{#}[n, C(2*n, 2*#+1)*2^#]`
-/

namespace A001542.P14592911418704455105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * n) (2 * k + 1) * 2 ^ k

end

end A001542.P14592911418704455105

namespace A001542

/-- `∑{#}[n, C(2*n, 2*#+1)*2^#]` -/
def P14592911418704455105.Spec : Prop :=
  ∀ n, (P14592911418704455105.a n : ℤ) = A001542 n

end A001542

/-! ## A001542.P12236537315524086042

`record[a(n-2)-a(n-1)-a(n-1)]` with `a(0)=0, a(1)=-1`
-/

namespace A001542.P12236537315524086042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, -1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001542.P12236537315524086042

namespace A001542

/-- `record[a(n-2)-a(n-1)-a(n-1)]` -/
def P12236537315524086042.Spec : Prop :=
  ∀ n, P12236537315524086042.a n = A001542 n

end A001542

/-! ## A001542.P14514502226907733569

`1-A182188(n)`
-/

namespace A001542.P14514502226907733569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A182188 n

end

end A001542.P14514502226907733569

namespace A001542

/-- `1-A182188(n)` -/
def P14514502226907733569.Spec : Prop :=
  ∀ n, P14514502226907733569.a n = A001542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14514502226907733569.correct : P14514502226907733569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001542] [A001542.P14514502226907733569.a, A001542.P12377176778292333708.a] [A182188, A182188.P15232264858634727768.a]

end A001542

/-! ## A001542.P14087350548588909093

`A182189(n)-1`
-/

namespace A001542.P14087350548588909093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182189 n - 1

end

end A001542.P14087350548588909093

namespace A001542

/-- `A182189(n)-1` -/
def P14087350548588909093.Spec : Prop :=
  ∀ n, P14087350548588909093.a n = A001542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14087350548588909093.correct : P14087350548588909093.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001542] [A001542.P14087350548588909093.a, A001542.P12377176778292333708.a] [A182189, A182189.P11996278113594985545.a]

end A001542

/-! ## A001542.P11309410619682652722

`A000129(2*n)`
-/

namespace A001542.P11309410619682652722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (2 * n)

end

end A001542.P11309410619682652722

namespace A001542

/-- `A000129(2*n)` -/
def P11309410619682652722.Spec : Prop :=
  ∀ n, P11309410619682652722.a n = A001542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11309410619682652722.correct : P11309410619682652722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001542] [A001542.P11309410619682652722.a, A001542.P12377176778292333708.a] [A000129, A000129.P3563729298025900801.a]

end A001542

/-! ## A001542.P4279835215354872068

`A002965(4*n)`
-/

namespace A001542.P4279835215354872068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002965 (4 * n)

end

end A001542.P4279835215354872068

namespace A001542

/-- `A002965(4*n)` -/
def P4279835215354872068.Spec : Prop :=
  ∀ n, P4279835215354872068.a n = A001542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4279835215354872068.correct : P4279835215354872068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001542] [A001542.P4279835215354872068.a, A001542.P12377176778292333708.a] [A002965, A002965.P15097078351005189053.a]

end A001542

/-! ## A001542.P13474052308358834887

`A135153(4*n)`
-/

namespace A001542.P13474052308358834887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135153 (4 * n)

end

end A001542.P13474052308358834887

namespace A001542

/-- `A135153(4*n)` -/
def P13474052308358834887.Spec : Prop :=
  ∀ n, P13474052308358834887.a n = A001542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13474052308358834887.correct : P13474052308358834887.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001542] [A001542.P13474052308358834887.a, A001542.P12377176778292333708.a] [A135153, A135153.P17321168764094808209.a]

end A001542

/-! ## A001542.P13068200338746274590

`A249576(6*n)`
-/

namespace A001542.P13068200338746274590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249576 (6 * n)

end

end A001542.P13068200338746274590

namespace A001542

/-- `A249576(6*n)` -/
def P13068200338746274590.Spec : Prop :=
  ∀ n, P13068200338746274590.a n = A001542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13068200338746274590.correct : P13068200338746274590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001542] [A001542.P13068200338746274590.a, A001542.P12377176778292333708.a] [A249576, A249576.P1518874828092032459.a]

end A001542

/-! ## A001542.P17975021689451338670

`A116560(12*n)`
-/

namespace A001542.P17975021689451338670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116560 (12 * n)

end

end A001542.P17975021689451338670

namespace A001542

/-- `A116560(12*n)` -/
def P17975021689451338670.Spec : Prop :=
  ∀ n, P17975021689451338670.a n = A001542 n

end A001542

/-! ## A001542.P11858145080165985694

`abs(A176981(Δ[n²]))`
-/

namespace A001542.P11858145080165985694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A176981 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A001542.P11858145080165985694

namespace A001542

/-- `abs(A176981(Δ[n²]))` -/
def P11858145080165985694.Spec : Prop :=
  ∀ n, P11858145080165985694.a n = A001542 n

end A001542

/-! ## A001542.P10710209656855973166

`A126354(2*(n+1))`
-/

namespace A001542.P10710209656855973166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126354 (2 * (n + 1))

end

end A001542.P10710209656855973166

namespace A001542

/-- `A126354(2*(n+1))` -/
def P10710209656855973166.Spec : Prop :=
  ∀ n, P10710209656855973166.a n = A001542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10710209656855973166.correct : P10710209656855973166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001542] [A001542.P10710209656855973166.a, A001542.P12377176778292333708.a] [A126354, A126354.P1283488276151876874.a]

end A001542

/-! ## A001542.P1641582525156839301

`A111954(2*n)-1`
-/

namespace A001542.P1641582525156839301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111954 (2 * n) - 1

end

end A001542.P1641582525156839301

namespace A001542

/-- `A111954(2*n)-1` -/
def P1641582525156839301.Spec : Prop :=
  ∀ n, P1641582525156839301.a n = A001542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1641582525156839301.correct : P1641582525156839301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001542] [A001542.P1641582525156839301.a, A001542.P12377176778292333708.a] [A111954, A111954.P2161245122123074090.a, A000129, A000129.P3563729298025900801.a]

end A001542

/-!
# A001543: a(0) = 1, a(n) = 5 + Product_{i=0..n-1} a(i) for n > 0.

The programs for A001543, the canonical program `A001543.P1453245124516605314` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001543 has offset 0).

The definition of A001543 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001543.P1453245124516605314

`a(n-1)*(a(n-1)-5)+5` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001543

/-- `a(n-1)*(a(n-1)-5)+5` -/
def P1453245124516605314.Spec : Prop :=
  ∀ n, P1453245124516605314.a n = A001543 n

theorem P1453245124516605314.correct : P1453245124516605314.Spec := by
  intro n
  simp only [A001543]

end A001543

/-! ## A001543.P2420670402265739727

`5-(5-a(n-1))*a(n-1)` with `a(0)=1, a(1)=6`
-/

namespace A001543.P2420670402265739727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  5 - (5 - a (n - 1)) * a (n - 1)

end

end A001543.P2420670402265739727

namespace A001543

/-- `5-(5-a(n-1))*a(n-1)` -/
def P2420670402265739727.Spec : Prop :=
  ∀ n, P2420670402265739727.a n = A001543 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2420670402265739727.correct : P2420670402265739727.Spec := by
  intro n
  simp only [A001543, Nat.add_sub_cancel, A001543.P2420670402265739727.a, A001543.P1453245124516605314.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001543

/-! ## A001543.P14701328301301122505

`ratio[(a(n-1)+5)*a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A001543.P14701328301301122505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  (f1 (n - 1) + 5) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A001543.P14701328301301122505

namespace A001543

/-- `ratio[(a(n-1)+5)*a(n-1)]` -/
def P14701328301301122505.Spec : Prop :=
  ∀ n, P14701328301301122505.a n = (A001543 n : ℚ)

end A001543

/-!
# A001544: A nonlinear recurrence: a(n) = a(n-1)^2 - 6*a(n-1) + 6, with a(0) = 1, a(1) = 7.

The programs for A001544, the canonical program `A001544.P14579986796678757053` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001544 has offset 0).

The definition of A001544 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)²-6*a(n-1)+6` (program `A001544.P14579986796678757053`, by `A001544.P14579986796678757053.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001544.P14509805045045010423

`a(n-1)*(a(n-1)-6)+6` with `a(0)=1, a(1)=7`
-/

namespace A001544.P14509805045045010423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  a (n - 1) * (a (n - 1) - 6) + 6

end

end A001544.P14509805045045010423

namespace A001544

/-- `a(n-1)*(a(n-1)-6)+6` -/
def P14509805045045010423.Spec : Prop :=
  ∀ n, P14509805045045010423.a n = A001544 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14509805045045010423.correct : P14509805045045010423.Spec := by
  intro n
  simp only [A001544, Nat.add_sub_cancel, A001544.P14509805045045010423.a, A001544.P14579986796678757053.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001544

/-! ## A001544.P14579986796678757053

`a(n-1)²-6*a(n-1)+6` with `a(0)=1, a(1)=7`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001544

/-- `a(n-1)²-6*a(n-1)+6` -/
def P14579986796678757053.Spec : Prop :=
  ∀ n, P14579986796678757053.a n = A001544 n

theorem P14579986796678757053.correct : P14579986796678757053.Spec := by
  intro n
  simp only [A001544]

end A001544

/-! ## A001544.P6092759817113181491

`(3-a(n-1))²-3` with `a(0)=1, a(1)=7`
-/

namespace A001544.P6092759817113181491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  (3 - a (n - 1)) ^ 2 - 3

end

end A001544.P6092759817113181491

namespace A001544

/-- `(3-a(n-1))²-3` -/
def P6092759817113181491.Spec : Prop :=
  ∀ n, P6092759817113181491.a n = A001544 n

/-- Found by the tactic `unfold_ring`. -/
theorem P6092759817113181491.correct : P6092759817113181491.Spec := by
  intro n
  simp only [A001544, Nat.add_sub_cancel, A001544.P6092759817113181491.a, A001544.P14579986796678757053.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001544

/-! ## A001544.P18306792406127506112

`(3-a(n-1))^2-3` with `a(0)=1, a(1)=7`
-/

namespace A001544.P18306792406127506112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  (3 - a (n - 1)) ^ 2 - 3

end

end A001544.P18306792406127506112

namespace A001544

/-- `(3-a(n-1))^2-3` -/
def P18306792406127506112.Spec : Prop :=
  ∀ n, P18306792406127506112.a n = A001544 n

/-- Found by the tactic `unfold_ring`. -/
theorem P18306792406127506112.correct : P18306792406127506112.Spec := by
  intro n
  simp only [A001544, Nat.add_sub_cancel, A001544.P18306792406127506112.a, A001544.P14579986796678757053.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001544

/-! ## A001544.P7720990581002071623

`6-(6-a(n-1))*a(n-1)` with `a(0)=1, a(1)=7`
-/

namespace A001544.P7720990581002071623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  6 - (6 - a (n - 1)) * a (n - 1)

end

end A001544.P7720990581002071623

namespace A001544

/-- `6-(6-a(n-1))*a(n-1)` -/
def P7720990581002071623.Spec : Prop :=
  ∀ n, P7720990581002071623.a n = A001544 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7720990581002071623.correct : P7720990581002071623.Spec := by
  intro n
  simp only [A001544, Nat.add_sub_cancel, A001544.P7720990581002071623.a, A001544.P14579986796678757053.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001544

/-!
# A001545: a(n) = (5*n+1)*(5*n+4).

The programs for A001545, the canonical program `A001545.P4596200827424455748` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001545 has offset 0).

The definition of A001545 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5*n+1)*(5*n+4)` (program `A001545.P4596200827424455748`, by `A001545.P4596200827424455748.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001545.P3645839279298788223

`50*n+a(n-1)` with `a(0)=4`
-/

namespace A001545.P3645839279298788223
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  50 * n + a (n - 1)

end

end A001545.P3645839279298788223

namespace A001545

/-- `50*n+a(n-1)` -/
def P3645839279298788223.Spec : Prop :=
  ∀ n, (P3645839279298788223.a n : ℤ) = A001545 n

/-- Found by the tactic `induction_first_order`. -/
theorem P3645839279298788223.correct : P3645839279298788223.Spec := by
  intro n
  induction n with
  | zero => simp [A001545, A001545.P3645839279298788223.a, A001545.P4596200827424455748.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A001545, Nat.add_sub_cancel, A001545.P3645839279298788223.a, A001545.P4596200827424455748.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A001545

/-! ## A001545.P9690519965833129173

`ogf((4+42x+4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A001545.P9690519965833129173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 42, 4] [1, -3, 3, -1] n

end

end A001545.P9690519965833129173

namespace A001545

/-- `ogf((4+42x+4x^2)/(1-3x+3x^2-x^3))` -/
def P9690519965833129173.Spec : Prop :=
  ∀ n, P9690519965833129173.a n = A001545 n

/-- Found by the tactic `generating_function`. -/
theorem P9690519965833129173.correct : P9690519965833129173.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001545, Nat.add_sub_cancel, A001545.P9690519965833129173.a, A001545.P4596200827424455748.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001545

/-! ## A001545.P4596200827424455748

`(5*n+1)*(5*n+4)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001545

/-- `(5*n+1)*(5*n+4)` -/
def P4596200827424455748.Spec : Prop :=
  ∀ n, (P4596200827424455748.a n : ℤ) = A001545 n

theorem P4596200827424455748.correct : P4596200827424455748.Spec := by
  intro n
  simp only [A001545]

end A001545

/-! ## A001545.P268749959564160498

`50*A000217(n)+4`
-/

namespace A001545.P268749959564160498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  50 * A000217 n + 4

end

end A001545.P268749959564160498

namespace A001545

/-- `50*A000217(n)+4` -/
def P268749959564160498.Spec : Prop :=
  ∀ n, P268749959564160498.a n = A001545 n

/-- Found by the tactic `unfold_references`. -/
theorem P268749959564160498.correct : P268749959564160498.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P268749959564160498.a, A001545.P4596200827424455748.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001545

/-! ## A001545.P13526722394845011265

`25*lcm(n, n+1)+4`
-/

namespace A001545.P13526722394845011265
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  25 * Nat.lcm n (n + 1) + 4

end

end A001545.P13526722394845011265

namespace A001545

/-- `25*lcm(n, n+1)+4` -/
def P13526722394845011265.Spec : Prop :=
  ∀ n, (P13526722394845011265.a n : ℤ) = A001545 n

end A001545

/-! ## A001545.P16680779094107886654

`∑[a(n-1)+50]` with `a(0)=4, a(1)=50`
-/

namespace A001545.P16680779094107886654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 50] fun n f1 =>
  f1 (n - 1) + 50

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001545.P16680779094107886654

namespace A001545

/-- `∑[a(n-1)+50]` -/
def P16680779094107886654.Spec : Prop :=
  ∀ n, (P16680779094107886654.a n : ℤ) = A001545 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16680779094107886654.correct : P16680779094107886654.Spec := by
  sequence_tactic Tactics.keepers_merged [A001545] [A001545.P16680779094107886654.f1, A001545.P16680779094107886654.a, A001545.P4596200827424455748.a] []

end A001545

/-! ## A001545.P7146071365689674223

`A177059(n)-2`
-/

namespace A001545.P7146071365689674223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177059 n - 2

end

end A001545.P7146071365689674223

namespace A001545

/-- `A177059(n)-2` -/
def P7146071365689674223.Spec : Prop :=
  ∀ n, P7146071365689674223.a n = A001545 n

/-- Found by the tactic `unfold_references`. -/
theorem P7146071365689674223.correct : P7146071365689674223.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P7146071365689674223.a, A001545.P4596200827424455748.a, A177059, A177059.P11129240338913351021.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001545

/-! ## A001545.P4127873260801968781

`floor(sqrt(A001512(n)))`
-/

namespace A001545.P4127873260801968781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A001512 n)

end

end A001545.P4127873260801968781

namespace A001545

/-- `floor(sqrt(A001512(n)))` -/
def P4127873260801968781.Spec : Prop :=
  ∀ n, P4127873260801968781.a n = A001545 n

end A001545

/-! ## A001545.P6985420983248318219

`5*A124080(n)+4`
-/

namespace A001545.P6985420983248318219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A124080 n + 4

end

end A001545.P6985420983248318219

namespace A001545

/-- `5*A124080(n)+4` -/
def P6985420983248318219.Spec : Prop :=
  ∀ n, P6985420983248318219.a n = A001545 n

/-- Found by the tactic `unfold_references`. -/
theorem P6985420983248318219.correct : P6985420983248318219.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P6985420983248318219.a, A001545.P4596200827424455748.a, A124080, A124080.P13908832204994963490.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001545

/-! ## A001545.P10743388847033443232

`(A152161(n)-5)/4`
-/

namespace A001545.P10743388847033443232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152161 n - 5 : ℚ) / 4

end

end A001545.P10743388847033443232

namespace A001545

/-- `(A152161(n)-5)/4` -/
def P10743388847033443232.Spec : Prop :=
  ∀ n, P10743388847033443232.a n = (A001545 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10743388847033443232.correct : P10743388847033443232.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P10743388847033443232.a, A001545.P4596200827424455748.a, A152161, A152161.P9122304770913121613.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001545

/-! ## A001545.P14776649957850578084

`A016874(n)+5*n`
-/

namespace A001545.P14776649957850578084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016874 n + (5 * n : ℤ)

end

end A001545.P14776649957850578084

namespace A001545

/-- `A016874(n)+5*n` -/
def P14776649957850578084.Spec : Prop :=
  ∀ n, P14776649957850578084.a n = A001545 n

/-- Found by the tactic `unfold_references`. -/
theorem P14776649957850578084.correct : P14776649957850578084.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P14776649957850578084.a, A001545.P4596200827424455748.a, A016874, A016874.P17500456718272948104.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001545

/-! ## A001545.P11581287705971352151

`5*A062786(n+1)-1`
-/

namespace A001545.P11581287705971352151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A062786 (n + 1) - 1

end

end A001545.P11581287705971352151

namespace A001545

/-- `5*A062786(n+1)-1` -/
def P11581287705971352151.Spec : Prop :=
  ∀ n, P11581287705971352151.a n = A001545 n

/-- Found by the tactic `unfold_references`. -/
theorem P11581287705971352151.correct : P11581287705971352151.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P11581287705971352151.a, A001545.P4596200827424455748.a, A062786, A062786.P7119948337593956357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001545

/-! ## A001545.P10692585659610039593

`A124437(n+1)/2+4`
-/

namespace A001545.P10692585659610039593
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A124437 (n + 1) : ℚ) / 2 + 4

end

end A001545.P10692585659610039593

namespace A001545

/-- `A124437(n+1)/2+4` -/
def P10692585659610039593.Spec : Prop :=
  ∀ n, P10692585659610039593.a n = (A001545 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10692585659610039593.correct : P10692585659610039593.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P10692585659610039593.a, A001545.P4596200827424455748.a, A124437, A124437.P1710277921702904281.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001545

/-! ## A001545.P12805280455404684047

`A017413(n)+A007533(n)`
-/

namespace A001545.P12805280455404684047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017413 n + A007533 n

end

end A001545.P12805280455404684047

namespace A001545

/-- `A017413(n)+A007533(n)` -/
def P12805280455404684047.Spec : Prop :=
  ∀ n, P12805280455404684047.a n = A001545 n

/-- Found by the tactic `unfold_references`. -/
theorem P12805280455404684047.correct : P12805280455404684047.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P12805280455404684047.a, A001545.P4596200827424455748.a, A007533, A007533.P18197123027460240439.a, A017413, A017413.P11529384767991400928.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001545

/-! ## A001545.P14462151639600324981

`A163758(n)+A016826(n)`
-/

namespace A001545.P14462151639600324981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163758 n + A016826 n

end

end A001545.P14462151639600324981

namespace A001545

/-- `A163758(n)+A016826(n)` -/
def P14462151639600324981.Spec : Prop :=
  ∀ n, P14462151639600324981.a n = A001545 n

/-- Found by the tactic `unfold_references`. -/
theorem P14462151639600324981.correct : P14462151639600324981.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P14462151639600324981.a, A001545.P4596200827424455748.a, A016826, A016826.P3235835473290805917.a, A163758, A163758.P16330388119460632135.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001545

/-! ## A001545.P10197473699205094315

`A173308(n)+A108099(n)`
-/

namespace A001545.P10197473699205094315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173308 n + A108099 n

end

end A001545.P10197473699205094315

namespace A001545

/-- `A173308(n)+A108099(n)` -/
def P10197473699205094315.Spec : Prop :=
  ∀ n, P10197473699205094315.a n = A001545 n

/-- Found by the tactic `unfold_references`. -/
theorem P10197473699205094315.correct : P10197473699205094315.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P10197473699205094315.a, A001545.P4596200827424455748.a, A108099, A108099.P5915517825114269260.a, A173308, A173308.P4817436796078873519.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001545

/-! ## A001545.P3769458690535520345

`A262221(n)+A061793(n)`
-/

namespace A001545.P3769458690535520345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262221 n + A061793 n

end

end A001545.P3769458690535520345

namespace A001545

/-- `A262221(n)+A061793(n)` -/
def P3769458690535520345.Spec : Prop :=
  ∀ n, P3769458690535520345.a n = A001545 n

end A001545

/-! ## A001545.P8371225513557711075

`A085025(n)-A017293(n)`
-/

namespace A001545.P8371225513557711075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085025 n - A017293 n

end

end A001545.P8371225513557711075

namespace A001545

/-- `A085025(n)-A017293(n)` -/
def P8371225513557711075.Spec : Prop :=
  ∀ n, P8371225513557711075.a n = A001545 n

/-- Found by the tactic `unfold_references`. -/
theorem P8371225513557711075.correct : P8371225513557711075.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P8371225513557711075.a, A001545.P4596200827424455748.a, A017293, A017293.P18006279673560884615.a, A085025, A085025.P12929221770582698111.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001545

/-! ## A001545.P14418204180754533117

`A177060(n)-A260955(n)`
-/

namespace A001545.P14418204180754533117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177060 n - A260955 n

end

end A001545.P14418204180754533117

namespace A001545

/-- `A177060(n)-A260955(n)` -/
def P14418204180754533117.Spec : Prop :=
  ∀ n, P14418204180754533117.a n = A001545 n

/-- Found by the tactic `unfold_references`. -/
theorem P14418204180754533117.correct : P14418204180754533117.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P14418204180754533117.a, A001545.P4596200827424455748.a, A177060, A177060.P646170667136550175.a, A260955, A260955.P4305537005508239230.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001545

/-! ## A001545.P9519867425279155512

`A001512(n)/A177059(n)`
-/

namespace A001545.P9519867425279155512
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001512 n : ℚ) / (A177059 n : ℚ)

end

end A001545.P9519867425279155512

namespace A001545

/-- `A001512(n)/A177059(n)` -/
def P9519867425279155512.Spec : Prop :=
  ∀ n, P9519867425279155512.a n = (A001545 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9519867425279155512.correct : P9519867425279155512.Spec := by
  intro n
  simp only [A001545, Nat.add_sub_cancel, A001545.P9519867425279155512.a, A001545.P4596200827424455748.a, A001512, A001512.P9157317935228116840.a, A177059, A177059.P11129240338913351021.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001545

/-!
# A001546: a(n) = (8*n+1)*(8*n+3)*(8*n+5)*(8*n+7).

The programs for A001546, the canonical program `A001546.P354867769616688424` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001546 has offset 0).

The definition of A001546 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(8*n+1)*(8*n+3)*(8*n+5)*(8*n+7)` (program `A001546.P354867769616688424`, by `A001546.P354867769616688424.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001546.P354867769616688424

`(8*n+1)*(8*n+3)*(8*n+5)*(8*n+7)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001546

/-- `(8*n+1)*(8*n+3)*(8*n+5)*(8*n+7)` -/
def P354867769616688424.Spec : Prop :=
  ∀ n, (P354867769616688424.a n : ℤ) = A001546 n

theorem P354867769616688424.correct : P354867769616688424.Spec := by
  intro n
  simp only [A001546]

end A001546

/-! ## A001546.P9059132613962906823

`A154633(2*n)`
-/

namespace A001546.P9059132613962906823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154633 (2 * n)

end

end A001546.P9059132613962906823

namespace A001546

/-- `A154633(2*n)` -/
def P9059132613962906823.Spec : Prop :=
  ∀ n, P9059132613962906823.a n = A001546 n

/-- Found by the tactic `unfold_references`. -/
theorem P9059132613962906823.correct : P9059132613962906823.Spec := by
  intro n
  simp only [A001546, Nat.add_sub_cancel, A001546.P9059132613962906823.a, A001546.P354867769616688424.a, A154633, A154633.P14126936611580261868.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001546

/-! ## A001546.P7820239461252649743

`lcm(A001533(n), A177065(n))`
-/

namespace A001546.P7820239461252649743
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001533 n) (A177065 n)

end

end A001546.P7820239461252649743

namespace A001546

/-- `lcm(A001533(n), A177065(n))` -/
def P7820239461252649743.Spec : Prop :=
  ∀ n, (P7820239461252649743.a n : ℤ) = A001546 n

end A001546

/-! ## A001546.P6446136311705029974

`A190577(8*n+1)`
-/

namespace A001546.P6446136311705029974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190577 (8 * n + 1)

end

end A001546.P6446136311705029974

namespace A001546

/-- `A190577(8*n+1)` -/
def P6446136311705029974.Spec : Prop :=
  ∀ n, P6446136311705029974.a n = A001546 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6446136311705029974.correct : P6446136311705029974.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001546] [A001546.P6446136311705029974.a, A001546.P354867769616688424.a] [A190577, A190577.P9160508914732484109.a]

end A001546

/-! ## A001546.P7353401516427820129

`A117465(8*n+5)`
-/

namespace A001546.P7353401516427820129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117465 (8 * n + 5)

end

end A001546.P7353401516427820129

namespace A001546

/-- `A117465(8*n+5)` -/
def P7353401516427820129.Spec : Prop :=
  ∀ n, P7353401516427820129.a n = A001546 n

end A001546

/-!
# A001547: a(n) = (7*n+1)*(7*n+2)*(7*n+4).

The programs for A001547, the canonical program `A001547.P8176319230087830890` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001547 has offset 0).

The definition of A001547 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7*n+1)*(7*n+2)*(7*n+4)` (program `A001547.P8176319230087830890`, by `A001547.P8176319230087830890.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001547.P8176319230087830890

`(7*n+1)*(7*n+2)*(7*n+4)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001547

/-- `(7*n+1)*(7*n+2)*(7*n+4)` -/
def P8176319230087830890.Spec : Prop :=
  ∀ n, (P8176319230087830890.a n : ℤ) = A001547 n

theorem P8176319230087830890.correct : P8176319230087830890.Spec := by
  intro n
  simp only [A001547]

end A001547

/-! ## A001547.P6342453988533788505

`A016994(n)+A017007(n)-1`
-/

namespace A001547.P6342453988533788505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016994 n + (A017007 n - 1)

end

end A001547.P6342453988533788505

namespace A001547

/-- `A016994(n)+A017007(n)-1` -/
def P6342453988533788505.Spec : Prop :=
  ∀ n, P6342453988533788505.a n = A001547 n

/-- Found by the tactic `unfold_references`. -/
theorem P6342453988533788505.correct : P6342453988533788505.Spec := by
  intro n
  simp only [A001547, Nat.add_sub_cancel, A001547.P6342453988533788505.a, A001547.P8176319230087830890.a, A016994, A016994.P4148273372767867206.a, A017007, A017007.P13790534247703720753.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001547

/-! ## A001547.P10588648343506164408

`(7*n+1)*A017018(n)-A016993(n)`
-/

namespace A001547.P10588648343506164408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n + 1 : ℤ) * A017018 n - A016993 n

end

end A001547.P10588648343506164408

namespace A001547

/-- `(7*n+1)*A017018(n)-A016993(n)` -/
def P10588648343506164408.Spec : Prop :=
  ∀ n, P10588648343506164408.a n = A001547 n

/-- Found by the tactic `unfold_references`. -/
theorem P10588648343506164408.correct : P10588648343506164408.Spec := by
  intro n
  simp only [A001547, Nat.add_sub_cancel, A001547.P10588648343506164408.a, A001547.P8176319230087830890.a, A016993, A016993.P16783903167149097063.a, A017018, A017018.P18030190463073795086.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001547

/-! ## A001547.P7204467588362547147

`A317637(7*n+1)`
-/

namespace A001547.P7204467588362547147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317637 (7 * n + 1)

end

end A001547.P7204467588362547147

namespace A001547

/-- `A317637(7*n+1)` -/
def P7204467588362547147.Spec : Prop :=
  ∀ n, P7204467588362547147.a n = A001547 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7204467588362547147.correct : P7204467588362547147.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001547] [A001547.P7204467588362547147.a, A001547.P8176319230087830890.a] []

end A001547

/-! ## A001547.P5091694036579825638

`filter[A081437(n)-(n+1), #%7]`
-/

namespace A001547.P5091694036579825638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081437 n - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 7 = 1) n)

end

end A001547.P5091694036579825638

namespace A001547

/-- `filter[A081437(n)-(n+1), #%7]` -/
def P5091694036579825638.Spec : Prop :=
  ∀ n, P5091694036579825638.a n = A001547 n

end A001547

/-! ## A001547.P18210909463418849087

`A085490(A017005(n))-A017005(n)`
-/

namespace A001547.P18210909463418849087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085490 (A017005 n).toNat - A017005 n

end

end A001547.P18210909463418849087

namespace A001547

/-- `A085490(A017005(n))-A017005(n)` -/
def P18210909463418849087.Spec : Prop :=
  ∀ n, P18210909463418849087.a n = A001547 n

end A001547

/-! ## A001547.P17878169480212287067

`A152619(A016993(n))-A016993(n)`
-/

namespace A001547.P17878169480212287067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152619 (A016993 n).toNat - A016993 n

end

end A001547.P17878169480212287067

namespace A001547

/-- `A152619(A016993(n))-A016993(n)` -/
def P17878169480212287067.Spec : Prop :=
  ∀ n, P17878169480212287067.a n = A001547 n

end A001547

/-!
# A001548: Number of connected linear spaces with n (unlabeled) points.

The programs for A001548, there is no canonical definition to state claims against.
-/

/-! ## A001548.P6111497508103466040

`A228944(a(n-1)-(a(n-3)²-a(n-1)²))` with `a(0)=1, a(1)=1, a(2)=0, a(3)=1, a(4)=1`
-/

namespace A001548.P6111497508103466040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0, 1, 1] fun n a =>
  A228944 (a (n - 1) - (a (n - 3) ^ 2 - a (n - 1) ^ 2)).toNat

end

end A001548.P6111497508103466040

/-! ## A001548.P6333881685103490375

`A339376(A194279(n+1))`
-/

namespace A001548.P6333881685103490375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339376 (A194279 (n + 1)).toNat

end

end A001548.P6333881685103490375

/-! ## A001548.P18211706459168992089

`A064876(A302126((2-n)²))`
-/

namespace A001548.P18211706459168992089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064876 (A302126 ((2 - (n : ℤ)) ^ 2).toNat).toNat

end

end A001548.P18211706459168992089

/-! ## A001548.P5692710677140087863

`A069160(A119611(n+1)+3)`
-/

namespace A001548.P5692710677140087863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069160 (A119611 (n + 1) + 3).toNat

end

end A001548.P5692710677140087863

/-! ## A001548.P13074136531736160248

`round(A019536(n+1)/A368097(n+2))`
-/

namespace A001548.P13074136531736160248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A019536 (n + 1) : ℚ) / (A368097 (n + 2) : ℚ))

end

end A001548.P13074136531736160248

/-!
# A001549: Related to Gilbreath conjecture.

The programs for A001549, there is no canonical definition to state claims against.
-/

/-! ## A001549.P6177103253431993864

`record[A133310(n)+A000232(A133310(n))]`
-/

namespace A001549.P6177103253431993864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133310 n + A000232 (A133310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001549.P6177103253431993864

/-! ## A001549.P11852519721247395118

`record[A003603(n+1)+A000232(A003603(n+1))]`
-/

namespace A001549.P11852519721247395118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003603 (n + 1) + A000232 (A003603 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001549.P11852519721247395118

/-! ## A001549.P16469286206666268416

`record[A094727(n+1)+A000232(A094727(n+1))]`
-/

namespace A001549.P16469286206666268416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094727 (n + 1) + A000232 (A094727 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001549.P16469286206666268416

/-! ## A001549.P15052116555850451772

`record[A026238(n+2)+A000232(A026238(n+2))]`
-/

namespace A001549.P15052116555850451772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026238 (n + 2) + A000232 (A026238 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001549.P15052116555850451772

/-! ## A001549.P8212139148827193797

`record[A228179(n+2)+A000232(A228179(n+2))]`
-/

namespace A001549.P8212139148827193797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228179 (n + 2) + A000232 (A228179 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001549.P8212139148827193797

/-! ## A001549.P2546475212677628544

`record[A092543(n+1)+A000232(A092543(n+1))]`
-/

namespace A001549.P2546475212677628544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092543 (n + 1) + A000232 (A092543 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001549.P2546475212677628544

/-!
# A001550: a(n) = 1^n + 2^n + 3^n.

The programs for A001550, the canonical program `A001550.P5500954164040164324` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001550 has offset 0).

The definition of A001550 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1^n+2^n+3^n` (program `A001550.P5500954164040164324`, by `A001550.P5500954164040164324.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001550.P1461169715829142149

`1+2^n+3^n`
-/

namespace A001550.P1461169715829142149
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 ^ n + 3 ^ n

end

end A001550.P1461169715829142149

namespace A001550

/-- `1+2^n+3^n` -/
def P1461169715829142149.Spec : Prop :=
  ∀ n, (P1461169715829142149.a n : ℤ) = A001550 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1461169715829142149.correct : P1461169715829142149.Spec := by
  intro n
  simp only [A001550, Nat.add_sub_cancel, A001550.P1461169715829142149.a, A001550.P5500954164040164324.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001550

/-! ## A001550.P6812011845064958544

`ogf((3-12x+11x^2)/(1-6x+11x^2-6x^3))`
-/

namespace A001550.P6812011845064958544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -12, 11] [1, -6, 11, -6] n

end

end A001550.P6812011845064958544

namespace A001550

/-- `ogf((3-12x+11x^2)/(1-6x+11x^2-6x^3))` -/
def P6812011845064958544.Spec : Prop :=
  ∀ n, P6812011845064958544.a n = A001550 n

/-- Found by the tactic `generating_function`. -/
theorem P6812011845064958544.correct : P6812011845064958544.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001550, Nat.add_sub_cancel, A001550.P6812011845064958544.a, A001550.P5500954164040164324.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001550

/-! ## A001550.P5500954164040164324

`1^n+2^n+3^n`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001550

/-- `1^n+2^n+3^n` -/
def P5500954164040164324.Spec : Prop :=
  ∀ n, (P5500954164040164324.a n : ℤ) = A001550 n

theorem P5500954164040164324.correct : P5500954164040164324.Spec := by
  intro n
  simp only [A001550]

end A001550

/-! ## A001550.P17616165008660687174

`5*a(n-1)-6*a(n-2)+2` with `a(0)=3, a(1)=6`
-/

namespace A001550.P17616165008660687174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 6] fun n a =>
  5 * a (n - 1) - 6 * a (n - 2) + 2

end

end A001550.P17616165008660687174

namespace A001550

/-- `5*a(n-1)-6*a(n-2)+2` -/
def P17616165008660687174.Spec : Prop :=
  ∀ n, P17616165008660687174.a n = A001550 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17616165008660687174.correct : P17616165008660687174.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A001550, Nat.add_sub_cancel, A001550.P17616165008660687174.a, A001550.P5500954164040164324.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A001550, Nat.add_sub_cancel, A001550.P17616165008660687174.a, A001550.P5500954164040164324.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A001550

/-! ## A001550.P10539602575154439022

`∑{#}[2, (1+#)^n]`
-/

namespace A001550.P10539602575154439022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (1 + k) ^ n

end

end A001550.P10539602575154439022

namespace A001550

/-- `∑{#}[2, (1+#)^n]` -/
def P10539602575154439022.Spec : Prop :=
  ∀ n, (P10539602575154439022.a n : ℤ) = A001550 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10539602575154439022.correct : P10539602575154439022.Spec := by
  sequence_tactic Tactics.keepers_merged [A001550] [A001550.P10539602575154439022.f1, A001550.P10539602575154439022.a, A001550.P5500954164040164324.a] []

end A001550

/-! ## A001550.P18374870190232284299

`abs(∑{#}[2, (3-#)^n])`
-/

namespace A001550.P18374870190232284299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ k ∈ Finset.range (f1 n + 1), (3 - (k : ℤ)) ^ n|

end

end A001550.P18374870190232284299

namespace A001550

/-- `abs(∑{#}[2, (3-#)^n])` -/
def P18374870190232284299.Spec : Prop :=
  ∀ n, P18374870190232284299.a n = A001550 n

end A001550

/-! ## A001550.P17198147807007519775

`∑[6*(a(n-1)-a(n-2))-a(n-1)]` with `a(0)=3, a(1)=3, a(2)=8`
-/

namespace A001550.P17198147807007519775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 3, 8] fun n f1 =>
  6 * (f1 (n - 1) - f1 (n - 2)) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001550.P17198147807007519775

namespace A001550

/-- `∑[6*(a(n-1)-a(n-2))-a(n-1)]` -/
def P17198147807007519775.Spec : Prop :=
  ∀ n, P17198147807007519775.a n = A001550 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17198147807007519775.correct : P17198147807007519775.Spec := by
  sequence_tactic Tactics.keepers_merged [A001550] [A001550.P17198147807007519775.f1, A001550.P17198147807007519775.a, A001550.P5500954164040164324.a] []

end A001550

/-! ## A001550.P6047415548762501639

`abs(1-A173657(n))`
-/

namespace A001550.P6047415548762501639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A173657 n|

end

end A001550.P6047415548762501639

namespace A001550

/-- `abs(1-A173657(n))` -/
def P6047415548762501639.Spec : Prop :=
  ∀ n, P6047415548762501639.a n = A001550 n

end A001550

/-! ## A001550.P13112679806934535768

`Δ[A094374(n)+n]`
-/

namespace A001550.P13112679806934535768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094374 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001550.P13112679806934535768

namespace A001550

/-- `Δ[A094374(n)+n]` -/
def P13112679806934535768.Spec : Prop :=
  ∀ n, P13112679806934535768.a n = A001550 n

end A001550

/-! ## A001550.P15185865133537310379

`Δ[A099754(n)+n]`
-/

namespace A001550.P15185865133537310379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099754 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001550.P15185865133537310379

namespace A001550

/-- `Δ[A099754(n)+n]` -/
def P15185865133537310379.Spec : Prop :=
  ∀ n, P15185865133537310379.a n = A001550 n

end A001550

/-! ## A001550.P13342041800373223244

`∑{d}[-a(n-1), A000005(#)^n]` with `a(0)=4`
-/

namespace A001550.P13342041800373223244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000005 d ^ n

end

end A001550.P13342041800373223244

namespace A001550

/-- `∑{d}[-a(n-1), A000005(#)^n]` -/
def P13342041800373223244.Spec : Prop :=
  ∀ n, P13342041800373223244.a n = A001550 n

end A001550

/-! ## A001550.P14115669114751736681

`(A134350(n)+5)/2`
-/

namespace A001550.P14115669114751736681
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134350 n + 5 : ℚ) / 2

end

end A001550.P14115669114751736681

namespace A001550

/-- `(A134350(n)+5)/2` -/
def P14115669114751736681.Spec : Prop :=
  ∀ n, P14115669114751736681.a n = (A001550 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14115669114751736681.correct : P14115669114751736681.Spec := by
  intro n
  simp only [A001550, Nat.add_sub_cancel, A001550.P14115669114751736681.a, A001550.P5500954164040164324.a, A134350, A134350.P725072325556105248.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001550

/-! ## A001550.P11001050161393545279

`Δ[A120846(n)-A003462(n)]`
-/

namespace A001550.P11001050161393545279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120846 n - A003462 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001550.P11001050161393545279

namespace A001550

/-- `Δ[A120846(n)-A003462(n)]` -/
def P11001050161393545279.Spec : Prop :=
  ∀ n, P11001050161393545279.a n = A001550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11001050161393545279.correct : P11001050161393545279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001550] [A001550.P11001050161393545279.f1, A001550.P11001050161393545279.a, A001550.P5500954164040164324.a] [A003462, A003462.P13985754852886705544.a, A120846, A120846.P3344464937255522886.a]

end A001550

/-! ## A001550.P13104211761304339758

`Δ[A005126(n)+A000244(n)/2]`
-/

namespace A001550.P13104211761304339758
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005126 n : ℚ) + (A000244 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001550.P13104211761304339758

namespace A001550

/-- `Δ[A005126(n)+A000244(n)/2]` -/
def P13104211761304339758.Spec : Prop :=
  ∀ n, P13104211761304339758.a n = (A001550 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13104211761304339758.correct : P13104211761304339758.Spec := by
  intro n
  simp only [A001550, Nat.add_sub_cancel, A001550.P13104211761304339758.f1, A001550.P13104211761304339758.a, A001550.P5500954164040164324.a, A000244, A000244.P17162167222172810417.a, A005126, A005126.P13923731135522732508.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001550

/-! ## A001550.P9581058709346147907

`(A052919(n+1)+A000051(n+1))/2`
-/

namespace A001550.P9581058709346147907
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052919 (n + 1) + A000051 (n + 1) : ℚ) / 2

end

end A001550.P9581058709346147907

namespace A001550

/-- `(A052919(n+1)+A000051(n+1))/2` -/
def P9581058709346147907.Spec : Prop :=
  ∀ n, P9581058709346147907.a n = (A001550 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9581058709346147907.correct : P9581058709346147907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001550] [A001550.P9581058709346147907.a, A001550.P5500954164040164324.a] [A000051, A000051.P14067217022188782580.a, A052919, A052919.P10447713765188693554.a]

end A001550

/-! ## A001550.P10106012830381267902

`(A083318(n+1)+A052919(n+1))/2`
-/

namespace A001550.P10106012830381267902
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083318 (n + 1) + A052919 (n + 1) : ℚ) / 2

end

end A001550.P10106012830381267902

namespace A001550

/-- `(A083318(n+1)+A052919(n+1))/2` -/
def P10106012830381267902.Spec : Prop :=
  ∀ n, P10106012830381267902.a n = (A001550 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10106012830381267902.correct : P10106012830381267902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001550] [A001550.P10106012830381267902.a, A001550.P5500954164040164324.a] [A052919, A052919.P10447713765188693554.a, A083318, A083318.P12261063635234226654.a]

end A001550

/-! ## A001550.P17912316211639195004

`A199110(n)%A304168(n+1)`
-/

namespace A001550.P17912316211639195004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A199110 n) (A304168 (n + 1))

end

end A001550.P17912316211639195004

namespace A001550

/-- `A199110(n)%A304168(n+1)` -/
def P17912316211639195004.Spec : Prop :=
  ∀ n, P17912316211639195004.a n = A001550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17912316211639195004.correct : P17912316211639195004.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001550] [A001550.P17912316211639195004.a, A001550.P5500954164040164324.a] [A199110, A199110.P7196430325754821755.a, A304168, A304168.P5038810226415938535.a]

end A001550

/-! ## A001550.P11664084873557892459

`record[A137688(n)+A140303(n)+1]`
-/

namespace A001550.P11664084873557892459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137688 n + (A140303 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001550.P11664084873557892459

namespace A001550

/-- `record[A137688(n)+A140303(n)+1]` -/
def P11664084873557892459.Spec : Prop :=
  ∀ n, P11664084873557892459.a n = A001550 n

end A001550

/-!
# A001551: a(n) = 1^n + 2^n + 3^n + 4^n.

The programs for A001551, the canonical program `A001551.P8158220615333084517` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001551 has offset 0).

The definition of A001551 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1^n+2^n+3^n+4^n` (program `A001551.P8158220615333084517`, by `A001551.P8158220615333084517.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001551.P8158220615333084517

`1^n+2^n+3^n+4^n`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001551

/-- `1^n+2^n+3^n+4^n` -/
def P8158220615333084517.Spec : Prop :=
  ∀ n, (P8158220615333084517.a n : ℤ) = A001551 n

theorem P8158220615333084517.correct : P8158220615333084517.Spec := by
  intro n
  simp only [A001551]

end A001551

/-! ## A001551.P16602098494007921446

`∑{#}[3, (1+#)^n]`
-/

namespace A001551.P16602098494007921446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (1 + k) ^ n

end

end A001551.P16602098494007921446

namespace A001551

/-- `∑{#}[3, (1+#)^n]` -/
def P16602098494007921446.Spec : Prop :=
  ∀ n, (P16602098494007921446.a n : ℤ) = A001551 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16602098494007921446.correct : P16602098494007921446.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001551] [A001551.P16602098494007921446.f1, A001551.P16602098494007921446.a, A001551.P8158220615333084517.a] []

end A001551

/-! ## A001551.P7749418081764161754

`abs(∑{#}[3, (4-#)^n])`
-/

namespace A001551.P7749418081764161754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ k ∈ Finset.range (f1 n + 1), (4 - (k : ℤ)) ^ n|

end

end A001551.P7749418081764161754

namespace A001551

/-- `abs(∑{#}[3, (4-#)^n])` -/
def P7749418081764161754.Spec : Prop :=
  ∀ n, P7749418081764161754.a n = A001551 n

end A001551

/-! ## A001551.P1112784310848266437

`2*A196836(n)`
-/

namespace A001551.P1112784310848266437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A196836 n

end

end A001551.P1112784310848266437

namespace A001551

/-- `2*A196836(n)` -/
def P1112784310848266437.Spec : Prop :=
  ∀ n, P1112784310848266437.a n = A001551 n

end A001551

/-! ## A001551.P4867147432792413625

`2*(A134064(n)+3^n)`
-/

namespace A001551.P4867147432792413625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A134064 n + (3 ^ n : ℤ))

end

end A001551.P4867147432792413625

namespace A001551

/-- `2*(A134064(n)+3^n)` -/
def P4867147432792413625.Spec : Prop :=
  ∀ n, P4867147432792413625.a n = A001551 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4867147432792413625.correct : P4867147432792413625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001551] [A001551.P4867147432792413625.a, A001551.P8158220615333084517.a] [A134064, A134064.P13391840900391876294.a]

end A001551

/-! ## A001551.P3163928013981225877

`abs(A254028(n)-A254030(n))`
-/

namespace A001551.P3163928013981225877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A254028 n - A254030 n|

end

end A001551.P3163928013981225877

namespace A001551

/-- `abs(A254028(n)-A254030(n))` -/
def P3163928013981225877.Spec : Prop :=
  ∀ n, P3163928013981225877.a n = A001551 n

end A001551

/-! ## A001551.P15946259978772684671

`2*(A007582(n)+A007051(n))`
-/

namespace A001551.P15946259978772684671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A007582 n + A007051 n)

end

end A001551.P15946259978772684671

namespace A001551

/-- `2*(A007582(n)+A007051(n))` -/
def P15946259978772684671.Spec : Prop :=
  ∀ n, P15946259978772684671.a n = A001551 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15946259978772684671.correct : P15946259978772684671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001551] [A001551.P15946259978772684671.a, A001551.P8158220615333084517.a] [A007051, A007051.P7538091996316338365.a, A007582, A007582.P14418958717774849752.a]

end A001551

/-! ## A001551.P7800714745672448154

`2*(A053154(n)+A034472(n))`
-/

namespace A001551.P7800714745672448154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A053154 n + A034472 n)

end

end A001551.P7800714745672448154

namespace A001551

/-- `2*(A053154(n)+A034472(n))` -/
def P7800714745672448154.Spec : Prop :=
  ∀ n, P7800714745672448154.a n = A001551 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7800714745672448154.correct : P7800714745672448154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001551] [A001551.P7800714745672448154.a, A001551.P8158220615333084517.a] [A034472, A034472.P6935477064191477456.a, A053154, A053154.P4433292248845548129.a]

end A001551

/-! ## A001551.P5806632385331385245

`2*(A134169(n)+A094374(n))`
-/

namespace A001551.P5806632385331385245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A134169 n + A094374 n)

end

end A001551.P5806632385331385245

namespace A001551

/-- `2*(A134169(n)+A094374(n))` -/
def P5806632385331385245.Spec : Prop :=
  ∀ n, P5806632385331385245.a n = A001551 n

end A001551

/-! ## A001551.P10453067738819187307

`2*(A124302(n+1)+A005418(2*n+1))`
-/

namespace A001551.P10453067738819187307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A124302 (n + 1) + A005418 (2 * n + 1))

end

end A001551.P10453067738819187307

namespace A001551

/-- `2*(A124302(n+1)+A005418(2*n+1))` -/
def P10453067738819187307.Spec : Prop :=
  ∀ n, P10453067738819187307.a n = A001551 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10453067738819187307.correct : P10453067738819187307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001551] [A001551.P10453067738819187307.a, A001551.P8158220615333084517.a] [A005418, A005418.P8346751238457652040.a, A124302, A124302.P7197067930557024172.a]

end A001551

/-! ## A001551.P15417279940976610989

`2*(A007581(n+1)-A056473(2*(n+1)))`
-/

namespace A001551.P15417279940976610989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A007581 (n + 1) - A056473 (2 * (n + 1)))

end

end A001551.P15417279940976610989

namespace A001551

/-- `2*(A007581(n+1)-A056473(2*(n+1)))` -/
def P15417279940976610989.Spec : Prop :=
  ∀ n, P15417279940976610989.a n = A001551 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15417279940976610989.correct : P15417279940976610989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001551] [A001551.P15417279940976610989.a, A001551.P8158220615333084517.a] [A007581, A007581.P15232168184730947590.a, A056473, A056473.P9083471138701612040.a]

end A001551

/-! ## A001551.P5249897823641367170

`2*(A007581(n+1)-A056510(2*n+1))`
-/

namespace A001551.P5249897823641367170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A007581 (n + 1) - A056510 (2 * n + 1))

end

end A001551.P5249897823641367170

namespace A001551

/-- `2*(A007581(n+1)-A056510(2*n+1))` -/
def P5249897823641367170.Spec : Prop :=
  ∀ n, P5249897823641367170.a n = A001551 n

end A001551

/-!
# A001552: a(n) = 1^n + 2^n + ... + 5^n.

The programs for A001552, the canonical program `A001552.P2305574518595139067` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001552 has offset 0).

The definition of A001552 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001552.P10085844848023241568

`∑{#}[4, (#+1)^n]`
-/

namespace A001552.P10085844848023241568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1) ^ n

end

end A001552.P10085844848023241568

namespace A001552

/-- `∑{#}[4, (#+1)^n]` -/
def P10085844848023241568.Spec : Prop :=
  ∀ n, (P10085844848023241568.a n : ℤ) = A001552 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P10085844848023241568.correct : P10085844848023241568.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001552] [A001552.P10085844848023241568.f1, A001552.P10085844848023241568.a, A001552.P2305574518595139067.a] []

end A001552

/-! ## A001552.P1262551898271421344

`abs(∑{#}[4, (5-#)^n])`
-/

namespace A001552.P1262551898271421344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ k ∈ Finset.range (f1 n + 1), (5 - (k : ℤ)) ^ n|

end

end A001552.P1262551898271421344

namespace A001552

/-- `abs(∑{#}[4, (5-#)^n])` -/
def P1262551898271421344.Spec : Prop :=
  ∀ n, P1262551898271421344.a n = A001552 n

end A001552

/-! ## A001552.P2305574518595139067

`1+2^n+3^n+4^n+5^n`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001552

/-- `1+2^n+3^n+4^n+5^n` -/
def P2305574518595139067.Spec : Prop :=
  ∀ n, (P2305574518595139067.a n : ℤ) = A001552 n

theorem P2305574518595139067.correct : P2305574518595139067.Spec := by
  intro n
  simp only [A001552]

end A001552

/-! ## A001552.P12373387227870559051

`abs(A254030(n)-A254031(n))`
-/

namespace A001552.P12373387227870559051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A254030 n - A254031 n|

end

end A001552.P12373387227870559051

namespace A001552

/-- `abs(A254030(n)-A254031(n))` -/
def P12373387227870559051.Spec : Prop :=
  ∀ n, P12373387227870559051.a n = A001552 n

end A001552

/-! ## A001552.P1504130440942514326

`xor(1, A074532(n)+A000244(n))`
-/

namespace A001552.P1504130440942514326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A074532 n + A000244 n)

end

end A001552.P1504130440942514326

namespace A001552

/-- `xor(1, A074532(n)+A000244(n))` -/
def P1504130440942514326.Spec : Prop :=
  ∀ n, P1504130440942514326.a n = A001552 n

end A001552

/-!
# A001553: a(n) = 1^n + 2^n + ... + 6^n.

The programs for A001553, the canonical program `A001553.P11361571009777096566` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001553 has offset 0).

The definition of A001553 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001553.P13617174312078944732

`∑{#}[5, (1+#)^n]`
-/

namespace A001553.P13617174312078944732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (1 + k) ^ n

end

end A001553.P13617174312078944732

namespace A001553

/-- `∑{#}[5, (1+#)^n]` -/
def P13617174312078944732.Spec : Prop :=
  ∀ n, (P13617174312078944732.a n : ℤ) = A001553 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13617174312078944732.correct : P13617174312078944732.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001553] [A001553.P13617174312078944732.f1, A001553.P13617174312078944732.a, A001553.P11361571009777096566.a] []

end A001553

/-! ## A001553.P11361571009777096566

`1+2^n+3^n+4^n+5^n+6^n`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001553

/-- `1+2^n+3^n+4^n+5^n+6^n` -/
def P11361571009777096566.Spec : Prop :=
  ∀ n, (P11361571009777096566.a n : ℤ) = A001553 n

theorem P11361571009777096566.correct : P11361571009777096566.Spec := by
  intro n
  simp only [A001553]

end A001553

/-! ## A001553.P14795256501546449762

`abs(A254031(n)-A254144(n))`
-/

namespace A001553.P14795256501546449762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A254031 n - A254144 n|

end

end A001553.P14795256501546449762

namespace A001553

/-- `abs(A254031(n)-A254144(n))` -/
def P14795256501546449762.Spec : Prop :=
  ∀ n, P14795256501546449762.a n = A001553 n

end A001553

/-! ## A001553.P16641215203175197120

`A308477(A000124(n+7)-(n+1))`
-/

namespace A001553.P16641215203175197120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308477 (A000124 (n + 7) - (n + 1 : ℤ)).toNat

end

end A001553.P16641215203175197120

namespace A001553

/-- `A308477(A000124(n+7)-(n+1))` -/
def P16641215203175197120.Spec : Prop :=
  ∀ n, P16641215203175197120.a n = A001553 n

end A001553

/-!
# A001554: a(n) = 1^n + 2^n + ... + 7^n.

The programs for A001554, the canonical program `A001554.P2025650633643354615` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001554 has offset 0).

The definition of A001554 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001554.P2025650633643354615

`1+2^n+3^n+4^n+5^n+6^n+7^n`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001554

/-- `1+2^n+3^n+4^n+5^n+6^n+7^n` -/
def P2025650633643354615.Spec : Prop :=
  ∀ n, (P2025650633643354615.a n : ℤ) = A001554 n

theorem P2025650633643354615.correct : P2025650633643354615.Spec := by
  intro n
  simp only [A001554]

end A001554

/-! ## A001554.P528272142672243979

`∑{#}[6, (#+1)^n]`
-/

namespace A001554.P528272142672243979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1) ^ n

end

end A001554.P528272142672243979

namespace A001554

/-- `∑{#}[6, (#+1)^n]` -/
def P528272142672243979.Spec : Prop :=
  ∀ n, (P528272142672243979.a n : ℤ) = A001554 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P528272142672243979.correct : P528272142672243979.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001554] [A001554.P528272142672243979.f1, A001554.P528272142672243979.a, A001554.P2025650633643354615.a] []

end A001554

/-! ## A001554.P1304439309984769074

`abs(A254144(n)-A254145(n))`
-/

namespace A001554.P1304439309984769074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A254144 n - A254145 n|

end

end A001554.P1304439309984769074

namespace A001554

/-- `abs(A254144(n)-A254145(n))` -/
def P1304439309984769074.Spec : Prop :=
  ∀ n, P1304439309984769074.a n = A001554 n

end A001554

/-! ## A001554.P7283256373452380406

`A103438(A000217(n+7)+7)`
-/

namespace A001554.P7283256373452380406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103438 (A000217 (n + 7) + 7).toNat

end

end A001554.P7283256373452380406

namespace A001554

/-- `A103438(A000217(n+7)+7)` -/
def P7283256373452380406.Spec : Prop :=
  ∀ n, P7283256373452380406.a n = A001554 n

end A001554

/-! ## A001554.P15537442915821637385

`A192001(A052905(n+4)-1)`
-/

namespace A001554.P15537442915821637385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192001 (A052905 (n + 4) - 1).toNat

end

end A001554.P15537442915821637385

namespace A001554

/-- `A192001(A052905(n+4)-1)` -/
def P15537442915821637385.Spec : Prop :=
  ∀ n, P15537442915821637385.a n = A001554 n

end A001554

/-!
# A001555: a(n) = 1^n + 2^n + ... + 8^n.

The programs for A001555, the canonical program `A001555.P13748076003785863365` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001555 has offset 0).

The definition of A001555 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001555.P13748076003785863365

`A001554(n)+A001018(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A001555

/-- `A001554(n)+A001018(n)` -/
def P13748076003785863365.Spec : Prop :=
  ∀ n, P13748076003785863365.a n = A001555 n

theorem P13748076003785863365.correct : P13748076003785863365.Spec := by
  intro n
  simp only [A001555]

end A001555

/-! ## A001555.P2205006306341479226

`∑{#}[7, (1+#)^n]`
-/

namespace A001555.P2205006306341479226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (1 + k) ^ n

end

end A001555.P2205006306341479226

namespace A001555

/-- `∑{#}[7, (1+#)^n]` -/
def P2205006306341479226.Spec : Prop :=
  ∀ n, (P2205006306341479226.a n : ℤ) = A001555 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2205006306341479226.correct : P2205006306341479226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001555] [A001555.P2205006306341479226.f1, A001555.P2205006306341479226.a, A001555.P13748076003785863365.a] [A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a]

end A001555

/-! ## A001555.P4391403026598181187

`7^n+8^n+6^n+5^n+4^n+3^n+2^n+1`
-/

namespace A001555.P4391403026598181187
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 ^ n + 8 ^ n + 6 ^ n + 5 ^ n + 4 ^ n + 3 ^ n + 2 ^ n + 1

end

end A001555.P4391403026598181187

namespace A001555

/-- `7^n+8^n+6^n+5^n+4^n+3^n+2^n+1` -/
def P4391403026598181187.Spec : Prop :=
  ∀ n, (P4391403026598181187.a n : ℤ) = A001555 n

/-- Found by the tactic `unfold_references`. -/
theorem P4391403026598181187.correct : P4391403026598181187.Spec := by
  intro n
  simp only [A001555, Nat.add_sub_cancel, A001555.P4391403026598181187.a, A001555.P13748076003785863365.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001555

/-! ## A001555.P10471976648822410278

`abs(A254145(n)-A254146(n))`
-/

namespace A001555.P10471976648822410278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A254145 n - A254146 n|

end

end A001555.P10471976648822410278

namespace A001555

/-- `abs(A254145(n)-A254146(n))` -/
def P10471976648822410278.Spec : Prop :=
  ∀ n, P10471976648822410278.a n = A001555 n

end A001555

/-! ## A001555.P3015953047858536797

`record[A267470(n+1)%A267470(A233583(n+1))]`
-/

namespace A001555.P3015953047858536797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267470 (n + 1)) (A267470 (A233583 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001555.P3015953047858536797

namespace A001555

/-- `record[A267470(n+1)%A267470(A233583(n+1))]` -/
def P3015953047858536797.Spec : Prop :=
  ∀ n, P3015953047858536797.a n = A001555 n

end A001555

/-! ## A001555.P8442934157890792707

`abs(A001019(n)-A001556(n))`
-/

namespace A001555.P8442934157890792707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001019 n - A001556 n|

end

end A001555.P8442934157890792707

namespace A001555

/-- `abs(A001019(n)-A001556(n))` -/
def P8442934157890792707.Spec : Prop :=
  ∀ n, P8442934157890792707.a n = A001555 n

end A001555

/-!
# A001556: a(n) = 1^n + 2^n + ... + 9^n.

The programs for A001556, the canonical program `A001556.P2048726826330034795` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001556 has offset 0).

The definition of A001556 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001556.P2048726826330034795

`A001555(n)+A001019(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A001556

/-- `A001555(n)+A001019(n)` -/
def P2048726826330034795.Spec : Prop :=
  ∀ n, P2048726826330034795.a n = A001556 n

theorem P2048726826330034795.correct : P2048726826330034795.Spec := by
  intro n
  simp only [A001556]

end A001556

/-! ## A001556.P2264981577617597519

`∑{#}[8, (9-#)^n]`
-/

namespace A001556.P2264981577617597519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (9 - (k : ℤ)) ^ n

end

end A001556.P2264981577617597519

namespace A001556

/-- `∑{#}[8, (9-#)^n]` -/
def P2264981577617597519.Spec : Prop :=
  ∀ n, P2264981577617597519.a n = A001556 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2264981577617597519.correct : P2264981577617597519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001556] [A001556.P2264981577617597519.f1, A001556.P2264981577617597519.a, A001556.P2048726826330034795.a] [A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a]

end A001556

/-! ## A001556.P556632288392990768

`A001555(n)+9^n`
-/

namespace A001556.P556632288392990768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001555 n + (9 ^ n : ℤ)

end

end A001556.P556632288392990768

namespace A001556

/-- `A001555(n)+9^n` -/
def P556632288392990768.Spec : Prop :=
  ∀ n, P556632288392990768.a n = A001556 n

/-- Found by the tactic `unfold_references`. -/
theorem P556632288392990768.correct : P556632288392990768.Spec := by
  intro n
  simp only [A001556, Nat.add_sub_cancel, A001556.P556632288392990768.a, A001556.P2048726826330034795.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001556

/-! ## A001556.P15096890836366274322

`∑{digits}[A050289(n+1), #^n]`
-/

namespace A001556.P15096890836366274322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050289 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ n).sum

end

end A001556.P15096890836366274322

namespace A001556

/-- `∑{digits}[A050289(n+1), #^n]` -/
def P15096890836366274322.Spec : Prop :=
  ∀ n, (P15096890836366274322.a n : ℤ) = A001556 n

end A001556

/-! ## A001556.P12312314635553171948

`A254147(n)-A254146(n)`
-/

namespace A001556.P12312314635553171948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254147 n - A254146 n

end

end A001556.P12312314635553171948

namespace A001556

/-- `A254147(n)-A254146(n)` -/
def P12312314635553171948.Spec : Prop :=
  ∀ n, P12312314635553171948.a n = A001556 n

/-- Found by the tactic `unfold_references`. -/
theorem P12312314635553171948.correct : P12312314635553171948.Spec := by
  intro n
  simp only [A001556, Nat.add_sub_cancel, A001556.P12312314635553171948.a, A001556.P2048726826330034795.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A254146, A254146.P6523098754647194470.a, A254147, A254147.P9685819170958152587.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A254145, A254145.P1687355752389577353.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001556

/-! ## A001556.P15070508331868173454

`A270369(n+1)-A147996(n+1)`
-/

namespace A001556.P15070508331868173454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270369 (n + 1) - A147996 (n + 1)

end

end A001556.P15070508331868173454

namespace A001556

/-- `A270369(n+1)-A147996(n+1)` -/
def P15070508331868173454.Spec : Prop :=
  ∀ n, P15070508331868173454.a n = A001556 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15070508331868173454.correct : P15070508331868173454.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001556] [A001556.P15070508331868173454.a, A001556.P2048726826330034795.a] [A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A147996, A147996.P16434051188611962821.a, A270369, A270369.P13136369714176242248.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a]

end A001556

/-! ## A001556.P1160718636627591480

`A001576(n)+A074580(n)+A001579(n)`
-/

namespace A001556.P1160718636627591480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001576 n + (A074580 n + A001579 n)

end

end A001556.P1160718636627591480

namespace A001556

/-- `A001576(n)+A074580(n)+A001579(n)` -/
def P1160718636627591480.Spec : Prop :=
  ∀ n, P1160718636627591480.a n = A001556 n

/-- Found by the tactic `unfold_references`. -/
theorem P1160718636627591480.correct : P1160718636627591480.Spec := by
  intro n
  simp only [A001556, Nat.add_sub_cancel, A001556.P1160718636627591480.a, A001556.P2048726826330034795.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A001576, A001576.P9239399266946801083.a, A001579, A001579.P3415454411227846950.a, A074580, A074580.P17802850478880268909.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001556

/-! ## A001556.P706657872578527010

`A001550(n)+A074580(n)+A074561(n)`
-/

namespace A001556.P706657872578527010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001550 n + (A074580 n + A074561 n)

end

end A001556.P706657872578527010

namespace A001556

/-- `A001550(n)+A074580(n)+A074561(n)` -/
def P706657872578527010.Spec : Prop :=
  ∀ n, P706657872578527010.a n = A001556 n

/-- Found by the tactic `unfold_references`. -/
theorem P706657872578527010.correct : P706657872578527010.Spec := by
  intro n
  simp only [A001556, Nat.add_sub_cancel, A001556.P706657872578527010.a, A001556.P2048726826330034795.a, A001019, A001019.P4632907595368420400.a, A001550, A001550.P5500954164040164324.a, A001555, A001555.P13748076003785863365.a, A074561, A074561.P7977343402559612284.a, A074580, A074580.P17802850478880268909.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001556

/-! ## A001556.P7408465287817283668

`A001557(n)-A011557(n)`
-/

namespace A001556.P7408465287817283668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001557 n - A011557 n

end

end A001556.P7408465287817283668

namespace A001556

/-- `A001557(n)-A011557(n)` -/
def P7408465287817283668.Spec : Prop :=
  ∀ n, P7408465287817283668.a n = A001556 n

/-- Found by the tactic `unfold_references`. -/
theorem P7408465287817283668.correct : P7408465287817283668.Spec := by
  intro n
  simp only [A001556, Nat.add_sub_cancel, A001556.P7408465287817283668.a, A001556.P2048726826330034795.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A001557, A001557.P6866617434651115240.a, A011557, A011557.P11220211478167790856.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001556

/-! ## A001556.P8098331855003876493

`A103438(C(10+n, 2)+9)`
-/

namespace A001556.P8098331855003876493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103438 (Nat.choose (10 + n) 2 + 9)

end

end A001556.P8098331855003876493

namespace A001556

/-- `A103438(C(10+n, 2)+9)` -/
def P8098331855003876493.Spec : Prop :=
  ∀ n, P8098331855003876493.a n = A001556 n

end A001556

/-!
# A001557: a(n) = 1^n + 2^n + ... + 10^n.

The programs for A001557, the canonical program `A001557.P6866617434651115240` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001557 has offset 0).

The definition of A001557 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001557.P6866617434651115240

`A001556(n)+A011557(n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A001557

/-- `A001556(n)+A011557(n)` -/
def P6866617434651115240.Spec : Prop :=
  ∀ n, P6866617434651115240.a n = A001557 n

theorem P6866617434651115240.correct : P6866617434651115240.Spec := by
  intro n
  simp only [A001557]

end A001557

/-! ## A001557.P8801361465246105655

`∑{#}[9, (1+#)^n]`
-/

namespace A001557.P8801361465246105655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (1 + k) ^ n

end

end A001557.P8801361465246105655

namespace A001557

/-- `∑{#}[9, (1+#)^n]` -/
def P8801361465246105655.Spec : Prop :=
  ∀ n, (P8801361465246105655.a n : ℤ) = A001557 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8801361465246105655.correct : P8801361465246105655.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001557] [A001557.P8801361465246105655.f1, A001557.P8801361465246105655.a, A001557.P6866617434651115240.a] [A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a]

end A001557

/-! ## A001557.P142394456505303064

`10^n+A001556(n)`
-/

namespace A001557.P142394456505303064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) + A001556 n

end

end A001557.P142394456505303064

namespace A001557

/-- `10^n+A001556(n)` -/
def P142394456505303064.Spec : Prop :=
  ∀ n, P142394456505303064.a n = A001557 n

/-- Found by the tactic `unfold_references`. -/
theorem P142394456505303064.correct : P142394456505303064.Spec := by
  intro n
  simp only [A001557, Nat.add_sub_cancel, A001557.P142394456505303064.a, A001557.P6866617434651115240.a, A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001557

/-! ## A001557.P10881987516148451267

`10^n+A001555(n)+9^n`
-/

namespace A001557.P10881987516148451267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) + (A001555 n + (9 ^ n : ℤ))

end

end A001557.P10881987516148451267

namespace A001557

/-- `10^n+A001555(n)+9^n` -/
def P10881987516148451267.Spec : Prop :=
  ∀ n, P10881987516148451267.a n = A001557 n

/-- Found by the tactic `unfold_references`. -/
theorem P10881987516148451267.correct : P10881987516148451267.Spec := by
  intro n
  simp only [A001557, Nat.add_sub_cancel, A001557.P10881987516148451267.a, A001557.P6866617434651115240.a, A001555, A001555.P13748076003785863365.a, A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A001018, A001018.P5588564631493008987.a, A001019, A001019.P4632907595368420400.a, A001554, A001554.P2025650633643354615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001557

/-! ## A001557.P16915299363869916748

`A221904(n)+A001555(n)`
-/

namespace A001557.P16915299363869916748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221904 n + A001555 n

end

end A001557.P16915299363869916748

namespace A001557

/-- `A221904(n)+A001555(n)` -/
def P16915299363869916748.Spec : Prop :=
  ∀ n, P16915299363869916748.a n = A001557 n

/-- Found by the tactic `unfold_references`. -/
theorem P16915299363869916748.correct : P16915299363869916748.Spec := by
  intro n
  simp only [A001557, Nat.add_sub_cancel, A001557.P16915299363869916748.a, A001557.P6866617434651115240.a, A001555, A001555.P13748076003785863365.a, A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A221904, A221904.P15507213717070487276.a, A001018, A001018.P5588564631493008987.a, A001019, A001019.P4632907595368420400.a, A001554, A001554.P2025650633643354615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001557

/-! ## A001557.P12555689982924685866

`A254148(n)-A254147(n)`
-/

namespace A001557.P12555689982924685866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254148 n - A254147 n

end

end A001557.P12555689982924685866

namespace A001557

/-- `A254148(n)-A254147(n)` -/
def P12555689982924685866.Spec : Prop :=
  ∀ n, P12555689982924685866.a n = A001557 n

/-- Found by the tactic `unfold_references`. -/
theorem P12555689982924685866.correct : P12555689982924685866.Spec := by
  intro n
  simp only [A001557, Nat.add_sub_cancel, A001557.P12555689982924685866.a, A001557.P6866617434651115240.a, A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A254147, A254147.P9685819170958152587.a, A254148, A254148.P9928434026570908053.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A254146, A254146.P6523098754647194470.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, A254145, A254145.P1687355752389577353.a, A254144, A254144.P2458627174334544638.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001557

/-! ## A001557.P9055457688214893552

`A001019(n)+A011557(n)+A001555(n)`
-/

namespace A001557.P9055457688214893552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n + (A011557 n + A001555 n)

end

end A001557.P9055457688214893552

namespace A001557

/-- `A001019(n)+A011557(n)+A001555(n)` -/
def P9055457688214893552.Spec : Prop :=
  ∀ n, P9055457688214893552.a n = A001557 n

/-- Found by the tactic `unfold_references`. -/
theorem P9055457688214893552.correct : P9055457688214893552.Spec := by
  intro n
  simp only [A001557, Nat.add_sub_cancel, A001557.P9055457688214893552.a, A001557.P6866617434651115240.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001557

/-! ## A001557.P5012299167521202847

`10^n+A001550(n)+A074580(n)+A074561(n)`
-/

namespace A001557.P5012299167521202847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) + (A001550 n + (A074580 n + A074561 n))

end

end A001557.P5012299167521202847

namespace A001557

/-- `10^n+A001550(n)+A074580(n)+A074561(n)` -/
def P5012299167521202847.Spec : Prop :=
  ∀ n, P5012299167521202847.a n = A001557 n

/-- Found by the tactic `unfold_references`. -/
theorem P5012299167521202847.correct : P5012299167521202847.Spec := by
  intro n
  simp only [A001557, Nat.add_sub_cancel, A001557.P5012299167521202847.a, A001557.P6866617434651115240.a, A001550, A001550.P5500954164040164324.a, A001556, A001556.P2048726826330034795.a, A011557, A011557.P11220211478167790856.a, A074561, A074561.P7977343402559612284.a, A074580, A074580.P17802850478880268909.a, A001019, A001019.P4632907595368420400.a, A001555, A001555.P13748076003785863365.a, A001018, A001018.P5588564631493008987.a, A001554, A001554.P2025650633643354615.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001557

/-! ## A001557.P3813981938051291247

`A308477(A000217(n+10)+11)`
-/

namespace A001557.P3813981938051291247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308477 (A000217 (n + 10) + 11).toNat

end

end A001557.P3813981938051291247

namespace A001557

/-- `A308477(A000217(n+10)+11)` -/
def P3813981938051291247.Spec : Prop :=
  ∀ n, P3813981938051291247.a n = A001557 n

end A001557

/-!
# A001558: Number of hill-free Dyck paths of semilength n+3 and having length of first descent equal to 1 (a hill in a Dyck path is a peak at level 1).

The programs for A001558, the canonical program `A001558.P12122410934121705503` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001558 has offset 0).

The definition of A001558 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001558.P12122410934121705503

`A000957(n+4)-A000957(n+3)-A000957(n+2)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A001558

/-- `A000957(n+4)-A000957(n+3)-A000957(n+2)` -/
def P12122410934121705503.Spec : Prop :=
  ∀ n, P12122410934121705503.a n = A001558 n

theorem P12122410934121705503.correct : P12122410934121705503.Spec := by
  intro n
  simp only [A001558]

end A001558

/-! ## A001558.P16910187562876624015

`A118972(C(n+3, 2)+1)`
-/

namespace A001558.P16910187562876624015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118972 (Nat.choose (n + 3) 2 + 1)

end

end A001558.P16910187562876624015

namespace A001558

/-- `A118972(C(n+3, 2)+1)` -/
def P16910187562876624015.Spec : Prop :=
  ∀ n, P16910187562876624015.a n = A001558 n

end A001558

/-! ## A001558.P56570980543627791

`Δ[A289589(2+n)]`
-/

namespace A001558.P56570980543627791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289589 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001558.P56570980543627791

namespace A001558

/-- `Δ[A289589(2+n)]` -/
def P56570980543627791.Spec : Prop :=
  ∀ n, P56570980543627791.a n = A001558 n

end A001558

/-! ## A001558.P18073785895522658309

`A118973(n+2)-A104629(n)`
-/

namespace A001558.P18073785895522658309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118973 (n + 2) - A104629 n

end

end A001558.P18073785895522658309

namespace A001558

/-- `A118973(n+2)-A104629(n)` -/
def P18073785895522658309.Spec : Prop :=
  ∀ n, P18073785895522658309.a n = A001558 n

end A001558

/-! ## A001558.P3320862597672439374

`Δ[A104629(n)]-A000957(n+2)`
-/

namespace A001558.P3320862597672439374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104629 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000957 (n + 2)

end

end A001558.P3320862597672439374

namespace A001558

/-- `Δ[A104629(n)]-A000957(n+2)` -/
def P3320862597672439374.Spec : Prop :=
  ∀ n, P3320862597672439374.a n = A001558 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3320862597672439374.correct : P3320862597672439374.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001558] [A001558.P3320862597672439374.f1, A001558.P3320862597672439374.a, A001558.P12122410934121705503.a] []

end A001558

/-! ## A001558.P17870108649694207946

`A104629(n+1)-A000958(n+2)`
-/

namespace A001558.P17870108649694207946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104629 (n + 1) - A000958 (n + 2)

end

end A001558.P17870108649694207946

namespace A001558

/-- `A104629(n+1)-A000958(n+2)` -/
def P17870108649694207946.Spec : Prop :=
  ∀ n, P17870108649694207946.a n = A001558 n

/-- Found by the tactic `unfold_references`. -/
theorem P17870108649694207946.correct : P17870108649694207946.Spec := by
  intro n
  simp only [A001558, Nat.add_sub_cancel, A001558.P17870108649694207946.a, A001558.P12122410934121705503.a, A000957, A000957.P17024256012114130201.a, A000958, A000958.P9732772004639125395.a, A104629, A104629.P11080252807694944211.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001558

/-! ## A001558.P10364612866790727440

`A122920(n+1)-A000957(n+2)`
-/

namespace A001558.P10364612866790727440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122920 (n + 1) - A000957 (n + 2)

end

end A001558.P10364612866790727440

namespace A001558

/-- `A122920(n+1)-A000957(n+2)` -/
def P10364612866790727440.Spec : Prop :=
  ∀ n, P10364612866790727440.a n = A001558 n

end A001558

/-! ## A001558.P10128131458948216307

`A071724(n+2)-A104629(n+1)`
-/

namespace A001558.P10128131458948216307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071724 (n + 2) - A104629 (n + 1)

end

end A001558.P10128131458948216307

namespace A001558

/-- `A071724(n+2)-A104629(n+1)` -/
def P10128131458948216307.Spec : Prop :=
  ∀ n, P10128131458948216307.a n = A001558 n

end A001558

/-! ## A001558.P7601115460778567052

`A000958(n+3)-A000108(n+2)`
-/

namespace A001558.P7601115460778567052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000958 (n + 3) - A000108 (n + 2)

end

end A001558.P7601115460778567052

namespace A001558

/-- `A000958(n+3)-A000108(n+2)` -/
def P7601115460778567052.Spec : Prop :=
  ∀ n, P7601115460778567052.a n = A001558 n

end A001558

/-! ## A001558.P10928592565624865273

`A118973(n+2)-A000957(n+3)`
-/

namespace A001558.P10928592565624865273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118973 (n + 2) - A000957 (n + 3)

end

end A001558.P10928592565624865273

namespace A001558

/-- `A118973(n+2)-A000957(n+3)` -/
def P10928592565624865273.Spec : Prop :=
  ∀ n, P10928592565624865273.a n = A001558 n

end A001558

/-! ## A001558.P14488262288784742291

`A122920(n+1)+A122920(n)-A104629(n)`
-/

namespace A001558.P14488262288784742291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122920 (n + 1) + (A122920 n - A104629 n)

end

end A001558.P14488262288784742291

namespace A001558

/-- `A122920(n+1)+A122920(n)-A104629(n)` -/
def P14488262288784742291.Spec : Prop :=
  ∀ n, P14488262288784742291.a n = A001558 n

end A001558

/-! ## A001558.P7318840997282631961

`A122920(n+1)+A135336(n)-A135336(n+1)`
-/

namespace A001558.P7318840997282631961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122920 (n + 1) + (A135336 n - A135336 (n + 1))

end

end A001558.P7318840997282631961

namespace A001558

/-- `A122920(n+1)+A135336(n)-A135336(n+1)` -/
def P7318840997282631961.Spec : Prop :=
  ∀ n, P7318840997282631961.a n = A001558 n

end A001558

/-! ## A001558.P7848600282604380338

`A114495(n+2)+A114495(n+2)-A389115(n)`
-/

namespace A001558.P7848600282604380338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114495 (n + 2) + (A114495 (n + 2) - A389115 n)

end

end A001558.P7848600282604380338

namespace A001558

/-- `A114495(n+2)+A114495(n+2)-A389115(n)` -/
def P7848600282604380338.Spec : Prop :=
  ∀ n, P7848600282604380338.a n = A001558 n

end A001558

/-! ## A001558.P5976696740916619738

`2*A172025(n)-A172061(n)`
-/

namespace A001558.P5976696740916619738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A172025 n - A172061 n

end

end A001558.P5976696740916619738

namespace A001558

/-- `2*A172025(n)-A172061(n)` -/
def P5976696740916619738.Spec : Prop :=
  ∀ n, P5976696740916619738.a n = A001558 n

end A001558

/-! ## A001558.P1646802131333828829

`A065602(∑[n+2]+5)`
-/

namespace A001558.P1646802131333828829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065602 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A001558.P1646802131333828829

namespace A001558

/-- `A065602(∑[n+2]+5)` -/
def P1646802131333828829.Spec : Prop :=
  ∀ n, P1646802131333828829.a n = A001558 n

end A001558

/-! ## A001558.P4245011497234052777

`record[Δ[record[A167772(n)]]]`
-/

namespace A001558.P4245011497234052777
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167772 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001558.P4245011497234052777

namespace A001558

/-- `record[Δ[record[A167772(n)]]]` -/
def P4245011497234052777.Spec : Prop :=
  ∀ n, P4245011497234052777.a n = A001558 n

end A001558

/-! ## A001558.P7562133583102054226

`A167772(A167614(n+2))`
-/

namespace A001558.P7562133583102054226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167772 (A167614 (n + 2)).toNat

end

end A001558.P7562133583102054226

namespace A001558

/-- `A167772(A167614(n+2))` -/
def P7562133583102054226.Spec : Prop :=
  ∀ n, P7562133583102054226.a n = A001558 n

end A001558

/-!
# A001559: a(0) = 1, a(1) = 4; thereafter a(n)*(2n + 10) - a(n-1)*(11n + 35) + a(n-2)*(8n + 2) + a(n-3)*(15n + 7) + a(n-4)*(4n - 2) = 0.

The programs for A001559, the canonical program `A001559.P3290663552833298120` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001559 has offset 0).

The definition of A001559 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001559.P15983837409792640629

`A391408(n)+A391408(n)-A114495(n+2)`
-/

namespace A001559.P15983837409792640629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391408 n + (A391408 n - A114495 (n + 2))

end

end A001559.P15983837409792640629

namespace A001559

/-- `A391408(n)+A391408(n)-A114495(n+2)` -/
def P15983837409792640629.Spec : Prop :=
  ∀ n, P15983837409792640629.a n = A001559 n

end A001559

/-! ## A001559.P3290663552833298120

`A001558(n+1)-A104629(n+1)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A001559

/-- `A001558(n+1)-A104629(n+1)` -/
def P3290663552833298120.Spec : Prop :=
  ∀ n, P3290663552833298120.a n = A001559 n

theorem P3290663552833298120.correct : P3290663552833298120.Spec := by
  intro n
  simp only [A001559]

end A001559

/-! ## A001559.P6853216164987746513

`A122920(n+2)-A000958(n+3)`
-/

namespace A001559.P6853216164987746513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122920 (n + 2) - A000958 (n + 3)

end

end A001559.P6853216164987746513

namespace A001559

/-- `A122920(n+2)-A000958(n+3)` -/
def P6853216164987746513.Spec : Prop :=
  ∀ n, P6853216164987746513.a n = A001559 n

end A001559

/-! ## A001559.P9921372819849403588

`(A001558(n)+A000344(n+2))/2`
-/

namespace A001559.P9921372819849403588
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001558 n + A000344 (n + 2) : ℚ) / 2

end

end A001559.P9921372819849403588

namespace A001559

/-- `(A001558(n)+A000344(n+2))/2` -/
def P9921372819849403588.Spec : Prop :=
  ∀ n, P9921372819849403588.a n = (A001559 n : ℚ)

end A001559

/-! ## A001559.P7281588988995453188

`A071724(n+3)-A000958(n+4)`
-/

namespace A001559.P7281588988995453188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071724 (n + 3) - A000958 (n + 4)

end

end A001559.P7281588988995453188

namespace A001559

/-- `A071724(n+3)-A000958(n+4)` -/
def P7281588988995453188.Spec : Prop :=
  ∀ n, P7281588988995453188.a n = A001559 n

end A001559

/-! ## A001559.P17565511646086121173

`A001558(n+1)-(A001558(n)+A000958(n+2))`
-/

namespace A001559.P17565511646086121173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001558 (n + 1) - (A001558 n + A000958 (n + 2))

end

end A001559.P17565511646086121173

namespace A001559

/-- `A001558(n+1)-(A001558(n)+A000958(n+2))` -/
def P17565511646086121173.Spec : Prop :=
  ∀ n, P17565511646086121173.a n = A001559 n

/-- Found by the tactic `unfold_references`. -/
theorem P17565511646086121173.correct : P17565511646086121173.Spec := by
  intro n
  simp only [A001559, Nat.add_sub_cancel, A001559.P17565511646086121173.a, A001559.P3290663552833298120.a, A000958, A000958.P9732772004639125395.a, A001558, A001558.P12122410934121705503.a, A104629, A104629.P11080252807694944211.a, A000957, A000957.P17024256012114130201.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001559

/-! ## A001559.P7011401699120741741

`2*A172061(n)-A172062(n)`
-/

namespace A001559.P7011401699120741741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A172061 n - A172062 n

end

end A001559.P7011401699120741741

namespace A001559

/-- `2*A172061(n)-A172062(n)` -/
def P7011401699120741741.Spec : Prop :=
  ∀ n, P7011401699120741741.a n = A001559 n

end A001559

/-! ## A001559.P17178550123579811748

`A126093(∑[n+2]+3)`
-/

namespace A001559.P17178550123579811748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126093 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A001559.P17178550123579811748

namespace A001559

/-- `A126093(∑[n+2]+3)` -/
def P17178550123579811748.Spec : Prop :=
  ∀ n, P17178550123579811748.a n = A001559 n

end A001559

/-! ## A001559.P10181937995688172295

`A065602(A055999(n)+11)`
-/

namespace A001559.P10181937995688172295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065602 (A055999 n + 11).toNat

end

end A001559.P10181937995688172295

namespace A001559

/-- `A065602(A055999(n)+11)` -/
def P10181937995688172295.Spec : Prop :=
  ∀ n, P10181937995688172295.a n = A001559 n

end A001559

/-! ## A001559.P3245350231783083400

`A167772(A000124(n+4)+3)`
-/

namespace A001559.P3245350231783083400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167772 (A000124 (n + 4) + 3).toNat

end

end A001559.P3245350231783083400

namespace A001559

/-- `A167772(A000124(n+4)+3)` -/
def P3245350231783083400.Spec : Prop :=
  ∀ n, P3245350231783083400.a n = A001559 n

end A001559

/-!
# A001560: Numbers with an even number of partitions.

The programs for A001560, there is no canonical definition to state claims against.
-/

/-! ## A001560.P16295594410334543031

`comp[A052002(1+n)]`
-/

namespace A001560.P16295594410334543031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052002 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A001560.P16295594410334543031

/-! ## A001560.P16512074034936277426

`∪[A127219(n+1), A163096(n+1)]`
-/

namespace A001560.P16512074034936277426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127219 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001560.P16512074034936277426

/-! ## A001560.P3663788649816154656

`∪[A237278(n+1), A237280(n+1)]`
-/

namespace A001560.P3663788649816154656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237278 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001560.P3663788649816154656

/-! ## A001560.P17933035944672471807

`∪[A280288(n+1), A280290(n+1)]`
-/

namespace A001560.P17933035944672471807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280288 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280290 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001560.P17933035944672471807

/-! ## A001560.P7130499980316195711

`lt[0, A278478(n)]`
-/

namespace A001560.P7130499980316195711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278478 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A001560.P7130499980316195711

/-! ## A001560.P14053663870856235214

`lt[0, A355676(n)]`
-/

namespace A001560.P14053663870856235214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355676 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A001560.P14053663870856235214

/-! ## A001560.P13763937123745264562

`lt[1, A069935(n)]`
-/

namespace A001560.P13763937123745264562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069935 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A001560.P13763937123745264562

/-! ## A001560.P3602230890822261238

`eq[1, (1-A121062(n))²]`
-/

namespace A001560.P3602230890822261238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A121062 n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A001560.P3602230890822261238

/-! ## A001560.P4707733032697321505

`fp[A087177(n)]`
-/

namespace A001560.P4707733032697321505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087177 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A001560.P4707733032697321505

/-! ## A001560.P890694385300388222

`eq[0, A040051(n)]`
-/

namespace A001560.P890694385300388222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A001560.P890694385300388222

/-! ## A001560.P6011723635296631930

`lt[and(1, A260221(n)), 1]`
-/

namespace A001560.P6011723635296631930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A260221 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A001560.P6011723635296631930

/-! ## A001560.P9199691921856192526

`eq[2, A087173(n+1)]+1`
-/

namespace A001560.P9199691921856192526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087173 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A001560.P9199691921856192526

/-! ## A001560.P15748752425547132077

`eq[0, A000041(n)%2]`
-/

namespace A001560.P15748752425547132077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000041 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A001560.P15748752425547132077

/-! ## A001560.P922211703274497549

`eq[1, gcd(2, A000065(n))]`
-/

namespace A001560.P922211703274497549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A000065 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001560.P922211703274497549

/-! ## A001560.P3077150938507234334

`lt[and(1, ∑[A002865(n)]), 1]`
-/

namespace A001560.P3077150938507234334
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (∑ j ∈ Finset.range (n + 1), f2 j)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A001560.P3077150938507234334

/-! ## A001560.P12005392412576341317

`lt[A000041(n+1)%2, 1]+1`
-/

namespace A001560.P12005392412576341317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000041 (n + 1)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A001560.P12005392412576341317

/-! ## A001560.P9734075416653694333

`eq[0, and(1, A000041(n+2))]+2`
-/

namespace A001560.P9734075416653694333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A000041 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A001560.P9734075416653694333

/-! ## A001560.P7898593399327995698

`eq[0, and(1, A000041(2*n-n))]`
-/

namespace A001560.P7898593399327995698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A000041 (2 * n - n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A001560.P7898593399327995698

/-! ## A001560.P11693010184171429486

`eq[lcm(2, A183011(n)), A183011(n)]`
-/

namespace A001560.P11693010184171429486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A183011 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183011 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A001560.P11693010184171429486

/-!
# A001561: a(n) = (7*n+3)*(7*n+5)*(7*n+6).

The programs for A001561, the canonical program `A001561.P17353763104261085179` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001561 has offset 0).

The definition of A001561 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7*n+3)*(7*n+5)*(7*n+6)` (program `A001561.P17353763104261085179`, by `A001561.P17353763104261085179.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001561.P17353763104261085179

`(7*n+3)*(7*n+5)*(7*n+6)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001561

/-- `(7*n+3)*(7*n+5)*(7*n+6)` -/
def P17353763104261085179.Spec : Prop :=
  ∀ n, (P17353763104261085179.a n : ℤ) = A001561 n

theorem P17353763104261085179.correct : P17353763104261085179.Spec := by
  intro n
  simp only [A001561]

end A001561

/-! ## A001561.P13333138656922943846

`A017043(n)+1-A017054(n)`
-/

namespace A001561.P13333138656922943846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017043 n + (1 - A017054 n)

end

end A001561.P13333138656922943846

namespace A001561

/-- `A017043(n)+1-A017054(n)` -/
def P13333138656922943846.Spec : Prop :=
  ∀ n, P13333138656922943846.a n = A001561 n

/-- Found by the tactic `unfold_references`. -/
theorem P13333138656922943846.correct : P13333138656922943846.Spec := by
  intro n
  simp only [A001561, Nat.add_sub_cancel, A001561.P13333138656922943846.a, A001561.P17353763104261085179.a, A017043, A017043.P8390845589909305054.a, A017054, A017054.P13303956205180699826.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001561

/-! ## A001561.P3374351135167425402

`A017030(n)*A017053(n)-A017053(n)`
-/

namespace A001561.P3374351135167425402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017030 n * A017053 n - A017053 n

end

end A001561.P3374351135167425402

namespace A001561

/-- `A017030(n)*A017053(n)-A017053(n)` -/
def P3374351135167425402.Spec : Prop :=
  ∀ n, P3374351135167425402.a n = A001561 n

/-- Found by the tactic `unfold_references`. -/
theorem P3374351135167425402.correct : P3374351135167425402.Spec := by
  intro n
  simp only [A001561, Nat.add_sub_cancel, A001561.P3374351135167425402.a, A001561.P17353763104261085179.a, A017030, A017030.P16321582997434012825.a, A017053, A017053.P7458143650627556555.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001561

/-! ## A001561.P16837131180607672606

`A123972(A017041(n))-1`
-/

namespace A001561.P16837131180607672606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123972 (A017041 n).toNat - 1

end

end A001561.P16837131180607672606

namespace A001561

/-- `A123972(A017041(n))-1` -/
def P16837131180607672606.Spec : Prop :=
  ∀ n, P16837131180607672606.a n = A001561 n

end A001561

/-! ## A001561.P11328648798188870301

`A017043(n)-A005563(A017041(n))`
-/

namespace A001561.P11328648798188870301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017043 n - A005563 (A017041 n).toNat

end

end A001561.P11328648798188870301

namespace A001561

/-- `A017043(n)-A005563(A017041(n))` -/
def P11328648798188870301.Spec : Prop :=
  ∀ n, P11328648798188870301.a n = A001561 n

end A001561

/-!
# A001562: Numbers k such that (10^k + 1)/11 is a prime.

The programs for A001562, there is no canonical definition to state claims against.
-/

/-! ## A001562.P9304885696941949746

`1+2*A054416(n+1)`
-/

namespace A001562.P9304885696941949746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A054416 (n + 1)

end

end A001562.P9304885696941949746

/-! ## A001562.P16829881478436154891

`A054416(n+1)+A054416(n+1)+A007318(∑[n])`
-/

namespace A001562.P16829881478436154891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054416 (n + 1) + (A054416 (n + 1) + A007318 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A001562.P16829881478436154891

/-! ## A001562.P16992701198063646517

`A000108(C(2, n+2))+A054416(n+1)+A054416(n+1)`
-/

namespace A001562.P16992701198063646517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (Nat.choose 2 (n + 2)) + (A054416 (n + 1) + A054416 (n + 1))

end

end A001562.P16992701198063646517

/-! ## A001562.P6911305592684708760

`A000027(A054416(n+1)+A054416(n+1))+1`
-/

namespace A001562.P6911305592684708760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A054416 (n + 1) + A054416 (n + 1)).toNat + 1

end

end A001562.P6911305592684708760

/-! ## A001562.P12896777777933252424

`p?[A138920(n+1)]`
-/

namespace A001562.P12896777777933252424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138920 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A001562.P12896777777933252424

/-!
# A001563: a(n) = n*n! = (n+1)! - n!.

The programs for A001563, the canonical program `A001563.P7265670906522758193` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001563 has offset 0).

The definition of A001563 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*n!` (program `A001563.P7265670906522758193`, by `A001563.P7265670906522758193.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001563.P7265670906522758193

`n*n!`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001563

/-- `n*n!` -/
def P7265670906522758193.Spec : Prop :=
  ∀ n, (P7265670906522758193.a n : ℤ) = A001563 n

theorem P7265670906522758193.correct : P7265670906522758193.Spec := by
  intro n
  simp only [A001563]

end A001563

/-! ## A001563.P11962663784522868147

`(n+1)!-n!`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A001563.P11962663784522868147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) - (Nat.factorial n : ℤ)

end

end A001563.P11962663784522868147

namespace A001563

/-- `(n+1)!-n!` -/
def P11962663784522868147.Spec : Prop :=
  ∀ n, P11962663784522868147.a n = A001563 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P11962663784522868147.correct : P11962663784522868147.Spec := by
  intro n
  simp only [A001563, Nat.add_sub_cancel, A001563.P11962663784522868147.a, A001563.P7265670906522758193.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A001563

/-! ## A001563.P17787542451717601220

`Δ[n!]`
-/

namespace A001563.P17787542451717601220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A001563.P17787542451717601220

namespace A001563

/-- `Δ[n!]` -/
def P17787542451717601220.Spec : Prop :=
  ∀ n, P17787542451717601220.a n = A001563 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P17787542451717601220.correct : P17787542451717601220.Spec := by
  intro n
  simp only [A001563, Nat.add_sub_cancel, A001563.P17787542451717601220.f1, A001563.P17787542451717601220.a, A001563.P7265670906522758193.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A001563

/-! ## A001563.P15804273682788566297

`record[col(n)!]-n!`
-/

namespace A001563.P15804273682788566297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.triCol n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - (Nat.factorial n : ℤ)

end

end A001563.P15804273682788566297

namespace A001563

/-- `record[col(n)!]-n!` -/
def P15804273682788566297.Spec : Prop :=
  ∀ n, P15804273682788566297.a n = A001563 n

end A001563

/-! ## A001563.P15256325291895470810

`Δ[a(n-1)*n]` with `a(0)=1`
-/

namespace A001563.P15256325291895470810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A001563.P15256325291895470810

namespace A001563

/-- `Δ[a(n-1)*n]` -/
def P15256325291895470810.Spec : Prop :=
  ∀ n, P15256325291895470810.a n = A001563 n

end A001563

/-! ## A001563.P2951895932355762871

`Δ[∏[C(n, a(n-1))]]` with `a(0)=1`
-/

namespace A001563.P2951895932355762871
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  Nat.choose n (f2 (n - 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A001563.P2951895932355762871

namespace A001563

/-- `Δ[∏[C(n, a(n-1))]]` -/
def P2951895932355762871.Spec : Prop :=
  ∀ n, P2951895932355762871.a n = A001563 n

end A001563

/-! ## A001563.P4174834171253013578

`∏[round(sqrt(n²+1))]*n`
-/

namespace A001563.P4174834171253013578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * (n : ℤ)

end

end A001563.P4174834171253013578

namespace A001563

/-- `∏[round(sqrt(n²+1))]*n` -/
def P4174834171253013578.Spec : Prop :=
  ∀ n, P4174834171253013578.a n = A001563 n

end A001563

/-! ## A001563.P6984511891166775652

`record[lcm(n-1, n!)]-n!`
-/

namespace A001563.P6984511891166775652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - 1) (Nat.factorial n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - (Nat.factorial n : ℤ)

end

end A001563.P6984511891166775652

namespace A001563

/-- `record[lcm(n-1, n!)]-n!` -/
def P6984511891166775652.Spec : Prop :=
  ∀ n, P6984511891166775652.a n = A001563 n

end A001563

/-! ## A001563.P16544342048179856797

`∑{#}[n-1, (n-C(#, n))!]`
-/

namespace A001563.P16544342048179856797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.factorial ((n : ℤ) - (Nat.choose k n : ℤ)).toNat

end

end A001563.P16544342048179856797

namespace A001563

/-- `∑{#}[n-1, (n-C(#, n))!]` -/
def P16544342048179856797.Spec : Prop :=
  ∀ n, (P16544342048179856797.a n : ℤ) = A001563 n

end A001563

/-! ## A001563.P12734831184830613522

`n*∏[a(n-1)+1]` with `a(0)=1, a(1)=1`
-/

namespace A001563.P12734831184830613522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A001563.P12734831184830613522

namespace A001563

/-- `n*∏[a(n-1)+1]` -/
def P12734831184830613522.Spec : Prop :=
  ∀ n, (P12734831184830613522.a n : ℤ) = A001563 n

end A001563

/-!
# A001564: 2nd differences of factorial numbers.

The programs for A001564, the canonical program `A001564.P17765539125247951244` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001564 has offset 0).

The definition of A001564 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001564.P17765539125247951244

`(1+n+n²)*n!`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001564

/-- `(1+n+n²)*n!` -/
def P17765539125247951244.Spec : Prop :=
  ∀ n, (P17765539125247951244.a n : ℤ) = A001564 n

theorem P17765539125247951244.correct : P17765539125247951244.Spec := by
  intro n
  simp only [A001564]

end A001564

/-! ## A001564.P8158378267620577134

`A001563(n+1)-A001563(n)`
-/

namespace A001564.P8158378267620577134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001563 (n + 1) - A001563 n

end

end A001564.P8158378267620577134

namespace A001564

/-- `A001563(n+1)-A001563(n)` -/
def P8158378267620577134.Spec : Prop :=
  ∀ n, P8158378267620577134.a n = A001564 n

end A001564

/-! ## A001564.P16874466807902473318

`Δ[Δ[n!]]`
-/

namespace A001564.P16874466807902473318
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001564.P16874466807902473318

namespace A001564

/-- `Δ[Δ[n!]]` -/
def P16874466807902473318.Spec : Prop :=
  ∀ n, P16874466807902473318.a n = A001564 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P16874466807902473318.correct : P16874466807902473318.Spec := by
  intro n
  simp only [A001564, Nat.add_sub_cancel, A001564.P16874466807902473318.f2, A001564.P16874466807902473318.f1, A001564.P16874466807902473318.a, A001564.P17765539125247951244.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A001564

/-! ## A001564.P923766968704881725

`(fp[sqrt(n)]+n)*n!`
-/

namespace A001564.P923766968704881725
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 + n) * Nat.factorial n

end

end A001564.P923766968704881725

namespace A001564

/-- `(fp[sqrt(n)]+n)*n!` -/
def P923766968704881725.Spec : Prop :=
  ∀ n, (P923766968704881725.a n : ℤ) = A001564 n

end A001564

/-! ## A001564.P12535187019893556624

`∑{#}[2, n^#*n!]`
-/

namespace A001564.P12535187019893556624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), n ^ k * Nat.factorial n

end

end A001564.P12535187019893556624

namespace A001564

/-- `∑{#}[2, n^#*n!]` -/
def P12535187019893556624.Spec : Prop :=
  ∀ n, (P12535187019893556624.a n : ℤ) = A001564 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12535187019893556624.correct : P12535187019893556624.Spec := by
  sequence_tactic Tactics.keepers_merged [A001564] [A001564.P12535187019893556624.f1, A001564.P12535187019893556624.a, A001564.P17765539125247951244.a] []

end A001564

/-! ## A001564.P16663482397595040251

`n!*or(1, ∑[2*n])`
-/

namespace A001564.P16663482397595040251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001564.P16663482397595040251

namespace A001564

/-- `n!*or(1, ∑[2*n])` -/
def P16663482397595040251.Spec : Prop :=
  ∀ n, (P16663482397595040251.a n : ℤ) = A001564 n

end A001564

/-! ## A001564.P17839377284968657015

`xor(1, ∑[2*n])*n!`
-/

namespace A001564.P17839377284968657015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j) * Nat.factorial n

end

end A001564.P17839377284968657015

namespace A001564

/-- `xor(1, ∑[2*n])*n!` -/
def P17839377284968657015.Spec : Prop :=
  ∀ n, (P17839377284968657015.a n : ℤ) = A001564 n

end A001564

/-! ## A001564.P10301153934678094844

`Δ[Δ[n*a(n-1)]]` with `a(0)=1`
-/

namespace A001564.P10301153934678094844
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  n * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001564.P10301153934678094844

namespace A001564

/-- `Δ[Δ[n*a(n-1)]]` -/
def P10301153934678094844.Spec : Prop :=
  ∀ n, P10301153934678094844.a n = A001564 n

end A001564

/-! ## A001564.P47446499921252922

`n!+n*(n+1)!`
-/

namespace A001564.P47446499921252922
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n + n * Nat.factorial (n + 1)

end

end A001564.P47446499921252922

namespace A001564

/-- `n!+n*(n+1)!` -/
def P47446499921252922.Spec : Prop :=
  ∀ n, (P47446499921252922.a n : ℤ) = A001564 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P47446499921252922.correct : P47446499921252922.Spec := by
  intro n
  simp only [A001564, Nat.add_sub_cancel, A001564.P47446499921252922.a, A001564.P17765539125247951244.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A001564

/-! ## A001564.P16492699999102891211

`Δ[n/(n+1)*∏[n+1]]`
-/

namespace A001564.P16492699999102891211
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (n + 1 : ℚ) * ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001564.P16492699999102891211

namespace A001564

/-- `Δ[n/(n+1)*∏[n+1]]` -/
def P16492699999102891211.Spec : Prop :=
  ∀ n, P16492699999102891211.a n = (A001564 n : ℚ)

end A001564

/-!
# A001565: 3rd differences of factorial numbers.

The programs for A001565, the canonical program `A001565.P13638913885383872891` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001565 has offset 0).

The definition of A001565 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001565.P13638913885383872891

`(n^3+3*n²+5*n+2)*n!`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001565

/-- `(n^3+3*n²+5*n+2)*n!` -/
def P13638913885383872891.Spec : Prop :=
  ∀ n, (P13638913885383872891.a n : ℤ) = A001565 n

theorem P13638913885383872891.correct : P13638913885383872891.Spec := by
  intro n
  simp only [A001565]

end A001565

/-! ## A001565.P11959722135558025271

`Δ[Δ[Δ[n!]]]`
-/

namespace A001565.P11959722135558025271
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001565.P11959722135558025271

namespace A001565

/-- `Δ[Δ[Δ[n!]]]` -/
def P11959722135558025271.Spec : Prop :=
  ∀ n, P11959722135558025271.a n = A001565 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P11959722135558025271.correct : P11959722135558025271.Spec := by
  intro n
  simp only [A001565, Nat.add_sub_cancel, A001565.P11959722135558025271.f3, A001565.P11959722135558025271.f2, A001565.P11959722135558025271.f1, A001565.P11959722135558025271.a, A001565.P13638913885383872891.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A001565

/-! ## A001565.P10183496617793812

`Δ[Δ[Δ[a(n-1)*n]]]` with `a(0)=1`
-/

namespace A001565.P10183496617793812
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f3 =>
  f3 (n - 1) * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001565.P10183496617793812

namespace A001565

/-- `Δ[Δ[Δ[a(n-1)*n]]]` -/
def P10183496617793812.Spec : Prop :=
  ∀ n, P10183496617793812.a n = A001565 n

end A001565

/-! ## A001565.P9072223465234290818

`Δ[Δ[∏[n+1]/(n+1)*n]]`
-/

namespace A001565.P9072223465234290818
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℚ) / (n + 1 : ℚ) * (n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001565.P9072223465234290818

namespace A001565

/-- `Δ[Δ[∏[n+1]/(n+1)*n]]` -/
def P9072223465234290818.Spec : Prop :=
  ∀ n, P9072223465234290818.a n = (A001565 n : ℚ)

end A001565

/-! ## A001565.P4493064610915926943

`A116853(∑[n+3])`
-/

namespace A001565.P4493064610915926943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116853 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001565.P4493064610915926943

namespace A001565

/-- `A116853(∑[n+3])` -/
def P4493064610915926943.Spec : Prop :=
  ∀ n, P4493064610915926943.a n = A001565 n

end A001565

/-! ## A001565.P2527080391223534598

`A061312(∑[n+2]+3)`
-/

namespace A001565.P2527080391223534598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061312 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A001565.P2527080391223534598

namespace A001565

/-- `A061312(∑[n+2]+3)` -/
def P2527080391223534598.Spec : Prop :=
  ∀ n, P2527080391223534598.a n = A001565 n

end A001565

/-! ## A001565.P376693028333801909

`A068106(∑[n+3]+n+3)`
-/

namespace A001565.P376693028333801909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068106 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A001565.P376693028333801909

namespace A001565

/-- `A068106(∑[n+3]+n+3)` -/
def P376693028333801909.Spec : Prop :=
  ∀ n, P376693028333801909.a n = A001565 n

end A001565

/-! ## A001565.P6573671655343350400

`A047920(A167614(n+2))`
-/

namespace A001565.P6573671655343350400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 (A167614 (n + 2)).toNat

end

end A001565.P6573671655343350400

namespace A001565

/-- `A047920(A167614(n+2))` -/
def P6573671655343350400.Spec : Prop :=
  ∀ n, P6573671655343350400.a n = A001565 n

end A001565

/-! ## A001565.P3992616156306155148

`A000142(n)*A094792(n)`
-/

namespace A001565.P3992616156306155148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A094792 n

end

end A001565.P3992616156306155148

namespace A001565

/-- `A000142(n)*A094792(n)` -/
def P3992616156306155148.Spec : Prop :=
  ∀ n, P3992616156306155148.a n = A001565 n

/-- Found by the tactic `unfold_references`. -/
theorem P3992616156306155148.correct : P3992616156306155148.Spec := by
  intro n
  simp only [A001565, Nat.add_sub_cancel, A001565.P3992616156306155148.a, A001565.P13638913885383872891.a, A000142, A000142.P3272619076580183195.a, A094792, A094792.P13284551861407983223.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001565

/-! ## A001565.P13305586334842981443

`A007680(n)+A002775(n+1)`
-/

namespace A001565.P13305586334842981443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007680 n + A002775 (n + 1)

end

end A001565.P13305586334842981443

namespace A001565

/-- `A007680(n)+A002775(n+1)` -/
def P13305586334842981443.Spec : Prop :=
  ∀ n, P13305586334842981443.a n = A001565 n

end A001565

/-!
# A001566: a(0) = 3; thereafter, a(n) = a(n-1)^2 - 2.

The programs for A001566, the canonical program `A001566.P13627623403973856705` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001566 has offset 0).

The definition of A001566 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)²-2` (program `A001566.P13627623403973856705`, by `A001566.P13627623403973856705.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001566.P13627623403973856705

`a(n-1)²-2` with `a(0)=3`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001566

/-- `a(n-1)²-2` -/
def P13627623403973856705.Spec : Prop :=
  ∀ n, P13627623403973856705.a n = A001566 n

theorem P13627623403973856705.correct : P13627623403973856705.Spec := by
  intro n
  simp only [A001566]

end A001566

/-! ## A001566.P10399958627131355337

`ceil((ϕ^2^n)²)`
-/

namespace A001566.P10399958627131355337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.goldenRatio ^ 2 ^ n) ^ 2⌉

end

end A001566.P10399958627131355337

namespace A001566

/-- `ceil((ϕ^2^n)²)` -/
def P10399958627131355337.Spec : Prop :=
  ∀ n, P10399958627131355337.a n = A001566 n

end A001566

/-! ## A001566.P10328097659084844891

`a(n-1)^2-2` with `a(0)=3`
-/

namespace A001566.P10328097659084844891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) ^ 2 - 2

end

end A001566.P10328097659084844891

namespace A001566

/-- `a(n-1)^2-2` -/
def P10328097659084844891.Spec : Prop :=
  ∀ n, P10328097659084844891.a n = A001566 n

/-- Found by the tactic `unfold`. -/
theorem P10328097659084844891.correct : P10328097659084844891.Spec := by
  intro n
  simp only [A001566, Nat.add_sub_cancel, A001566.P10328097659084844891.a, A001566.P13627623403973856705.a, SequenceMachineLib.memo_apply]

end A001566

/-! ## A001566.P3482853432764773085

`a(n-1)*a(n-1)-2` with `a(0)=3`
-/

namespace A001566.P3482853432764773085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) * a (n - 1) - 2

end

end A001566.P3482853432764773085

namespace A001566

/-- `a(n-1)*a(n-1)-2` -/
def P3482853432764773085.Spec : Prop :=
  ∀ n, P3482853432764773085.a n = A001566 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3482853432764773085.correct : P3482853432764773085.Spec := by
  intro n
  simp only [A001566, Nat.add_sub_cancel, A001566.P3482853432764773085.a, A001566.P13627623403973856705.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001566

/-!
# A001567: Fermat pseudoprimes to base 2, also called Sarrus numbers or Poulet numbers.

The programs for A001567, there is no canonical definition to state claims against.
-/

/-! ## A001567.P5143609461663719484

`∪[A050217(n+1), A080747(n+1)]`
-/

namespace A001567.P5143609461663719484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050217 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080747 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P5143609461663719484

/-! ## A001567.P17877249840748195851

`∪[A066488(n+1), A080747(n+1)]`
-/

namespace A001567.P17877249840748195851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066488 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080747 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P17877249840748195851

/-! ## A001567.P10252966687280373872

`∪[A002997(n+1), A153508(n+1)]`
-/

namespace A001567.P10252966687280373872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002997 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153508 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P10252966687280373872

/-! ## A001567.P8276804546004679413

`∪[A020230(n+1), A178723(n+1)]`
-/

namespace A001567.P8276804546004679413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P8276804546004679413

/-! ## A001567.P12231907370299177346

`∪[A006970(n+1), A227136(n+1)]`
-/

namespace A001567.P12231907370299177346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006970 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227136 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P12231907370299177346

/-! ## A001567.P13520880528131719332

`∪[A080747(n+1), A153508(n+1)]`
-/

namespace A001567.P13520880528131719332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153508 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P13520880528131719332

/-! ## A001567.P7935734211046915622

`∪[A080747(n+1), A214305(n+1)]`
-/

namespace A001567.P7935734211046915622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214305 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P7935734211046915622

/-! ## A001567.P7672032799417187929

`∪[A177884(n+1), A178723(n+1)]`
-/

namespace A001567.P7672032799417187929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177884 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P7672032799417187929

/-! ## A001567.P17997814382017225639

`∪[A066488(n+1), A306487(n+1)]`
-/

namespace A001567.P17997814382017225639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066488 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306487 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P17997814382017225639

/-! ## A001567.P17661454471575075150

`A300101(n+1)*A306413(n+1)+1`
-/

namespace A001567.P17661454471575075150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300101 (n + 1) * A306413 (n + 1) + 1

end

end A001567.P17661454471575075150

/-! ## A001567.P84472050089171431

`∩[A020136(n+1), A020137(n+1)]`
-/

namespace A001567.P84472050089171431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020137 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P84472050089171431

/-! ## A001567.P9430773780663724115

`∩[A020137(1+n), A020144(n+1)]`
-/

namespace A001567.P9430773780663724115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020137 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020144 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P9430773780663724115

/-! ## A001567.P11946455565659205006

`∩[A020136(n+1), A020160(n+1)]`
-/

namespace A001567.P11946455565659205006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020160 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P11946455565659205006

/-! ## A001567.P7434024228621745208

`∩[A020137(n+1), A020160(n+1)]`
-/

namespace A001567.P7434024228621745208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020137 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020160 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P7434024228621745208

/-! ## A001567.P398181165303557337

`∩[A020144(n+1), A020160(n+1)]`
-/

namespace A001567.P398181165303557337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020160 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P398181165303557337

/-! ## A001567.P4253069448934540372

`∩[A020160(n+1), A020192(n+1)]`
-/

namespace A001567.P4253069448934540372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020160 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020192 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P4253069448934540372

/-! ## A001567.P15763289915242876059

`∩[A020136(n+1), A122785(n+1)]`
-/

namespace A001567.P15763289915242876059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P15763289915242876059

/-! ## A001567.P6465176791553926291

`∩[A020144(n+1), A122785(n+1)]`
-/

namespace A001567.P6465176791553926291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P6465176791553926291

/-! ## A001567.P17866994995447849995

`∩[A020160(n+1), A122785(n+1)]`
-/

namespace A001567.P17866994995447849995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020160 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P17866994995447849995

/-! ## A001567.P7374788483280385297

`∩[A020137(n+1), A122781(n+1)]`
-/

namespace A001567.P7374788483280385297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020137 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122781 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A001567.P7374788483280385297

/-!
# A001569: Sum_{n>=0} a(n)*x^n/n!^2 = BesselI(0,2*(1-exp(x))^(1/2)).

The programs for A001569, there is no canonical definition to state claims against.
-/

/-! ## A001569.P6456702296064439804

`A008617(A015574(n))-n`
-/

namespace A001569.P6456702296064439804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008617 (A015574 n).toNat - (n : ℤ)

end

end A001569.P6456702296064439804

/-! ## A001569.P7204284762152558910

`A168377(∑[A090882(∏{p}[n+1, #])])`
-/

namespace A001569.P7204284762152558910
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090882 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168377 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A001569.P7204284762152558910

/-!
# A001570: Numbers k such that k^2 is centered hexagonal.

The programs for A001570, the canonical program `A001570.P2871570791347874611` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001570 has offset 1).

The definition of A001570 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001570.P6249211789445138839

`ogf((1-x)/(1-14x+x^2))`
-/

namespace A001570.P6249211789445138839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -14, 1] n

end

end A001570.P6249211789445138839

namespace A001570

/-- `ogf((1-x)/(1-14x+x^2))` -/
def P6249211789445138839.Spec : Prop :=
  ∀ n, P6249211789445138839.a n = A001570 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6249211789445138839.correct : P6249211789445138839.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001570, Nat.add_sub_cancel, A001570.P6249211789445138839.a, A001570.P2871570791347874611.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001570

/-! ## A001570.P2871570791347874611

`14*a(n-1)-a(n-2)` with `a(0)=1, a(1)=13`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001570

/-- `14*a(n-1)-a(n-2)` -/
def P2871570791347874611.Spec : Prop :=
  ∀ n, P2871570791347874611.a n = A001570 (n + 1)

theorem P2871570791347874611.correct : P2871570791347874611.Spec := by
  intro n
  simp only [A001570, Nat.add_sub_cancel]

end A001570

/-! ## A001570.P1663118764799422530

`4*A076140(n)+1`
-/

namespace A001570.P1663118764799422530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A076140 n + 1

end

end A001570.P1663118764799422530

namespace A001570

/-- `4*A076140(n)+1` -/
def P1663118764799422530.Spec : Prop :=
  ∀ n, P1663118764799422530.a n = A001570 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1663118764799422530.correct : P1663118764799422530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001570] [A001570.P1663118764799422530.a, A001570.P2871570791347874611.a] [A076140, A076140.P8136378482754092475.a]

end A001570

/-! ## A001570.P17252846525359864397

`12*A076139(n)+1`
-/

namespace A001570.P17252846525359864397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A076139 n + 1

end

end A001570.P17252846525359864397

namespace A001570

/-- `12*A076139(n)+1` -/
def P17252846525359864397.Spec : Prop :=
  ∀ n, P17252846525359864397.a n = A001570 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17252846525359864397.correct : P17252846525359864397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001570] [A001570.P17252846525359864397.a, A001570.P2871570791347874611.a] [A076139, A076139.P7878364489363524839.a]

end A001570

/-! ## A001570.P12688280991085523310

`A001075(n)*A001075(n+1)-1`
-/

namespace A001570.P12688280991085523310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 n * A001075 (n + 1) - 1

end

end A001570.P12688280991085523310

namespace A001570

/-- `A001075(n)*A001075(n+1)-1` -/
def P12688280991085523310.Spec : Prop :=
  ∀ n, P12688280991085523310.a n = A001570 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12688280991085523310.correct : P12688280991085523310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001570] [A001570.P12688280991085523310.a, A001570.P2871570791347874611.a] [A001075, A001075.P11337327749206570882.a]

end A001570

/-! ## A001570.P1130301912001302404

`A102871(n)²+(A102871(n)-1)²`
-/

namespace A001570.P1130301912001302404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102871 n ^ 2 + (A102871 n - 1) ^ 2

end

end A001570.P1130301912001302404

namespace A001570

/-- `A102871(n)²+(A102871(n)-1)²` -/
def P1130301912001302404.Spec : Prop :=
  ∀ n, P1130301912001302404.a n = A001570 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1130301912001302404.correct : P1130301912001302404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001570] [A001570.P1130301912001302404.a, A001570.P2871570791347874611.a] [A102871, A102871.P8703874535526848163.a]

end A001570

/-! ## A001570.P4108496414588783208

`A098301(n+1)-A001353(n)*A001835(n+1)`
-/

namespace A001570.P4108496414588783208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098301 (n + 1) - A001353 n * A001835 (n + 1)

end

end A001570.P4108496414588783208

namespace A001570

/-- `A098301(n+1)-A001353(n)*A001835(n+1)` -/
def P4108496414588783208.Spec : Prop :=
  ∀ n, P4108496414588783208.a n = A001570 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4108496414588783208.correct : P4108496414588783208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001570] [A001570.P4108496414588783208.a, A001570.P2871570791347874611.a] [A001353, A001353.P13512861713370832559.a, A001835, A001835.P17952656133348368422.a, A098301, A098301.P15457888098146001279.a]

end A001570

/-! ## A001570.P9513176734114018351

`((2+sqrt(3))^(2*(n+1)-1)+(2-sqrt(3))^(2*(n+1)-1))/4`
-/

namespace A001570.P9513176734114018351
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 + Real.sqrt (3 : ℝ)) ^ ((2 * (n + 1) : ℤ) - 1 : ℤ) + (2 - Real.sqrt (3 : ℝ)) ^ ((2 * (n + 1) : ℤ) - 1 : ℤ)) / 4

end

end A001570.P9513176734114018351

namespace A001570

/-- `((2+sqrt(3))^(2*(n+1)-1)+(2-sqrt(3))^(2*(n+1)-1))/4` -/
def P9513176734114018351.Spec : Prop :=
  ∀ n, P9513176734114018351.a n = (A001570 (n + 1) : ℝ)

end A001570

/-! ## A001570.P4006866987508349586

`floor((7+4*sqrt(3))*a(n-1))` with `a(0)=1`
-/

namespace A001570.P4006866987508349586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(7 + 4 * Real.sqrt (3 : ℝ)) * (a (n - 1) : ℝ)⌋

end

end A001570.P4006866987508349586

namespace A001570

/-- `floor((7+4*sqrt(3))*a(n-1))` -/
def P4006866987508349586.Spec : Prop :=
  ∀ n, P4006866987508349586.a n = A001570 (n + 1)

end A001570

/-! ## A001570.P16344360206636252631

`record[A108946(n)]`
-/

namespace A001570.P16344360206636252631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108946 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001570.P16344360206636252631

namespace A001570

/-- `record[A108946(n)]` -/
def P16344360206636252631.Spec : Prop :=
  ∀ n, P16344360206636252631.a n = A001570 (n + 1)

end A001570

/-!
# A001571: a(n) = 4*a(n-1) - a(n-2) + 1, with a(0) = 0, a(1) = 2.

The programs for A001571, the canonical program `A001571.P17712931005654912009` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001571 has offset 0).

The definition of A001571 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)-a(n-2)+1` (program `A001571.P17712931005654912009`, by `A001571.P17712931005654912009.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001571.P10191539485660560882

`ogf((2x-x^2)/(1-5x+5x^2-x^3))`
-/

namespace A001571.P10191539485660560882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -1] [1, -5, 5, -1] n

end

end A001571.P10191539485660560882

namespace A001571

/-- `ogf((2x-x^2)/(1-5x+5x^2-x^3))` -/
def P10191539485660560882.Spec : Prop :=
  ∀ n, P10191539485660560882.a n = A001571 n

/-- Found by the tactic `generating_function`. -/
theorem P10191539485660560882.correct : P10191539485660560882.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001571, Nat.add_sub_cancel, A001571.P10191539485660560882.a, A001571.P17712931005654912009.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001571

/-! ## A001571.P17712931005654912009

`4*a(n-1)-a(n-2)+1` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001571

/-- `4*a(n-1)-a(n-2)+1` -/
def P17712931005654912009.Spec : Prop :=
  ∀ n, P17712931005654912009.a n = A001571 n

theorem P17712931005654912009.correct : P17712931005654912009.Spec := by
  intro n
  simp only [A001571]

end A001571

/-! ## A001571.P6976514800818074140

`(A001834(n)-1)/2`
-/

namespace A001571.P6976514800818074140
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001834 n - 1 : ℚ) / 2

end

end A001571.P6976514800818074140

namespace A001571

/-- `(A001834(n)-1)/2` -/
def P6976514800818074140.Spec : Prop :=
  ∀ n, P6976514800818074140.a n = (A001571 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6976514800818074140.correct : P6976514800818074140.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001571] [A001571.P6976514800818074140.a, A001571.P17712931005654912009.a] [A001834, A001834.P9583742377851660408.a]

end A001571

/-! ## A001571.P17945792255133523461

`∑[ogf((2x-x^2)/(1-4x+x^2))]`
-/

namespace A001571.P17945792255133523461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -1] [1, -4, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001571.P17945792255133523461

namespace A001571

/-- `∑[ogf((2x-x^2)/(1-4x+x^2))]` -/
def P17945792255133523461.Spec : Prop :=
  ∀ n, P17945792255133523461.a n = A001571 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17945792255133523461.correct : P17945792255133523461.Spec := by
  sequence_tactic Tactics.keepers_merged [A001571] [A001571.P17945792255133523461.f1, A001571.P17945792255133523461.a, A001571.P17712931005654912009.a] []

end A001571

/-! ## A001571.P12808338811860825795

`floor((sqrt(3)+2)*a(n-1))+2` with `a(0)=0`
-/

namespace A001571.P12808338811860825795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ)⌋ + 2

end

end A001571.P12808338811860825795

namespace A001571

/-- `floor((sqrt(3)+2)*a(n-1))+2` -/
def P12808338811860825795.Spec : Prop :=
  ∀ n, P12808338811860825795.a n = A001571 n

end A001571

/-! ## A001571.P13429253246768443060

`ceil((sqrt(3)+2)*a(n-1))+1` with `a(0)=0, a(1)=2`
-/

namespace A001571.P13429253246768443060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  ⌈(Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ)⌉ + 1

end

end A001571.P13429253246768443060

namespace A001571

/-- `ceil((sqrt(3)+2)*a(n-1))+1` -/
def P13429253246768443060.Spec : Prop :=
  ∀ n, P13429253246768443060.a n = A001571 n

end A001571

/-! ## A001571.P16400818313083719452

`∑[-round(a(n-1)/(sqrt(3)-2))]` with `a(0)=0, a(1)=2`
-/

namespace A001571.P16400818313083719452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  -SequenceMachineLib.roundAway ((f1 (n - 1) : ℝ) / (Real.sqrt (3 : ℝ) - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001571.P16400818313083719452

namespace A001571

/-- `∑[-round(a(n-1)/(sqrt(3)-2))]` -/
def P16400818313083719452.Spec : Prop :=
  ∀ n, P16400818313083719452.a n = A001571 n

end A001571

/-! ## A001571.P8917917100677098574

`4*a(n-1)+1-a(n-2)` with `a(0)=0, a(1)=2`
-/

namespace A001571.P8917917100677098574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  4 * a (n - 1) + 1 - a (n - 2)

end

end A001571.P8917917100677098574

namespace A001571

/-- `4*a(n-1)+1-a(n-2)` -/
def P8917917100677098574.Spec : Prop :=
  ∀ n, P8917917100677098574.a n = A001571 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8917917100677098574.correct : P8917917100677098574.Spec := by
  intro n
  simp only [A001571, Nat.add_sub_cancel, A001571.P8917917100677098574.a, A001571.P17712931005654912009.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001571

/-! ## A001571.P17089855127152878927

`1-(a(n-2)-4*a(n-1))` with `a(0)=0, a(1)=2`
-/

namespace A001571.P17089855127152878927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  1 - (a (n - 2) - 4 * a (n - 1))

end

end A001571.P17089855127152878927

namespace A001571

/-- `1-(a(n-2)-4*a(n-1))` -/
def P17089855127152878927.Spec : Prop :=
  ∀ n, P17089855127152878927.a n = A001571 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17089855127152878927.correct : P17089855127152878927.Spec := by
  sequence_tactic Tactics.keepers_merged [A001571] [A001571.P17089855127152878927.a, A001571.P17712931005654912009.a] []

end A001571

/-! ## A001571.P1064419571638587906

`A082840(n)+1`
-/

namespace A001571.P1064419571638587906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082840 n + 1

end

end A001571.P1064419571638587906

namespace A001571

/-- `A082840(n)+1` -/
def P1064419571638587906.Spec : Prop :=
  ∀ n, P1064419571638587906.a n = A001571 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1064419571638587906.correct : P1064419571638587906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001571] [A001571.P1064419571638587906.a, A001571.P17712931005654912009.a] [A082840, A082840.P18327822922524373484.a]

end A001571

/-! ## A001571.P1951984036456746237

`A102871(n)-1`
-/

namespace A001571.P1951984036456746237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102871 n - 1

end

end A001571.P1951984036456746237

namespace A001571

/-- `A102871(n)-1` -/
def P1951984036456746237.Spec : Prop :=
  ∀ n, P1951984036456746237.a n = A001571 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1951984036456746237.correct : P1951984036456746237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001571] [A001571.P1951984036456746237.a, A001571.P17712931005654912009.a] [A102871, A102871.P8703874535526848163.a]

end A001571

/-! ## A001571.P5323271828244788471

`∑[A001075(n)]-1`
-/

namespace A001571.P5323271828244788471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A001571.P5323271828244788471

namespace A001571

/-- `∑[A001075(n)]-1` -/
def P5323271828244788471.Spec : Prop :=
  ∀ n, P5323271828244788471.a n = A001571 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5323271828244788471.correct : P5323271828244788471.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001571] [A001571.P5323271828244788471.f1, A001571.P5323271828244788471.a, A001571.P17712931005654912009.a] [A001075, A001075.P11337327749206570882.a]

end A001571

/-! ## A001571.P4349232251930685308

`∑[A092184(n)]+n`
-/

namespace A001571.P4349232251930685308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092184 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A001571.P4349232251930685308

namespace A001571

/-- `∑[A092184(n)]+n` -/
def P4349232251930685308.Spec : Prop :=
  ∀ n, P4349232251930685308.a n = A001571 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4349232251930685308.correct : P4349232251930685308.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001571] [A001571.P4349232251930685308.f1, A001571.P4349232251930685308.a, A001571.P17712931005654912009.a] [A092184, A092184.P3874901060963972069.a]

end A001571

/-! ## A001571.P13268457030138292787

`∑[A121401(n)-1]-1`
-/

namespace A001571.P13268457030138292787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121401 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A001571.P13268457030138292787

namespace A001571

/-- `∑[A121401(n)-1]-1` -/
def P13268457030138292787.Spec : Prop :=
  ∀ n, P13268457030138292787.a n = A001571 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13268457030138292787.correct : P13268457030138292787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001571] [A001571.P13268457030138292787.f1, A001571.P13268457030138292787.a, A001571.P17712931005654912009.a] [A121401, A121401.P16705120384378547019.a]

end A001571

/-! ## A001571.P1859320049100078177

`∑[A002531(2*n)]-1`
-/

namespace A001571.P1859320049100078177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A001571.P1859320049100078177

namespace A001571

/-- `∑[A002531(2*n)]-1` -/
def P1859320049100078177.Spec : Prop :=
  ∀ n, P1859320049100078177.a n = A001571 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1859320049100078177.correct : P1859320049100078177.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001571] [A001571.P1859320049100078177.f1, A001571.P1859320049100078177.a, A001571.P17712931005654912009.a] [A002531, A002531.P4762918667796212619.a]

end A001571

/-! ## A001571.P13164856998847398803

`A107401(2*(n+1))-1`
-/

namespace A001571.P13164856998847398803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107401 (2 * (n + 1)) - 1

end

end A001571.P13164856998847398803

namespace A001571

/-- `A107401(2*(n+1))-1` -/
def P13164856998847398803.Spec : Prop :=
  ∀ n, P13164856998847398803.a n = A001571 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13164856998847398803.correct : P13164856998847398803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001571] [A001571.P13164856998847398803.a, A001571.P17712931005654912009.a] [A107401, A107401.P10430758316577948167.a]

end A001571

/-! ## A001571.P14212528602858017098

`∑[A005246(2*n+1)]-1`
-/

namespace A001571.P14212528602858017098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005246 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A001571.P14212528602858017098

namespace A001571

/-- `∑[A005246(2*n+1)]-1` -/
def P14212528602858017098.Spec : Prop :=
  ∀ n, P14212528602858017098.a n = A001571 n

end A001571

/-! ## A001571.P12911718830207028667

`∑[abs(A108413(2*n+1))]-1`
-/

namespace A001571.P12911718830207028667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108413 (2 * n + 1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A001571.P12911718830207028667

namespace A001571

/-- `∑[abs(A108413(2*n+1))]-1` -/
def P12911718830207028667.Spec : Prop :=
  ∀ n, P12911718830207028667.a n = A001571 n

end A001571

/-! ## A001571.P5204118327192727564

`A061278(n)+A001353(n)`
-/

namespace A001571.P5204118327192727564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061278 n + A001353 n

end

end A001571.P5204118327192727564

namespace A001571

/-- `A061278(n)+A001353(n)` -/
def P5204118327192727564.Spec : Prop :=
  ∀ n, P5204118327192727564.a n = A001571 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5204118327192727564.correct : P5204118327192727564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001571] [A001571.P5204118327192727564.a, A001571.P17712931005654912009.a] [A001353, A001353.P13512861713370832559.a, A061278, A061278.P11758963265108169364.a]

end A001571

/-! ## A001571.P1417042882433950203

`A061278(n)-A106707(n)`
-/

namespace A001571.P1417042882433950203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061278 n - A106707 n

end

end A001571.P1417042882433950203

namespace A001571

/-- `A061278(n)-A106707(n)` -/
def P1417042882433950203.Spec : Prop :=
  ∀ n, P1417042882433950203.a n = A001571 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1417042882433950203.correct : P1417042882433950203.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001571] [A001571.P1417042882433950203.a, A001571.P17712931005654912009.a] [A061278, A061278.P11758963265108169364.a, A106707, A106707.P467990136795639028.a, A001353, A001353.P13512861713370832559.a]

end A001571

/-!
# A001572: Related to series-parallel networks.

The programs for A001572, there is no canonical definition to state claims against.
-/

/-! ## A001572.P17302230100159613069

`lcm(2, A058756(n))/2`
-/

namespace A001572.P17302230100159613069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A058756 n) : ℚ) / 2

end

end A001572.P17302230100159613069

/-! ## A001572.P8202568736789399909

`abs(A058756(A028310(n))/2)`
-/

namespace A001572.P8202568736789399909
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A058756 (A028310 n).toNat : ℚ) / 2|

end

end A001572.P8202568736789399909

/-! ## A001572.P5908491310419058619

`abs(A058756(n)/A040000(n))`
-/

namespace A001572.P5908491310419058619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A058756 n : ℚ) / (A040000 n : ℚ)|

end

end A001572.P5908491310419058619

/-! ## A001572.P1476263073375001010

`abs(A058756(n)/A280560(n))`
-/

namespace A001572.P1476263073375001010
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A058756 n : ℚ) / (A280560 n : ℚ)|

end

end A001572.P1476263073375001010

/-! ## A001572.P1743204212466905533

`A058756(n)/A280560(A004273(n))`
-/

namespace A001572.P1743204212466905533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A058756 n : ℚ) / (A280560 (A004273 n).toNat : ℚ)

end

end A001572.P1743204212466905533

/-! ## A001572.P473152884823763386

`abs(A058756(n)/A020639(A008458(n)))`
-/

namespace A001572.P473152884823763386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A058756 n : ℚ) / (A020639 (A008458 n).toNat : ℚ)|

end

end A001572.P473152884823763386

/-! ## A001572.P15311321597702338256

`A058756(n)/A058756(n/A028310(n))`
-/

namespace A001572.P15311321597702338256
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A058756 n : ℚ) / (A058756 (SequenceMachineLib.roundAway ((n : ℚ) / (A028310 n : ℚ))).toNat : ℚ)

end

end A001572.P15311321597702338256

/-!
# A001573: Another approximation to A000084(n).

The programs for A001573, there is no canonical definition to state claims against.
-/

/-! ## A001573.P4898664630176659653

`A093156(n+1)-char[A014012(n+1)]`
-/

namespace A001573.P4898664630176659653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014012 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093156 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A001573.P4898664630176659653

/-! ## A001573.P13679950430703969848

`A093156(n+1)-char[A282856(n+1)]`
-/

namespace A001573.P13679950430703969848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282856 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093156 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A001573.P13679950430703969848

/-! ## A001573.P13356241220551977447

`A093156(n+1)-char[A212910(n+5)]`
-/

namespace A001573.P13356241220551977447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212910 (n + 5)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093156 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A001573.P13356241220551977447

/-! ## A001573.P529854320812166909

`A093156(n+1)-A089806(A144303(n))`
-/

namespace A001573.P529854320812166909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093156 (n + 1) - A089806 (A144303 n).toNat

end

end A001573.P529854320812166909

/-! ## A001573.P15251150799164196892

`A093156(n+1)-A279760(A166517(n))`
-/

namespace A001573.P15251150799164196892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093156 (n + 1) - A279760 (A166517 n).toNat

end

end A001573.P15251150799164196892

/-!
# A001574: Colored series-parallel networks.

The programs for A001574, there is no canonical definition to state claims against.
-/

/-! ## A001574.P7056307607059495246

`A346516(n)+A047363(A121949(n+1))`
-/

namespace A001574.P7056307607059495246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346516 n + A047363 (A121949 (n + 1)).toNat

end

end A001574.P7056307607059495246

/-! ## A001574.P1300839256943334852

`∑[∑[A168223(5^n)+n]]/2`
-/

namespace A001574.P1300839256943334852
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168223 (5 ^ n) + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A001574.P1300839256943334852

/-!
# A001575: Colored series-parallel networks.

The programs for A001575, there is no canonical definition to state claims against.
-/

/-! ## A001575.P18167456790806546256

`n*A105516(A056914(n))`
-/

namespace A001575.P18167456790806546256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A105516 (A056914 n).toNat

end

end A001575.P18167456790806546256

/-!
# A001576: a(n) = 1^n + 2^n + 4^n.

The programs for A001576, the canonical program `A001576.P9239399266946801083` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001576 has offset 0).

The definition of A001576 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1^n+2^n+4^n` (program `A001576.P9239399266946801083`, by `A001576.P9239399266946801083.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001576.P13109363809763515467

`1+2^n+4^n`
-/

namespace A001576.P13109363809763515467
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 ^ n + 4 ^ n

end

end A001576.P13109363809763515467

namespace A001576

/-- `1+2^n+4^n` -/
def P13109363809763515467.Spec : Prop :=
  ∀ n, (P13109363809763515467.a n : ℤ) = A001576 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13109363809763515467.correct : P13109363809763515467.Spec := by
  intro n
  simp only [A001576, Nat.add_sub_cancel, A001576.P13109363809763515467.a, A001576.P9239399266946801083.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001576

/-! ## A001576.P1975175405732846274

`ogf((3-14x+14x^2)/(1-7x+14x^2-8x^3))`
-/

namespace A001576.P1975175405732846274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -14, 14] [1, -7, 14, -8] n

end

end A001576.P1975175405732846274

namespace A001576

/-- `ogf((3-14x+14x^2)/(1-7x+14x^2-8x^3))` -/
def P1975175405732846274.Spec : Prop :=
  ∀ n, P1975175405732846274.a n = A001576 n

/-- Found by the tactic `generating_function`. -/
theorem P1975175405732846274.correct : P1975175405732846274.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001576, Nat.add_sub_cancel, A001576.P1975175405732846274.a, A001576.P9239399266946801083.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001576

/-! ## A001576.P9239399266946801083

`1^n+2^n+4^n`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001576

/-- `1^n+2^n+4^n` -/
def P9239399266946801083.Spec : Prop :=
  ∀ n, (P9239399266946801083.a n : ℤ) = A001576 n

theorem P9239399266946801083.correct : P9239399266946801083.Spec := by
  intro n
  simp only [A001576]

end A001576

/-! ## A001576.P2882454455063770370

`6*a(n-1)-8*a(n-2)+3` with `a(0)=3, a(1)=7`
-/

namespace A001576.P2882454455063770370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 7] fun n a =>
  6 * a (n - 1) - 8 * a (n - 2) + 3

end

end A001576.P2882454455063770370

namespace A001576

/-- `6*a(n-1)-8*a(n-2)+3` -/
def P2882454455063770370.Spec : Prop :=
  ∀ n, P2882454455063770370.a n = A001576 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2882454455063770370.correct : P2882454455063770370.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A001576, Nat.add_sub_cancel, A001576.P2882454455063770370.a, A001576.P9239399266946801083.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A001576, Nat.add_sub_cancel, A001576.P2882454455063770370.a, A001576.P9239399266946801083.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A001576

/-! ## A001576.P4294957667368747686

`∑{#}[2, 2^(n*#)]`
-/

namespace A001576.P4294957667368747686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ (n * k)

end

end A001576.P4294957667368747686

namespace A001576

/-- `∑{#}[2, 2^(n*#)]` -/
def P4294957667368747686.Spec : Prop :=
  ∀ n, (P4294957667368747686.a n : ℤ) = A001576 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P4294957667368747686.correct : P4294957667368747686.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001576] [A001576.P4294957667368747686.f1, A001576.P4294957667368747686.a, A001576.P9239399266946801083.a] []

end A001576

/-! ## A001576.P10750266674711564178

`∑{d}[4/(-1)^n, #^n]`
-/

namespace A001576.P10750266674711564178
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 / ((-1) ^ n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d ^ n

end

end A001576.P10750266674711564178

namespace A001576

/-- `∑{d}[4/(-1)^n, #^n]` -/
def P10750266674711564178.Spec : Prop :=
  ∀ n, (P10750266674711564178.a n : ℤ) = A001576 n

end A001576

/-! ## A001576.P18328121754328082888

`or(lcm(2, 4^n), or(1, 2^n))`
-/

namespace A001576.P18328121754328082888
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (Nat.lcm 2 (4 ^ n)) (Nat.lor 1 (2 ^ n))

end

end A001576.P18328121754328082888

namespace A001576

/-- `or(lcm(2, 4^n), or(1, 2^n))` -/
def P18328121754328082888.Spec : Prop :=
  ∀ n, (P18328121754328082888.a n : ℤ) = A001576 n

end A001576

/-! ## A001576.P17518872535517884954

`∑[4*a(n-1)-2^(n-1)]` with `a(0)=3, a(1)=4`
-/

namespace A001576.P17518872535517884954
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [3, 4] fun n f1 =>
  4 * f1 (n - 1) - (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001576.P17518872535517884954

namespace A001576

/-- `∑[4*a(n-1)-2^(n-1)]` -/
def P17518872535517884954.Spec : Prop :=
  ∀ n, P17518872535517884954.a n = (A001576 n : ℚ)

end A001576

/-! ## A001576.P2332967100044564183

`or(1, A161168(n))`
-/

namespace A001576.P2332967100044564183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A161168 n)

end

end A001576.P2332967100044564183

namespace A001576

/-- `or(1, A161168(n))` -/
def P2332967100044564183.Spec : Prop :=
  ∀ n, P2332967100044564183.a n = A001576 n

end A001576

/-! ## A001576.P13299180020736751931

`xor(1, A099393(n)+1)`
-/

namespace A001576.P13299180020736751931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A099393 n + 1)

end

end A001576.P13299180020736751931

namespace A001576

/-- `xor(1, A099393(n)+1)` -/
def P13299180020736751931.Spec : Prop :=
  ∀ n, P13299180020736751931.a n = A001576 n

end A001576

/-! ## A001576.P1597117648521765164

`or(2^n, A052539(n))`
-/

namespace A001576.P1597117648521765164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 ^ n : ℤ) (A052539 n)

end

end A001576.P1597117648521765164

namespace A001576

/-- `or(2^n, A052539(n))` -/
def P1597117648521765164.Spec : Prop :=
  ∀ n, P1597117648521765164.a n = A001576 n

end A001576

/-! ## A001576.P8563567399799772942

`or(4^n, A000051(n))`
-/

namespace A001576.P8563567399799772942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (4 ^ n : ℤ) (A000051 n)

end

end A001576.P8563567399799772942

namespace A001576

/-- `or(4^n, A000051(n))` -/
def P8563567399799772942.Spec : Prop :=
  ∀ n, P8563567399799772942.a n = A001576 n

end A001576

/-! ## A001576.P6291943835029867718

`xor(2^n, A000051(2*n))`
-/

namespace A001576.P6291943835029867718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 ^ n : ℤ) (A000051 (2 * n))

end

end A001576.P6291943835029867718

namespace A001576

/-- `xor(2^n, A000051(2*n))` -/
def P6291943835029867718.Spec : Prop :=
  ∀ n, P6291943835029867718.a n = A001576 n

end A001576

/-! ## A001576.P6854574200704485920

`or(A000051(n), A000302(n))`
-/

namespace A001576.P6854574200704485920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000051 n) (A000302 n)

end

end A001576.P6854574200704485920

namespace A001576

/-- `or(A000051(n), A000302(n))` -/
def P6854574200704485920.Spec : Prop :=
  ∀ n, P6854574200704485920.a n = A001576 n

end A001576

/-! ## A001576.P18317306270324587453

`xor(A000079(n), A052539(n))`
-/

namespace A001576.P18317306270324587453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000079 n) (A052539 n)

end

end A001576.P18317306270324587453

namespace A001576

/-- `xor(A000079(n), A052539(n))` -/
def P18317306270324587453.Spec : Prop :=
  ∀ n, P18317306270324587453.a n = A001576 n

end A001576

/-! ## A001576.P2249810676475007103

`record[A122803(n)+A052552(n)]`
-/

namespace A001576.P2249810676475007103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 n + A052552 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001576.P2249810676475007103

namespace A001576

/-- `record[A122803(n)+A052552(n)]` -/
def P2249810676475007103.Spec : Prop :=
  ∀ n, P2249810676475007103.a n = A001576 n

end A001576

/-! ## A001576.P4123340645597293849

`lcm(A112030(n), A135576(n+1))`
-/

namespace A001576.P4123340645597293849
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A112030 n) (A135576 (n + 1))

end

end A001576.P4123340645597293849

namespace A001576

/-- `lcm(A112030(n), A135576(n+1))` -/
def P4123340645597293849.Spec : Prop :=
  ∀ n, (P4123340645597293849.a n : ℤ) = A001576 n

end A001576

/-! ## A001576.P9106661942002103536

`xor(A000038(n), A135576(n+1))`
-/

namespace A001576.P9106661942002103536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000038 n) (A135576 (n + 1))

end

end A001576.P9106661942002103536

namespace A001576

/-- `xor(A000038(n), A135576(n+1))` -/
def P9106661942002103536.Spec : Prop :=
  ∀ n, P9106661942002103536.a n = A001576 n

end A001576

/-! ## A001576.P14820784157160024218

`(A085601(n)+1)/2`
-/

namespace A001576.P14820784157160024218
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085601 n + 1 : ℚ) / 2

end

end A001576.P14820784157160024218

namespace A001576

/-- `(A085601(n)+1)/2` -/
def P14820784157160024218.Spec : Prop :=
  ∀ n, P14820784157160024218.a n = (A001576 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14820784157160024218.correct : P14820784157160024218.Spec := by
  intro n
  simp only [A001576, Nat.add_sub_cancel, A001576.P14820784157160024218.a, A001576.P9239399266946801083.a, A085601, A085601.P6300401134310498953.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001576

/-!
# A001577: An operational recurrence.

The programs for A001577, there is no canonical definition to state claims against.
-/

/-! ## A001577.P2913389323176363146

`a(n-1)*a(n-2)*A185357(n)` with `a(0)=1, a(1)=1`
-/

namespace A001577.P2913389323176363146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) * a (n - 2) * A185357 n

end

end A001577.P2913389323176363146

/-! ## A001577.P13382178656664963601

`a(n-1)*a(n-2)*A037027(∑[n])` with `a(0)=1, a(1)=1`
-/

namespace A001577.P13382178656664963601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) * a (n - 2) * A037027 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001577.P13382178656664963601

/-! ## A001577.P17829800540393708323

`a(n-2)*a(n-1)*∑[A212804(n)]` with `a(0)=1, a(1)=1`
-/

namespace A001577.P17829800540393708323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) * a (n - 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001577.P17829800540393708323

/-! ## A001577.P5141410702597343664

`A000045(n+1)*a(n-1)*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A001577.P5141410702597343664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A000045 (n + 1) * a (n - 1) * a (n - 2)

end

end A001577.P5141410702597343664

/-! ## A001577.P8574306283316199531

`a(n-2)/(2/a(n-1)-1/a(n-1))*A103609(2*(n+1))` with `a(0)=1, a(1)=1`
-/

namespace A001577.P8574306283316199531
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) / (2 / a (n - 1) - 1 / a (n - 1)) * (A103609 (2 * (n + 1)) : ℚ)

end

end A001577.P8574306283316199531

/-!
# A001578: Smallest primitive prime factor of Fibonacci number F(n), or 1 if F(n) has no primitive prime factor.

The programs for A001578, there is no canonical definition to state claims against.
-/

/-! ## A001578.P8585008086412405790

`A020639(A178763(n+1))`
-/

namespace A001578.P8585008086412405790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A178763 (n + 1)).toNat

end

end A001578.P8585008086412405790

/-! ## A001578.P15766668450121821389

`A124332(2*A061446(n+1))`
-/

namespace A001578.P15766668450121821389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124332 (2 * A061446 (n + 1)).toNat

end

end A001578.P15766668450121821389

/-! ## A001578.P17292472176362209212

`A262341(A055645(n+1))`
-/

namespace A001578.P17292472176362209212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262341 (A055645 (n + 1)).toNat

end

end A001578.P17292472176362209212

/-!
# A001579: a(n) = 3^n + 5^n + 6^n.

The programs for A001579, the canonical program `A001579.P3415454411227846950` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001579 has offset 0).

The definition of A001579 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n+5^n+6^n` (program `A001579.P3415454411227846950`, by `A001579.P3415454411227846950.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001579.P3415454411227846950

`3^n+5^n+6^n`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001579

/-- `3^n+5^n+6^n` -/
def P3415454411227846950.Spec : Prop :=
  ∀ n, (P3415454411227846950.a n : ℤ) = A001579 n

theorem P3415454411227846950.correct : P3415454411227846950.Spec := by
  intro n
  simp only [A001579]

end A001579

/-! ## A001579.P8461287932344507762

`ogf((3-28x+63x^2)/(1-14x+63x^2-90x^3))`
-/

namespace A001579.P8461287932344507762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -28, 63] [1, -14, 63, -90] n

end

end A001579.P8461287932344507762

namespace A001579

/-- `ogf((3-28x+63x^2)/(1-14x+63x^2-90x^3))` -/
def P8461287932344507762.Spec : Prop :=
  ∀ n, P8461287932344507762.a n = A001579 n

/-- Found by the tactic `generating_function`. -/
theorem P8461287932344507762.correct : P8461287932344507762.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001579, Nat.add_sub_cancel, A001579.P8461287932344507762.a, A001579.P3415454411227846950.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001579

/-! ## A001579.P10333225785212020226

`∑{#}[n, C(n, #)*A074532(#)]`
-/

namespace A001579.P10333225785212020226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A074532 k

end

end A001579.P10333225785212020226

namespace A001579

/-- `∑{#}[n, C(n, #)*A074532(#)]` -/
def P10333225785212020226.Spec : Prop :=
  ∀ n, P10333225785212020226.a n = A001579 n

end A001579

/-!
# A001580: a(n) = 2^n + n^2.

The programs for A001580, the canonical program `A001580.P876701067235307781` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001580 has offset 0).

The definition of A001580 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n+n²` (program `A001580.P876701067235307781`, by `A001580.P876701067235307781.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001580.P876701067235307781

`2^n+n²`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001580

/-- `2^n+n²` -/
def P876701067235307781.Spec : Prop :=
  ∀ n, (P876701067235307781.a n : ℤ) = A001580 n

theorem P876701067235307781.correct : P876701067235307781.Spec := by
  intro n
  simp only [A001580]

end A001580

/-! ## A001580.P12093066616000876742

`ogf((1-2x+2x^2-3x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A001580.P12093066616000876742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 2, -3] [1, -5, 9, -7, 2] n

end

end A001580.P12093066616000876742

namespace A001580

/-- `ogf((1-2x+2x^2-3x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P12093066616000876742.Spec : Prop :=
  ∀ n, P12093066616000876742.a n = A001580 n

/-- Found by the tactic `generating_function`. -/
theorem P12093066616000876742.correct : P12093066616000876742.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001580, Nat.add_sub_cancel, A001580.P12093066616000876742.a, A001580.P876701067235307781.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001580

/-! ## A001580.P10273052557407728702

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=3, a(2)=8, a(3)=17`
-/

namespace A001580.P10273052557407728702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 8, 17] fun n a =>
  5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)

end

end A001580.P10273052557407728702

namespace A001580

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P10273052557407728702.Spec : Prop :=
  ∀ n, P10273052557407728702.a n = A001580 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10273052557407728702.correct : P10273052557407728702.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A001580, Nat.add_sub_cancel, A001580.P10273052557407728702.a, A001580.P876701067235307781.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A001580, Nat.add_sub_cancel, A001580.P10273052557407728702.a, A001580.P876701067235307781.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A001580

/-! ## A001580.P4670005720109922886

`or(n*n+2^n, char[1])`
-/

namespace A001580.P4670005720109922886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (n * n + 2 ^ n) (if ∃ j, f1 j = n then 1 else 0)

end

end A001580.P4670005720109922886

namespace A001580

/-- `or(n*n+2^n, char[1])` -/
def P4670005720109922886.Spec : Prop :=
  ∀ n, (P4670005720109922886.a n : ℤ) = A001580 n

end A001580

/-! ## A001580.P10658465871780550573

`xor(xor(n², -1)-2^n, -1)`
-/

namespace A001580.P10658465871780550573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.xor (n ^ 2 : ℤ) (-1) - (2 ^ n : ℤ)) (-1)

end

end A001580.P10658465871780550573

namespace A001580

/-- `xor(xor(n², -1)-2^n, -1)` -/
def P10658465871780550573.Spec : Prop :=
  ∀ n, P10658465871780550573.a n = A001580 n

end A001580

/-! ## A001580.P10732434126757649277

`∑[2*a(n-1)]+n²` with `a(0)=1, a(1)=1`
-/

namespace A001580.P10732434126757649277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2

end

end A001580.P10732434126757649277

namespace A001580

/-- `∑[2*a(n-1)]+n²` -/
def P10732434126757649277.Spec : Prop :=
  ∀ n, (P10732434126757649277.a n : ℤ) = A001580 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10732434126757649277.correct : P10732434126757649277.Spec := by
  sequence_tactic Tactics.keepers_merged [A001580] [A001580.P10732434126757649277.f1, A001580.P10732434126757649277.a, A001580.P876701067235307781.a] []

end A001580

/-! ## A001580.P2073475483103182597

`∑[∑[2*(a(n-1)-1)]]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A001580.P2073475483103182597
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n f2 =>
  2 * (f2 (n - 1) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001580.P2073475483103182597

namespace A001580

/-- `∑[∑[2*(a(n-1)-1)]]` -/
def P2073475483103182597.Spec : Prop :=
  ∀ n, P2073475483103182597.a n = A001580 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2073475483103182597.correct : P2073475483103182597.Spec := by
  sequence_tactic Tactics.keepers_merged [A001580] [A001580.P2073475483103182597.f2, A001580.P2073475483103182597.f1, A001580.P2073475483103182597.a, A001580.P876701067235307781.a] []

end A001580

/-! ## A001580.P13440970729663589707

`∑[a(n-1)+2]+2^n` with `a(0)=0, a(1)=1`
-/

namespace A001580.P13440970729663589707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 ^ n

end

end A001580.P13440970729663589707

namespace A001580

/-- `∑[a(n-1)+2]+2^n` -/
def P13440970729663589707.Spec : Prop :=
  ∀ n, (P13440970729663589707.a n : ℤ) = A001580 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13440970729663589707.correct : P13440970729663589707.Spec := by
  sequence_tactic Tactics.keepers_merged [A001580] [A001580.P13440970729663589707.f1, A001580.P13440970729663589707.a, A001580.P876701067235307781.a] []

end A001580

/-! ## A001580.P8377050018483388801

`∑[∑[a(n-1)+a(n-1)-2]]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A001580.P8377050018483388801
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001580.P8377050018483388801

namespace A001580

/-- `∑[∑[a(n-1)+a(n-1)-2]]` -/
def P8377050018483388801.Spec : Prop :=
  ∀ n, P8377050018483388801.a n = A001580 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8377050018483388801.correct : P8377050018483388801.Spec := by
  sequence_tactic Tactics.keepers_merged [A001580] [A001580.P8377050018483388801.f2, A001580.P8377050018483388801.f1, A001580.P8377050018483388801.a, A001580.P876701067235307781.a] []

end A001580

/-! ## A001580.P2775546702435588186

`∑[∑[a(n-1)-(2-a(n-1))]]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A001580.P2775546702435588186
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n f2 =>
  f2 (n - 1) - (2 - f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001580.P2775546702435588186

namespace A001580

/-- `∑[∑[a(n-1)-(2-a(n-1))]]` -/
def P2775546702435588186.Spec : Prop :=
  ∀ n, P2775546702435588186.a n = A001580 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2775546702435588186.correct : P2775546702435588186.Spec := by
  sequence_tactic Tactics.keepers_merged [A001580] [A001580.P2775546702435588186.f2, A001580.P2775546702435588186.f1, A001580.P2775546702435588186.a, A001580.P876701067235307781.a] []

end A001580

/-! ## A001580.P13993484136119672383

`abs(n-A131924(n))`
-/

namespace A001580.P13993484136119672383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - A131924 n|

end

end A001580.P13993484136119672383

namespace A001580

/-- `abs(n-A131924(n))` -/
def P13993484136119672383.Spec : Prop :=
  ∀ n, P13993484136119672383.a n = A001580 n

end A001580

/-! ## A001580.P11830786272348490373

`∑[A000225(abs(1-n))+2*n]`
-/

namespace A001580.P11830786272348490373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 |1 - (n : ℤ)|.toNat + (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001580.P11830786272348490373

namespace A001580

/-- `∑[A000225(abs(1-n))+2*n]` -/
def P11830786272348490373.Spec : Prop :=
  ∀ n, P11830786272348490373.a n = A001580 n

end A001580

/-! ## A001580.P11104114744067317368

`∑[abs(1-A131577(n)-2*n)]`
-/

namespace A001580.P11104114744067317368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A131577 n - (2 * n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001580.P11104114744067317368

namespace A001580

/-- `∑[abs(1-A131577(n)-2*n)]` -/
def P11104114744067317368.Spec : Prop :=
  ∀ n, P11104114744067317368.a n = A001580 n

end A001580

/-! ## A001580.P14760189735707145513

`∑[A011782(n)+A004273(n)]`
-/

namespace A001580.P14760189735707145513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + A004273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001580.P14760189735707145513

namespace A001580

/-- `∑[A011782(n)+A004273(n)]` -/
def P14760189735707145513.Spec : Prop :=
  ∀ n, P14760189735707145513.a n = A001580 n

end A001580

/-! ## A001580.P11989443151850547190

`∑[A011782(n)+record[A006257(n)]]`
-/

namespace A001580.P11989443151850547190
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001580.P11989443151850547190

namespace A001580

/-- `∑[A011782(n)+record[A006257(n)]]` -/
def P11989443151850547190.Spec : Prop :=
  ∀ n, P11989443151850547190.a n = A001580 n

end A001580

/-! ## A001580.P11758368671030462431

`∑[A011782(n)+A004277(n)-1]`
-/

namespace A001580.P11758368671030462431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + A004277 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001580.P11758368671030462431

namespace A001580

/-- `∑[A011782(n)+A004277(n)-1]` -/
def P11758368671030462431.Spec : Prop :=
  ∀ n, P11758368671030462431.a n = A001580 n

end A001580

/-! ## A001580.P9466314838724699643

`∑{#}[n, C(#, n)+C(n, #)+n-1]`
-/

namespace A001580.P9466314838724699643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((Nat.choose k n + Nat.choose n k : ℤ) + ((n : ℤ) - 1))

end

end A001580.P9466314838724699643

namespace A001580

/-- `∑{#}[n, C(#, n)+C(n, #)+n-1]` -/
def P9466314838724699643.Spec : Prop :=
  ∀ n, P9466314838724699643.a n = A001580 n

end A001580

/-! ## A001580.P409721858648948305

`floor(sqrt(A052539(n))+n²)`
-/

namespace A001580.P409721858648948305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (A052539 n : ℝ) + (n ^ 2 : ℝ)⌋

end

end A001580.P409721858648948305

namespace A001580

/-- `floor(sqrt(A052539(n))+n²)` -/
def P409721858648948305.Spec : Prop :=
  ∀ n, P409721858648948305.a n = A001580 n

end A001580

/-!
# A001581: Winning moves in Fibonacci nim.

The programs for A001581, there is no canonical definition to state claims against.
-/

/-! ## A001581.P17434123296604042432

`eq[0, A014588(n+1)]+1`
-/

namespace A001581.P17434123296604042432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A001581.P17434123296604042432

/-! ## A001581.P9707352806426178742

`eq[A000038(n), A014588(n)]`
-/

namespace A001581.P9707352806426178742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P9707352806426178742

/-! ## A001581.P2547492462533889250

`eq[A014588(n), A069517(n+1)]`
-/

namespace A001581.P2547492462533889250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069517 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P2547492462533889250

/-! ## A001581.P7833488389150878610

`eq[A000007(n), A014588(n)]`
-/

namespace A001581.P7833488389150878610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P7833488389150878610

/-! ## A001581.P10174735479127301406

`eq[A014588(n), A099894(n)]`
-/

namespace A001581.P10174735479127301406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099894 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P10174735479127301406

/-! ## A001581.P18194612135426579534

`eq[A014588(n), A130706(n)]`
-/

namespace A001581.P18194612135426579534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P18194612135426579534

/-! ## A001581.P10774383350202104681

`eq[A014588(n), A130713(n)]`
-/

namespace A001581.P10774383350202104681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130713 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P10774383350202104681

/-! ## A001581.P7052988816399863466

`eq[A014588(n), A166926(n)]`
-/

namespace A001581.P7052988816399863466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166926 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P7052988816399863466

/-! ## A001581.P17229548241117381803

`eq[A014588(n), A167876(n)]`
-/

namespace A001581.P17229548241117381803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167876 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P17229548241117381803

/-! ## A001581.P9499016681302417811

`eq[A014588(n), A169585(n)]`
-/

namespace A001581.P9499016681302417811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169585 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P9499016681302417811

/-! ## A001581.P10767190676197757548

`eq[A014588(n), A263013(n)]`
-/

namespace A001581.P10767190676197757548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263013 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P10767190676197757548

/-! ## A001581.P11156278574515912073

`eq[A014588(n), A033324(n+1)]`
-/

namespace A001581.P11156278574515912073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033324 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P11156278574515912073

/-! ## A001581.P15001664162647968440

`eq[A014588(n), A129502(n+1)]`
-/

namespace A001581.P15001664162647968440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129502 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P15001664162647968440

/-! ## A001581.P14359750348524381707

`eq[A014588(n), A154272(n+1)]`
-/

namespace A001581.P14359750348524381707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154272 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P14359750348524381707

/-! ## A001581.P17461348361215401469

`eq[A014588(n), A154281(n+1)]`
-/

namespace A001581.P17461348361215401469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154281 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P17461348361215401469

/-! ## A001581.P16085334662858128879

`eq[A014588(n), A154955(n+1)]`
-/

namespace A001581.P16085334662858128879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154955 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P16085334662858128879

/-! ## A001581.P15893837065876825024

`eq[A014588(n), A173012(n+1)]`
-/

namespace A001581.P15893837065876825024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173012 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P15893837065876825024

/-! ## A001581.P9360196430610212682

`eq[A014588(n), A242457(n+1)]`
-/

namespace A001581.P9360196430610212682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242457 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P9360196430610212682

/-! ## A001581.P4061092327649593201

`eq[A014588(n), A259346(n+1)]`
-/

namespace A001581.P4061092327649593201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259346 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P4061092327649593201

/-! ## A001581.P12989857296650167273

`eq[A014588(n), A285476(n)]`
-/

namespace A001581.P12989857296650167273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285476 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A001581.P12989857296650167273

/-!
# A001582: Product of Fibonacci and Pell numbers.

The programs for A001582, the canonical program `A001582.P9825173375276165875` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001582 has offset 0).

The definition of A001582 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001582.P9343438631320841398

`ogf((1-x^2)/(1-2x-7x^2-2x^3+x^4))`
-/

namespace A001582.P9343438631320841398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1] [1, -2, -7, -2, 1] n

end

end A001582.P9343438631320841398

namespace A001582

/-- `ogf((1-x^2)/(1-2x-7x^2-2x^3+x^4))` -/
def P9343438631320841398.Spec : Prop :=
  ∀ n, P9343438631320841398.a n = A001582 n

/-- Found by the tactic `generating_function`. -/
theorem P9343438631320841398.correct : P9343438631320841398.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001582, Nat.add_sub_cancel, A001582.P9343438631320841398.a, A001582.P9825173375276165875.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001582

/-! ## A001582.P9825173375276165875

`2*a(n-1)+7*a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=10, a(3)=36`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001582

/-- `2*a(n-1)+7*a(n-2)+2*a(n-3)-a(n-4)` -/
def P9825173375276165875.Spec : Prop :=
  ∀ n, P9825173375276165875.a n = A001582 n

theorem P9825173375276165875.correct : P9825173375276165875.Spec := by
  intro n
  simp only [A001582]

end A001582

/-! ## A001582.P15003558154011614795

`A344684(n)-a(n-1)` with `a(0)=1`
-/

namespace A001582.P15003558154011614795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A344684 n - a (n - 1)

end

end A001582.P15003558154011614795

namespace A001582

/-- `A344684(n)-a(n-1)` -/
def P15003558154011614795.Spec : Prop :=
  ∀ n, P15003558154011614795.a n = A001582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15003558154011614795.correct : P15003558154011614795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001582] [A001582.P15003558154011614795.a, A001582.P9825173375276165875.a] [A344684, A344684.P15399548066310970202.a]

end A001582

/-! ## A001582.P10574383431500422810

`abs(A000045(n+1)*A077985(n))`
-/

namespace A001582.P10574383431500422810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000045 (n + 1) * A077985 n|

end

end A001582.P10574383431500422810

namespace A001582

/-- `abs(A000045(n+1)*A077985(n))` -/
def P10574383431500422810.Spec : Prop :=
  ∀ n, P10574383431500422810.a n = A001582 n

end A001582

/-! ## A001582.P1281113616152648295

`A000045(n+1)*∑[A001333(n)]`
-/

namespace A001582.P1281113616152648295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001582.P1281113616152648295

namespace A001582

/-- `A000045(n+1)*∑[A001333(n)]` -/
def P1281113616152648295.Spec : Prop :=
  ∀ n, P1281113616152648295.a n = A001582 n

end A001582

/-! ## A001582.P3308912870150425058

`A000045(n+1)*Δ[A024537(n)]`
-/

namespace A001582.P3308912870150425058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024537 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) * (f1 (n + 1) - f1 n)

end

end A001582.P3308912870150425058

namespace A001582

/-- `A000045(n+1)*Δ[A024537(n)]` -/
def P3308912870150425058.Spec : Prop :=
  ∀ n, P3308912870150425058.a n = A001582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3308912870150425058.correct : P3308912870150425058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001582] [A001582.P3308912870150425058.f1, A001582.P3308912870150425058.a, A001582.P9825173375276165875.a] [A000045, A000045.P11838749114346432762.a, A024537, A024537.P13996438915032775300.a]

end A001582

/-! ## A001582.P15501976903281838793

`A000045(n+1)*A000129(n+1)`
-/

namespace A001582.P15501976903281838793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) * A000129 (n + 1)

end

end A001582.P15501976903281838793

namespace A001582

/-- `A000045(n+1)*A000129(n+1)` -/
def P15501976903281838793.Spec : Prop :=
  ∀ n, P15501976903281838793.a n = A001582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15501976903281838793.correct : P15501976903281838793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001582] [A001582.P15501976903281838793.a, A001582.P9825173375276165875.a] [A000045, A000045.P11838749114346432762.a, A000129, A000129.P3563729298025900801.a]

end A001582

/-! ## A001582.P4426933298586429773

`A000045(n+1)*A215928(n+1)`
-/

namespace A001582.P4426933298586429773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) * A215928 (n + 1)

end

end A001582.P4426933298586429773

namespace A001582

/-- `A000045(n+1)*A215928(n+1)` -/
def P4426933298586429773.Spec : Prop :=
  ∀ n, P4426933298586429773.a n = A001582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4426933298586429773.correct : P4426933298586429773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001582] [A001582.P4426933298586429773.a, A001582.P9825173375276165875.a] [A000045, A000045.P11838749114346432762.a, A215928, A215928.P9292469542158918024.a]

end A001582

/-! ## A001582.P13852735598041560881

`A000129(n+1)*A212804(n+2)`
-/

namespace A001582.P13852735598041560881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) * A212804 (n + 2)

end

end A001582.P13852735598041560881

namespace A001582

/-- `A000129(n+1)*A212804(n+2)` -/
def P13852735598041560881.Spec : Prop :=
  ∀ n, P13852735598041560881.a n = A001582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13852735598041560881.correct : P13852735598041560881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001582] [A001582.P13852735598041560881.a, A001582.P9825173375276165875.a] [A000129, A000129.P3563729298025900801.a, A212804, A212804.P11720252403142705008.a]

end A001582

/-! ## A001582.P9813455388463378755

`A215928(n+1)*A324969(n+2)`
-/

namespace A001582.P9813455388463378755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215928 (n + 1) * A324969 (n + 2)

end

end A001582.P9813455388463378755

namespace A001582

/-- `A215928(n+1)*A324969(n+2)` -/
def P9813455388463378755.Spec : Prop :=
  ∀ n, P9813455388463378755.a n = A001582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9813455388463378755.correct : P9813455388463378755.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001582] [A001582.P9813455388463378755.a, A001582.P9825173375276165875.a] [A215928, A215928.P9292469542158918024.a, A324969, A324969.P8796886275033153302.a]

end A001582

/-! ## A001582.P3323001742811833928

`abs(A176981(n+2))*A000045(n+1)`
-/

namespace A001582.P3323001742811833928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A176981 (n + 2)| * A000045 (n + 1)

end

end A001582.P3323001742811833928

namespace A001582

/-- `abs(A176981(n+2))*A000045(n+1)` -/
def P3323001742811833928.Spec : Prop :=
  ∀ n, P3323001742811833928.a n = A001582 n

end A001582

/-! ## A001582.P10269145654183581716

`A000045(n+1)*Δ[A171842(n+1)]`
-/

namespace A001582.P10269145654183581716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171842 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) * (f1 (n + 1) - f1 n)

end

end A001582.P10269145654183581716

namespace A001582

/-- `A000045(n+1)*Δ[A171842(n+1)]` -/
def P10269145654183581716.Spec : Prop :=
  ∀ n, P10269145654183581716.a n = A001582 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10269145654183581716.correct : P10269145654183581716.Spec := by
  sequence_tactic Tactics.window7_closers_references [A001582] [A001582.P10269145654183581716.f1, A001582.P10269145654183581716.a, A001582.P9825173375276165875.a] [A000045, A000045.P11838749114346432762.a, A171842, A171842.P6024485262244088132.a]

end A001582

/-! ## A001582.P7455495132052995234

`Δ[A000071(n+2)]*A000129(n+1)`
-/

namespace A001582.P7455495132052995234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000129 (n + 1)

end

end A001582.P7455495132052995234

namespace A001582

/-- `Δ[A000071(n+2)]*A000129(n+1)` -/
def P7455495132052995234.Spec : Prop :=
  ∀ n, P7455495132052995234.a n = A001582 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P7455495132052995234.correct : P7455495132052995234.Spec := by
  sequence_tactic Tactics.window7_closers_references [A001582] [A001582.P7455495132052995234.f1, A001582.P7455495132052995234.a, A001582.P9825173375276165875.a] [A000071, A000071.P17543778731970887199.a, A000129, A000129.P3563729298025900801.a, A000045, A000045.P11838749114346432762.a]

end A001582

/-! ## A001582.P3201213827573384011

`(A174191(n+1)-1)*A000045(n+1)`
-/

namespace A001582.P3201213827573384011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A174191 (n + 1) - 1) * A000045 (n + 1)

end

end A001582.P3201213827573384011

namespace A001582

/-- `(A174191(n+1)-1)*A000045(n+1)` -/
def P3201213827573384011.Spec : Prop :=
  ∀ n, P3201213827573384011.a n = A001582 n

end A001582

/-! ## A001582.P5049944144226192008

`A000045(n+1)*A155046(2*(n+1))`
-/

namespace A001582.P5049944144226192008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) * A155046 (2 * (n + 1))

end

end A001582.P5049944144226192008

namespace A001582

/-- `A000045(n+1)*A155046(2*(n+1))` -/
def P5049944144226192008.Spec : Prop :=
  ∀ n, P5049944144226192008.a n = A001582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5049944144226192008.correct : P5049944144226192008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001582] [A001582.P5049944144226192008.a, A001582.P9825173375276165875.a] [A000045, A000045.P11838749114346432762.a, A155046, A155046.P11846162240050115571.a]

end A001582

/-! ## A001582.P18159503515510893772

`A000045(n+1)/2*A052542(n+1)`
-/

namespace A001582.P18159503515510893772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 1) : ℚ) / 2 * (A052542 (n + 1) : ℚ)

end

end A001582.P18159503515510893772

namespace A001582

/-- `A000045(n+1)/2*A052542(n+1)` -/
def P18159503515510893772.Spec : Prop :=
  ∀ n, P18159503515510893772.a n = (A001582 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P18159503515510893772.correct : P18159503515510893772.Spec := by
  sequence_tactic Tactics.window7_closers_references [A001582] [A001582.P18159503515510893772.a, A001582.P9825173375276165875.a] [A000045, A000045.P11838749114346432762.a, A052542, A052542.P15719751164566101536.a]

end A001582

/-! ## A001582.P4230087080112382621

`A000045(n+1)/2*A163271(n+2)`
-/

namespace A001582.P4230087080112382621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 1) : ℚ) / 2 * (A163271 (n + 2) : ℚ)

end

end A001582.P4230087080112382621

namespace A001582

/-- `A000045(n+1)/2*A163271(n+2)` -/
def P4230087080112382621.Spec : Prop :=
  ∀ n, P4230087080112382621.a n = (A001582 n : ℚ)

end A001582

/-! ## A001582.P10705285608147876334

`xor(1, A111954(n+1))*A000045(n+1)`
-/

namespace A001582.P10705285608147876334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A111954 (n + 1)) * A000045 (n + 1)

end

end A001582.P10705285608147876334

namespace A001582

/-- `xor(1, A111954(n+1))*A000045(n+1)` -/
def P10705285608147876334.Spec : Prop :=
  ∀ n, P10705285608147876334.a n = A001582 n

end A001582

/-! ## A001582.P15953852749686645052

`A344684(n)-A000045(n)*A000129(n)`
-/

namespace A001582.P15953852749686645052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344684 n - A000045 n * A000129 n

end

end A001582.P15953852749686645052

namespace A001582

/-- `A344684(n)-A000045(n)*A000129(n)` -/
def P15953852749686645052.Spec : Prop :=
  ∀ n, P15953852749686645052.a n = A001582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15953852749686645052.correct : P15953852749686645052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001582] [A001582.P15953852749686645052.a, A001582.P9825173375276165875.a] [A000045, A000045.P11838749114346432762.a, A000129, A000129.P3563729298025900801.a, A344684, A344684.P15399548066310970202.a]

end A001582

/-! ## A001582.P9336499500249472347

`(A106515(n)-A006684(n))*A000045(n+1)`
-/

namespace A001582.P9336499500249472347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A106515 n - A006684 n) * A000045 (n + 1)

end

end A001582.P9336499500249472347

namespace A001582

/-- `(A106515(n)-A006684(n))*A000045(n+1)` -/
def P9336499500249472347.Spec : Prop :=
  ∀ n, P9336499500249472347.a n = A001582 n

end A001582

/-!
# A001583: Artiads: the primes p == 1 (mod 5) for which Fibonacci((p-1)/5) is divisible by p.

The programs for A001583, there is no canonical definition to state claims against.
-/

/-! ## A001583.P14655628165375555167

`A087558(A088987(n+2)-A006925(n))`
-/

namespace A001583.P14655628165375555167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087558 (A088987 (n + 2) - A006925 n).toNat

end

end A001583.P14655628165375555167

/-!
# A001584: A generalized Fibonacci sequence.

The programs for A001584, the canonical program `A001584.P15986511907467294115` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001584 has offset 0).

The definition of A001584 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001584.P15986511907467294115

`ogf((1+x+x^2-x^3-x^4-x^5)/(1-2x^3+x^6-x^8))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001584

/-- `ogf((1+x+x^2-x^3-x^4-x^5)/(1-2x^3+x^6-x^8))` -/
def P15986511907467294115.Spec : Prop :=
  ∀ n, P15986511907467294115.a n = A001584 n

theorem P15986511907467294115.correct : P15986511907467294115.Spec := by
  intro n
  simp only [A001584]

end A001584

/-!
# A001585: a(n) = 3^n + n^3.

The programs for A001585, the canonical program `A001585.P4821512813318455384` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001585 has offset 0).

The definition of A001585 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n+n^3` (program `A001585.P4821512813318455384`, by `A001585.P4821512813318455384.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001585.P4821512813318455384

`3^n+n^3`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001585

/-- `3^n+n^3` -/
def P4821512813318455384.Spec : Prop :=
  ∀ n, (P4821512813318455384.a n : ℤ) = A001585 n

theorem P4821512813318455384.correct : P4821512813318455384.Spec := by
  intro n
  simp only [A001585]

end A001585

/-! ## A001585.P4507819605391286579

`ogf((1-3x+7x^2-15x^3-2x^4)/(1-7x+18x^2-22x^3+13x^4-3x^5))`
-/

namespace A001585.P4507819605391286579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 7, -15, -2] [1, -7, 18, -22, 13, -3] n

end

end A001585.P4507819605391286579

namespace A001585

/-- `ogf((1-3x+7x^2-15x^3-2x^4)/(1-7x+18x^2-22x^3+13x^4-3x^5))` -/
def P4507819605391286579.Spec : Prop :=
  ∀ n, P4507819605391286579.a n = A001585 n

/-- Found by the tactic `generating_function`. -/
theorem P4507819605391286579.correct : P4507819605391286579.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001585, Nat.add_sub_cancel, A001585.P4507819605391286579.a, A001585.P4821512813318455384.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A001585

/-! ## A001585.P9180154008055925443

`abs(3*n-A220509(n))`
-/

namespace A001585.P9180154008055925443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 * n : ℤ) - A220509 n|

end

end A001585.P9180154008055925443

namespace A001585

/-- `abs(3*n-A220509(n))` -/
def P9180154008055925443.Spec : Prop :=
  ∀ n, P9180154008055925443.a n = A001585 n

end A001585

/-! ## A001585.P10120071265050811374

`Δ[A003462(n)+A161680(n)²]`
-/

namespace A001585.P10120071265050811374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n + A161680 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001585.P10120071265050811374

namespace A001585

/-- `Δ[A003462(n)+A161680(n)²]` -/
def P10120071265050811374.Spec : Prop :=
  ∀ n, P10120071265050811374.a n = A001585 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10120071265050811374.correct : P10120071265050811374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001585] [A001585.P10120071265050811374.f1, A001585.P10120071265050811374.a, A001585.P4821512813318455384.a] [A003462, A003462.P13985754852886705544.a, A161680, A161680.P17206074215489759881.a]

end A001585

/-! ## A001585.P12762202416396380463

`record[A198063(n)+A140303(n)]`
-/

namespace A001585.P12762202416396380463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198063 n + A140303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001585.P12762202416396380463

namespace A001585

/-- `record[A198063(n)+A140303(n)]` -/
def P12762202416396380463.Spec : Prop :=
  ∀ n, P12762202416396380463.a n = A001585 n

end A001585

/-! ## A001585.P3817679046802025626

`A055652(A167614(n+2))`
-/

namespace A001585.P3817679046802025626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055652 (A167614 (n + 2)).toNat

end

end A001585.P3817679046802025626

namespace A001585

/-- `A055652(A167614(n+2))` -/
def P3817679046802025626.Spec : Prop :=
  ∀ n, P3817679046802025626.a n = A001585 n

end A001585

/-!
# A001586: Generalized Euler numbers, or Springer numbers.

The programs for A001586, there is no canonical definition to state claims against.
-/

/-! ## A001586.P7014029262379640407

`abs(A188458(n))`
-/

namespace A001586.P7014029262379640407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A188458 n|

end

end A001586.P7014029262379640407

/-! ## A001586.P16576149226625478043

`abs(A212435(n))`
-/

namespace A001586.P16576149226625478043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A212435 n|

end

end A001586.P16576149226625478043

/-! ## A001586.P6162136246738315558

`abs(A117442(∑[n]))`
-/

namespace A001586.P6162136246738315558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117442 (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A001586.P6162136246738315558

/-! ## A001586.P8922170650414678351

`A057077(n)*A188458(n)`
-/

namespace A001586.P8922170650414678351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 n * A188458 n

end

end A001586.P8922170650414678351

/-! ## A001586.P10845699361756707215

`gcd(A000038(n), A188458(n))`
-/

namespace A001586.P10845699361756707215
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A188458 n)

end

end A001586.P10845699361756707215

/-! ## A001586.P17269233966422330178

`lcm(A033999(n), A188458(n))`
-/

namespace A001586.P17269233966422330178
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A033999 n) (A188458 n)

end

end A001586.P17269233966422330178

/-! ## A001586.P10786344104788194394

`A057077(n+1)*A212435(n)`
-/

namespace A001586.P10786344104788194394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (n + 1) * A212435 n

end

end A001586.P10786344104788194394

/-! ## A001586.P10075088289298695967

`A033999(A004526(n))*A188458(n)`
-/

namespace A001586.P10075088289298695967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A004526 n).toNat * A188458 n

end

end A001586.P10075088289298695967

/-! ## A001586.P5386574790813349852

`A079858(n)/A000079(n)`
-/

namespace A001586.P5386574790813349852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079858 n : ℚ) / (A000079 n : ℚ)

end

end A001586.P5386574790813349852

/-!
# A001587: Generalized Euler numbers.

The programs for A001587, there is no canonical definition to state claims against.
-/

/-! ## A001587.P9068521564391251963

`abs(A156332(n)+A156330(n))`
-/

namespace A001587.P9068521564391251963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A156332 n + A156330 n|

end

end A001587.P9068521564391251963

/-! ## A001587.P14328395333671474033

`∪[A000411(n+1), A000192(n)]`
-/

namespace A001587.P14328395333671474033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000411 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000192 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001587.P14328395333671474033

/-! ## A001587.P14725685877969803980

`∪[2*A352977(n), A000411(n+1)]`
-/

namespace A001587.P14725685877969803980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A352977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000411 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001587.P14725685877969803980

/-!
# A001588: a(n) = a(n-1) + a(n-2) - 1.

The programs for A001588, the canonical program `A001588.P17789746109592414280` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001588 has offset 0).

The definition of A001588 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)-1` (program `A001588.P17789746109592414280`, by `A001588.P17789746109592414280.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001588.P12338553827185058838

`ogf((1+x-3x^2)/(1-2x+x^3))`
-/

namespace A001588.P12338553827185058838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -3] [1, -2, 0, 1] n

end

end A001588.P12338553827185058838

namespace A001588

/-- `ogf((1+x-3x^2)/(1-2x+x^3))` -/
def P12338553827185058838.Spec : Prop :=
  ∀ n, P12338553827185058838.a n = A001588 n

/-- Found by the tactic `generating_function`. -/
theorem P12338553827185058838.correct : P12338553827185058838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001588, Nat.add_sub_cancel, A001588.P12338553827185058838.a, A001588.P17789746109592414280.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001588

/-! ## A001588.P17789746109592414280

`a(n-1)+a(n-2)-1` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001588

/-- `a(n-1)+a(n-2)-1` -/
def P17789746109592414280.Spec : Prop :=
  ∀ n, P17789746109592414280.a n = A001588 n

theorem P17789746109592414280.correct : P17789746109592414280.Spec := by
  intro n
  simp only [A001588]

end A001588

/-! ## A001588.P14083884068292426593

`2*A000045(n)+1`
-/

namespace A001588.P14083884068292426593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 n + 1

end

end A001588.P14083884068292426593

namespace A001588

/-- `2*A000045(n)+1` -/
def P14083884068292426593.Spec : Prop :=
  ∀ n, P14083884068292426593.a n = A001588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14083884068292426593.correct : P14083884068292426593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001588] [A001588.P14083884068292426593.a, A001588.P17789746109592414280.a] [A000045, A000045.P11838749114346432762.a]

end A001588

/-! ## A001588.P2744603211028966315

`A000045(n)+A001611(n)`
-/

namespace A001588.P2744603211028966315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + A001611 n

end

end A001588.P2744603211028966315

namespace A001588

/-- `A000045(n)+A001611(n)` -/
def P2744603211028966315.Spec : Prop :=
  ∀ n, P2744603211028966315.a n = A001588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2744603211028966315.correct : P2744603211028966315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001588] [A001588.P2744603211028966315.a, A001588.P17789746109592414280.a] [A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a]

end A001588

/-! ## A001588.P11021726484211625683

`a(n-1)-1+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A001588.P11021726484211625683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) - 1 + a (n - 2)

end

end A001588.P11021726484211625683

namespace A001588

/-- `a(n-1)-1+a(n-2)` -/
def P11021726484211625683.Spec : Prop :=
  ∀ n, P11021726484211625683.a n = A001588 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11021726484211625683.correct : P11021726484211625683.Spec := by
  intro n
  simp only [A001588, Nat.add_sub_cancel, A001588.P11021726484211625683.a, A001588.P17789746109592414280.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001588

/-! ## A001588.P7029710697095515832

`a(n-1)-(1-a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A001588.P7029710697095515832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) - (1 - a (n - 2))

end

end A001588.P7029710697095515832

namespace A001588

/-- `a(n-1)-(1-a(n-2))` -/
def P7029710697095515832.Spec : Prop :=
  ∀ n, P7029710697095515832.a n = A001588 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7029710697095515832.correct : P7029710697095515832.Spec := by
  intro n
  simp only [A001588, Nat.add_sub_cancel, A001588.P7029710697095515832.a, A001588.P17789746109592414280.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001588

/-! ## A001588.P14709651018249127364

`or(1, A055389(n))`
-/

namespace A001588.P14709651018249127364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A055389 n)

end

end A001588.P14709651018249127364

namespace A001588

/-- `or(1, A055389(n))` -/
def P14709651018249127364.Spec : Prop :=
  ∀ n, P14709651018249127364.a n = A001588 n

end A001588

/-! ## A001588.P9579997826859084356

`or(1, A166012(n))`
-/

namespace A001588.P9579997826859084356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A166012 n)

end

end A001588.P9579997826859084356

namespace A001588

/-- `or(1, A166012(n))` -/
def P9579997826859084356.Spec : Prop :=
  ∀ n, P9579997826859084356.a n = A001588 n

end A001588

/-! ## A001588.P3211817671221261335

`or(1, A377368(n))`
-/

namespace A001588.P3211817671221261335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A377368 n)

end

end A001588.P3211817671221261335

namespace A001588

/-- `or(1, A377368(n))` -/
def P3211817671221261335.Spec : Prop :=
  ∀ n, P3211817671221261335.a n = A001588 n

end A001588

/-! ## A001588.P4752802717519239567

`∑[abs(Δ[A006355(n)])]`
-/

namespace A001588.P4752802717519239567
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001588.P4752802717519239567

namespace A001588

/-- `∑[abs(Δ[A006355(n)])]` -/
def P4752802717519239567.Spec : Prop :=
  ∀ n, P4752802717519239567.a n = A001588 n

end A001588

/-! ## A001588.P13178250030320058859

`A006355(n+1)+1`
-/

namespace A001588.P13178250030320058859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (n + 1) + 1

end

end A001588.P13178250030320058859

namespace A001588

/-- `A006355(n+1)+1` -/
def P13178250030320058859.Spec : Prop :=
  ∀ n, P13178250030320058859.a n = A001588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13178250030320058859.correct : P13178250030320058859.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001588] [A001588.P13178250030320058859.a, A001588.P17789746109592414280.a] [A006355, A006355.P1385237304681338080.a]

end A001588

/-! ## A001588.P4477621321440330900

`A118658(n+1)+1`
-/

namespace A001588.P4477621321440330900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 (n + 1) + 1

end

end A001588.P4477621321440330900

namespace A001588

/-- `A118658(n+1)+1` -/
def P4477621321440330900.Spec : Prop :=
  ∀ n, P4477621321440330900.a n = A001588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4477621321440330900.correct : P4477621321440330900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001588] [A001588.P4477621321440330900.a, A001588.P17789746109592414280.a] [A118658, A118658.P8652943087803871292.a]

end A001588

/-! ## A001588.P12778340665911824764

`A198834(n+2)+1`
-/

namespace A001588.P12778340665911824764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198834 (n + 2) + 1

end

end A001588.P12778340665911824764

namespace A001588

/-- `A198834(n+2)+1` -/
def P12778340665911824764.Spec : Prop :=
  ∀ n, P12778340665911824764.a n = A001588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12778340665911824764.correct : P12778340665911824764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001588] [A001588.P12778340665911824764.a, A001588.P17789746109592414280.a] [A198834, A198834.P293684814417992349.a]

end A001588

/-! ## A001588.P10810357733945961372

`2*A001611(n)-1`
-/

namespace A001588.P10810357733945961372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001611 n - 1

end

end A001588.P10810357733945961372

namespace A001588

/-- `2*A001611(n)-1` -/
def P10810357733945961372.Spec : Prop :=
  ∀ n, P10810357733945961372.a n = A001588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10810357733945961372.correct : P10810357733945961372.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001588] [A001588.P10810357733945961372.a, A001588.P17789746109592414280.a] [A001611, A001611.P16593652898942925329.a, A000045, A000045.P11838749114346432762.a]

end A001588

/-! ## A001588.P14521642240492118320

`2*A157725(n)-3`
-/

namespace A001588.P14521642240492118320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A157725 n - 3

end

end A001588.P14521642240492118320

namespace A001588

/-- `2*A157725(n)-3` -/
def P14521642240492118320.Spec : Prop :=
  ∀ n, P14521642240492118320.a n = A001588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14521642240492118320.correct : P14521642240492118320.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001588] [A001588.P14521642240492118320.a, A001588.P17789746109592414280.a] [A157725, A157725.P13486500630838488650.a, A000045, A000045.P11838749114346432762.a]

end A001588

/-! ## A001588.P7756024504443277055

`2*A157726(n)-5`
-/

namespace A001588.P7756024504443277055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A157726 n - 5

end

end A001588.P7756024504443277055

namespace A001588

/-- `2*A157726(n)-5` -/
def P7756024504443277055.Spec : Prop :=
  ∀ n, P7756024504443277055.a n = A001588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7756024504443277055.correct : P7756024504443277055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001588] [A001588.P7756024504443277055.a, A001588.P17789746109592414280.a] [A157726, A157726.P7037374530455403318.a, A000045, A000045.P11838749114346432762.a]

end A001588

/-! ## A001588.P15236219606783641503

`or(1, A062114(n)+1)`
-/

namespace A001588.P15236219606783641503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A062114 n + 1)

end

end A001588.P15236219606783641503

namespace A001588

/-- `or(1, A062114(n)+1)` -/
def P15236219606783641503.Spec : Prop :=
  ∀ n, P15236219606783641503.a n = A001588 n

end A001588

/-! ## A001588.P820905628894153202

`or(1, A253198(n)+1)`
-/

namespace A001588.P820905628894153202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A253198 n + 1)

end

end A001588.P820905628894153202

namespace A001588

/-- `or(1, A253198(n)+1)` -/
def P820905628894153202.Spec : Prop :=
  ∀ n, P820905628894153202.a n = A001588 n

end A001588

/-! ## A001588.P9148342306612878585

`or(1, A163733(n+2))`
-/

namespace A001588.P9148342306612878585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A163733 (n + 2))

end

end A001588.P9148342306612878585

namespace A001588

/-- `or(1, A163733(n+2))` -/
def P9148342306612878585.Spec : Prop :=
  ∀ n, P9148342306612878585.a n = A001588 n

end A001588

/-! ## A001588.P15468514549238725253

`2*A212804(n+1)+1`
-/

namespace A001588.P15468514549238725253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A212804 (n + 1) + 1

end

end A001588.P15468514549238725253

namespace A001588

/-- `2*A212804(n+1)+1` -/
def P15468514549238725253.Spec : Prop :=
  ∀ n, P15468514549238725253.a n = A001588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15468514549238725253.correct : P15468514549238725253.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001588] [A001588.P15468514549238725253.a, A001588.P17789746109592414280.a] [A212804, A212804.P11720252403142705008.a]

end A001588

/-!
# A001589: a(n) = 4^n + n^4.

The programs for A001589, the canonical program `A001589.P5874396592666790228` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001589 has offset 0).

The definition of A001589 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4^n+n^4` (program `A001589.P5874396592666790228`, by `A001589.P5874396592666790228.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001589.P5874396592666790228

`4^n+n^4`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001589

/-- `4^n+n^4` -/
def P5874396592666790228.Spec : Prop :=
  ∀ n, (P5874396592666790228.a n : ℤ) = A001589 n

theorem P5874396592666790228.correct : P5874396592666790228.Spec := by
  intro n
  simp only [A001589]

end A001589

/-! ## A001589.P5770540793190406362

`ogf((1-4x+17x^2-43x^3-38x^4-5x^5)/(1-9x+30x^2-50x^3+45x^4-21x^5+4x^6))`
-/

namespace A001589.P5770540793190406362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 17, -43, -38, -5] [1, -9, 30, -50, 45, -21, 4] n

end

end A001589.P5770540793190406362

namespace A001589

/-- `ogf((1-4x+17x^2-43x^3-38x^4-5x^5)/(1-9x+30x^2-50x^3+45x^4-21x^5+4x^6))` -/
def P5770540793190406362.Spec : Prop :=
  ∀ n, P5770540793190406362.a n = A001589 n

/-- Found by the tactic `generating_function`. -/
theorem P5770540793190406362.correct : P5770540793190406362.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001589, Nat.add_sub_cancel, A001589.P5770540793190406362.a, A001589.P5874396592666790228.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A001589

/-! ## A001589.P3522016321936661772

`∑[4*a(n-1)]+n²²` with `a(0)=1, a(1)=3`
-/

namespace A001589.P3522016321936661772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2) ^ 2

end

end A001589.P3522016321936661772

namespace A001589

/-- `∑[4*a(n-1)]+n²²` -/
def P3522016321936661772.Spec : Prop :=
  ∀ n, (P3522016321936661772.a n : ℤ) = A001589 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3522016321936661772.correct : P3522016321936661772.Spec := by
  sequence_tactic Tactics.keepers_merged [A001589] [A001589.P3522016321936661772.f1, A001589.P3522016321936661772.a, A001589.P5874396592666790228.a] []

end A001589

/-! ## A001589.P9798014097803051278

`record[A095831(n+1)²+A130321(n)²]`
-/

namespace A001589.P9798014097803051278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095831 (n + 1) ^ 2 + A130321 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001589.P9798014097803051278

namespace A001589

/-- `record[A095831(n+1)²+A130321(n)²]` -/
def P9798014097803051278.Spec : Prop :=
  ∀ n, P9798014097803051278.a n = A001589 n

end A001589

/-! ## A001589.P15082719277720052687

`A156354(A155212(n)+12)`
-/

namespace A001589.P15082719277720052687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156354 (A155212 n + 12).toNat

end

end A001589.P15082719277720052687

namespace A001589

/-- `A156354(A155212(n)+12)` -/
def P15082719277720052687.Spec : Prop :=
  ∀ n, P15082719277720052687.a n = A001589 n

end A001589

/-! ## A001589.P1738400366872723436

`A055652(eq[4, A002262(n)])`
-/

namespace A001589.P1738400366872723436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055652 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A001589.P1738400366872723436

namespace A001589

/-- `A055652(eq[4, A002262(n)])` -/
def P1738400366872723436.Spec : Prop :=
  ∀ n, P1738400366872723436.a n = A001589 n

end A001589

/-!
# A001590: Tribonacci numbers: a(n) = a(n-1) + a(n-2) + a(n-3) with a(0)=0, a(1)=1, a(2)=0.

The programs for A001590, the canonical program `A001590.P10373931554695472874` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001590 has offset 0).

The definition of A001590 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+a(n-3)` (program `A001590.P10373931554695472874`, by `A001590.P10373931554695472874.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001590.P3285063173439077135

`ogf((x-x^2)/(1-x-x^2-x^3))`
-/

namespace A001590.P3285063173439077135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1] [1, -1, -1, -1] n

end

end A001590.P3285063173439077135

namespace A001590

/-- `ogf((x-x^2)/(1-x-x^2-x^3))` -/
def P3285063173439077135.Spec : Prop :=
  ∀ n, P3285063173439077135.a n = A001590 n

/-- Found by the tactic `generating_function`. -/
theorem P3285063173439077135.correct : P3285063173439077135.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001590, Nat.add_sub_cancel, A001590.P3285063173439077135.a, A001590.P10373931554695472874.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001590

/-! ## A001590.P17500540643808141158

`2*a(n-1)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=1`
-/

namespace A001590.P17500540643808141158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0, 1] fun n a =>
  2 * a (n - 1) - a (n - 4)

end

end A001590.P17500540643808141158

namespace A001590

/-- `2*a(n-1)-a(n-4)` -/
def P17500540643808141158.Spec : Prop :=
  ∀ n, P17500540643808141158.a n = A001590 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17500540643808141158.correct : P17500540643808141158.Spec := by
  sequence_tactic Tactics.keepers_merged [A001590] [A001590.P17500540643808141158.a, A001590.P10373931554695472874.a] []

end A001590

/-! ## A001590.P10373931554695472874

`a(n-1)+a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=0`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001590

/-- `a(n-1)+a(n-2)+a(n-3)` -/
def P10373931554695472874.Spec : Prop :=
  ∀ n, (P10373931554695472874.a n : ℤ) = A001590 n

theorem P10373931554695472874.correct : P10373931554695472874.Spec := by
  intro n
  simp only [A001590]

end A001590

/-! ## A001590.P4939946418562554074

`A000073(n+1)-A000073(n)`
-/

namespace A001590.P4939946418562554074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (n + 1) - A000073 n

end

end A001590.P4939946418562554074

namespace A001590

/-- `A000073(n+1)-A000073(n)` -/
def P4939946418562554074.Spec : Prop :=
  ∀ n, P4939946418562554074.a n = A001590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4939946418562554074.correct : P4939946418562554074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P4939946418562554074.a, A001590.P10373931554695472874.a] [A000073, A000073.P7141908421961241923.a]

end A001590

/-! ## A001590.P17283278251063844932

`a(n-1)+a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A001590.P17283278251063844932
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0] fun n a =>
  a (n - 1) + (a (n - 2) + a (n - 3))

end

end A001590.P17283278251063844932

namespace A001590

/-- `a(n-1)+a(n-2)+a(n-3)` -/
def P17283278251063844932.Spec : Prop :=
  ∀ n, (P17283278251063844932.a n : ℤ) = A001590 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17283278251063844932.correct : P17283278251063844932.Spec := by
  intro n
  simp only [A001590, Nat.add_sub_cancel, A001590.P17283278251063844932.a, A001590.P10373931554695472874.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001590

/-! ## A001590.P7399452735998237405

`a(n-1)-floor(a(n-4)-a(n-1))` with `a(0)=0, a(1)=1, a(2)=0, a(3)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A001590.P7399452735998237405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0, 1] fun n a =>
  a (n - 1) - (a (n - 4) - a (n - 1))

end

end A001590.P7399452735998237405

namespace A001590

/-- `a(n-1)-floor(a(n-4)-a(n-1))` -/
def P7399452735998237405.Spec : Prop :=
  ∀ n, P7399452735998237405.a n = A001590 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7399452735998237405.correct : P7399452735998237405.Spec := by
  sequence_tactic Tactics.keepers_merged [A001590] [A001590.P7399452735998237405.a, A001590.P10373931554695472874.a] []

end A001590

/-! ## A001590.P11388544666989362190

`A114952(A042963(n+1))`
-/

namespace A001590.P11388544666989362190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114952 (A042963 (n + 1)).toNat

end

end A001590.P11388544666989362190

namespace A001590

/-- `A114952(A042963(n+1))` -/
def P11388544666989362190.Spec : Prop :=
  ∀ n, P11388544666989362190.a n = A001590 n

end A001590

/-! ## A001590.P5531373523495778854

`∑[A081172(n)-A000073(n)]-1`
-/

namespace A001590.P5531373523495778854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081172 n - A000073 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A001590.P5531373523495778854

namespace A001590

/-- `∑[A081172(n)-A000073(n)]-1` -/
def P5531373523495778854.Spec : Prop :=
  ∀ n, P5531373523495778854.a n = A001590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5531373523495778854.correct : P5531373523495778854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P5531373523495778854.f1, A001590.P5531373523495778854.a, A001590.P10373931554695472874.a] [A000073, A000073.P7141908421961241923.a, A081172, A081172.P8597232712458185604.a]

end A001590

/-! ## A001590.P1045887650483974603

`Δ[A000073(n)]`
-/

namespace A001590.P1045887650483974603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001590.P1045887650483974603

namespace A001590

/-- `Δ[A000073(n)]` -/
def P1045887650483974603.Spec : Prop :=
  ∀ n, P1045887650483974603.a n = A001590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1045887650483974603.correct : P1045887650483974603.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P1045887650483974603.f1, A001590.P1045887650483974603.a, A001590.P10373931554695472874.a] [A000073, A000073.P7141908421961241923.a]

end A001590

/-! ## A001590.P17839202898468860934

`A276658(n)-A081172(n)`
-/

namespace A001590.P17839202898468860934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276658 n - A081172 n

end

end A001590.P17839202898468860934

namespace A001590

/-- `A276658(n)-A081172(n)` -/
def P17839202898468860934.Spec : Prop :=
  ∀ n, P17839202898468860934.a n = A001590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17839202898468860934.correct : P17839202898468860934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P17839202898468860934.a, A001590.P10373931554695472874.a] [A081172, A081172.P8597232712458185604.a, A276658, A276658.P15196334201113624955.a]

end A001590

/-! ## A001590.P14881634194595406091

`(A020992(n)-A000073(n))/2`
-/

namespace A001590.P14881634194595406091
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020992 n - A000073 n : ℚ) / 2

end

end A001590.P14881634194595406091

namespace A001590

/-- `(A020992(n)-A000073(n))/2` -/
def P14881634194595406091.Spec : Prop :=
  ∀ n, P14881634194595406091.a n = (A001590 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14881634194595406091.correct : P14881634194595406091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P14881634194595406091.a, A001590.P10373931554695472874.a] [A000073, A000073.P7141908421961241923.a, A020992, A020992.P12214307085020414331.a]

end A001590

/-! ## A001590.P9721529101882420867

`Δ[Δ[A192804(n)]]`
-/

namespace A001590.P9721529101882420867
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192804 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001590.P9721529101882420867

namespace A001590

/-- `Δ[Δ[A192804(n)]]` -/
def P9721529101882420867.Spec : Prop :=
  ∀ n, P9721529101882420867.a n = A001590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9721529101882420867.correct : P9721529101882420867.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P9721529101882420867.f2, A001590.P9721529101882420867.f1, A001590.P9721529101882420867.a, A001590.P10373931554695472874.a] [A192804, A192804.P8468806043529360004.a]

end A001590

/-! ## A001590.P11319939341945097262

`Δ[A354784(n)/2]`
-/

namespace A001590.P11319939341945097262
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A354784 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001590.P11319939341945097262

namespace A001590

/-- `Δ[A354784(n)/2]` -/
def P11319939341945097262.Spec : Prop :=
  ∀ n, P11319939341945097262.a n = (A001590 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11319939341945097262.correct : P11319939341945097262.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P11319939341945097262.f1, A001590.P11319939341945097262.a, A001590.P10373931554695472874.a] [A354784, A354784.P12902616897900981970.a]

end A001590

/-! ## A001590.P9596610492520981556

`A275778(n)-A000213(n)`
-/

namespace A001590.P9596610492520981556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275778 n - A000213 n

end

end A001590.P9596610492520981556

namespace A001590

/-- `A275778(n)-A000213(n)` -/
def P9596610492520981556.Spec : Prop :=
  ∀ n, P9596610492520981556.a n = A001590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9596610492520981556.correct : P9596610492520981556.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P9596610492520981556.a, A001590.P10373931554695472874.a] [A000213, A000213.P15684087444544399495.a, A275778, A275778.P8831256019444750021.a]

end A001590

/-! ## A001590.P17520057043173411463

`2*A000213(n)-A214899(n)`
-/

namespace A001590.P17520057043173411463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000213 n - A214899 n

end

end A001590.P17520057043173411463

namespace A001590

/-- `2*A000213(n)-A214899(n)` -/
def P17520057043173411463.Spec : Prop :=
  ∀ n, P17520057043173411463.a n = A001590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17520057043173411463.correct : P17520057043173411463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P17520057043173411463.a, A001590.P10373931554695472874.a] [A000213, A000213.P15684087444544399495.a, A214899, A214899.P7873589326808880822.a]

end A001590

/-! ## A001590.P17529916207799144292

`A213816(2*n+1)-A081172(n+1)`
-/

namespace A001590.P17529916207799144292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213816 (2 * n + 1) - A081172 (n + 1)

end

end A001590.P17529916207799144292

namespace A001590

/-- `A213816(2*n+1)-A081172(n+1)` -/
def P17529916207799144292.Spec : Prop :=
  ∀ n, P17529916207799144292.a n = A001590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17529916207799144292.correct : P17529916207799144292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P17529916207799144292.a, A001590.P10373931554695472874.a] [A081172, A081172.P8597232712458185604.a, A213816, A213816.P130272224449706892.a]

end A001590

/-! ## A001590.P5309166943428592944

`A000213(n)+A081172(n)-A141036(n)`
-/

namespace A001590.P5309166943428592944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 n + (A081172 n - A141036 n)

end

end A001590.P5309166943428592944

namespace A001590

/-- `A000213(n)+A081172(n)-A141036(n)` -/
def P5309166943428592944.Spec : Prop :=
  ∀ n, P5309166943428592944.a n = A001590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5309166943428592944.correct : P5309166943428592944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P5309166943428592944.a, A001590.P10373931554695472874.a] [A000213, A000213.P15684087444544399495.a, A081172, A081172.P8597232712458185604.a, A141036, A141036.P12016863932233638323.a]

end A001590

/-! ## A001590.P10093826819353717548

`A214727(n)-A000073(n)-A000213(n)`
-/

namespace A001590.P10093826819353717548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214727 n - A000073 n - A000213 n

end

end A001590.P10093826819353717548

namespace A001590

/-- `A214727(n)-A000073(n)-A000213(n)` -/
def P10093826819353717548.Spec : Prop :=
  ∀ n, P10093826819353717548.a n = A001590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10093826819353717548.correct : P10093826819353717548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P10093826819353717548.a, A001590.P10373931554695472874.a] [A000073, A000073.P7141908421961241923.a, A000213, A000213.P15684087444544399495.a, A214727, A214727.P11946142167153470616.a]

end A001590

/-! ## A001590.P2936761663794159242

`A000213(n+1)+A081172(n)-A020992(n+1)`
-/

namespace A001590.P2936761663794159242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 (n + 1) + (A081172 n - A020992 (n + 1))

end

end A001590.P2936761663794159242

namespace A001590

/-- `A000213(n+1)+A081172(n)-A020992(n+1)` -/
def P2936761663794159242.Spec : Prop :=
  ∀ n, P2936761663794159242.a n = A001590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2936761663794159242.correct : P2936761663794159242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P2936761663794159242.a, A001590.P10373931554695472874.a] [A000213, A000213.P15684087444544399495.a, A020992, A020992.P12214307085020414331.a, A081172, A081172.P8597232712458185604.a]

end A001590

/-! ## A001590.P2353176135334979916

`A214825(n)-A047081(n)`
-/

namespace A001590.P2353176135334979916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214825 n - A047081 n

end

end A001590.P2353176135334979916

namespace A001590

/-- `A214825(n)-A047081(n)` -/
def P2353176135334979916.Spec : Prop :=
  ∀ n, P2353176135334979916.a n = A001590 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2353176135334979916.correct : P2353176135334979916.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001590] [A001590.P2353176135334979916.a, A001590.P10373931554695472874.a] [A047081, A047081.P11265777002277718936.a, A214825, A214825.P16612928525741229313.a]

end A001590

/-!
# A001591: Pentanacci numbers: a(n) = a(n-1) + a(n-2) + a(n-3) + a(n-4) + a(n-5), a(0)=a(1)=a(2)=a(3)=0, a(4)=1.

The programs for A001591, the canonical program `A001591.P1325393177825358437` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001591 has offset 0).

The definition of A001591 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-5)` (program `A001591.P1325393177825358437`, by `A001591.P1325393177825358437.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001591.P18108106366470125664

`ogf(x^4/(1-x-x^2-x^3-x^4-x^5))`
-/

namespace A001591.P18108106366470125664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1] [1, -1, -1, -1, -1, -1] n

end

end A001591.P18108106366470125664

namespace A001591

/-- `ogf(x^4/(1-x-x^2-x^3-x^4-x^5))` -/
def P18108106366470125664.Spec : Prop :=
  ∀ n, P18108106366470125664.a n = A001591 n

/-- Found by the tactic `generating_function`. -/
theorem P18108106366470125664.correct : P18108106366470125664.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001591, Nat.add_sub_cancel, A001591.P18108106366470125664.a, A001591.P1325393177825358437.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001591

/-! ## A001591.P17676866520493539938

`2*a(n-1)-a(n-6)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=1, a(5)=1`
-/

namespace A001591.P17676866520493539938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 1, 1] fun n a =>
  2 * a (n - 1) - a (n - 6)

end

end A001591.P17676866520493539938

namespace A001591

/-- `2*a(n-1)-a(n-6)` -/
def P17676866520493539938.Spec : Prop :=
  ∀ n, P17676866520493539938.a n = A001591 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17676866520493539938.correct : P17676866520493539938.Spec := by
  sequence_tactic Tactics.keepers_merged [A001591] [A001591.P17676866520493539938.a, A001591.P1325393177825358437.a] []

end A001591

/-! ## A001591.P1325393177825358437

`a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001591

/-- `a(n-1)+a(n-2)+a(n-3)+a(n-4)+a(n-5)` -/
def P1325393177825358437.Spec : Prop :=
  ∀ n, (P1325393177825358437.a n : ℤ) = A001591 n

theorem P1325393177825358437.correct : P1325393177825358437.Spec := by
  intro n
  simp only [A001591]

end A001591

/-! ## A001591.P15960080940444424470

`a(n-1)+a(n-1)-a(n-6)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=1, a(5)=1`
-/

namespace A001591.P15960080940444424470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 1, 1] fun n a =>
  a (n - 1) + a (n - 1) - a (n - 6)

end

end A001591.P15960080940444424470

namespace A001591

/-- `a(n-1)+a(n-1)-a(n-6)` -/
def P15960080940444424470.Spec : Prop :=
  ∀ n, P15960080940444424470.a n = A001591 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15960080940444424470.correct : P15960080940444424470.Spec := by
  sequence_tactic Tactics.keepers_merged [A001591] [A001591.P15960080940444424470.a, A001591.P1325393177825358437.a] []

end A001591

/-! ## A001591.P8417386163683577771

`Δ[A001949(n)]`
-/

namespace A001591.P8417386163683577771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001949 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001591.P8417386163683577771

namespace A001591

/-- `Δ[A001949(n)]` -/
def P8417386163683577771.Spec : Prop :=
  ∀ n, P8417386163683577771.a n = A001591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8417386163683577771.correct : P8417386163683577771.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001591] [A001591.P8417386163683577771.f1, A001591.P8417386163683577771.a, A001591.P1325393177825358437.a] [A001949, A001949.P1010122531761527976.a]

end A001591

/-! ## A001591.P15987016628520785395

`A124313(n+1)-a(n-1)` with `a(0)=0`
-/

namespace A001591.P15987016628520785395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A124313 (n + 1) - a (n - 1)

end

end A001591.P15987016628520785395

namespace A001591

/-- `A124313(n+1)-a(n-1)` -/
def P15987016628520785395.Spec : Prop :=
  ∀ n, P15987016628520785395.a n = A001591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15987016628520785395.correct : P15987016628520785395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001591] [A001591.P15987016628520785395.a, A001591.P1325393177825358437.a] [A124313, A124313.P5131011261270101779.a]

end A001591

/-! ## A001591.P13361343317565299622

`A001949(n+1)-A001949(n)`
-/

namespace A001591.P13361343317565299622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001949 (n + 1) - A001949 n

end

end A001591.P13361343317565299622

namespace A001591

/-- `A001949(n+1)-A001949(n)` -/
def P13361343317565299622.Spec : Prop :=
  ∀ n, P13361343317565299622.a n = A001591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13361343317565299622.correct : P13361343317565299622.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001591] [A001591.P13361343317565299622.a, A001591.P1325393177825358437.a] [A001949, A001949.P1010122531761527976.a]

end A001591

/-! ## A001591.P8156133825345461568

`A124312(n+1)-A251653(n)`
-/

namespace A001591.P8156133825345461568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124312 (n + 1) - A251653 n

end

end A001591.P8156133825345461568

namespace A001591

/-- `A124312(n+1)-A251653(n)` -/
def P8156133825345461568.Spec : Prop :=
  ∀ n, P8156133825345461568.a n = A001591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8156133825345461568.correct : P8156133825345461568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001591] [A001591.P8156133825345461568.a, A001591.P1325393177825358437.a] [A124312, A124312.P3761167919802581050.a, A251653, A251653.P2365230205881247787.a]

end A001591

/-! ## A001591.P1757371476704944841

`Δ[A000322(n)/4]`
-/

namespace A001591.P1757371476704944841
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000322 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001591.P1757371476704944841

namespace A001591

/-- `Δ[A000322(n)/4]` -/
def P1757371476704944841.Spec : Prop :=
  ∀ n, P1757371476704944841.a n = (A001591 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1757371476704944841.correct : P1757371476704944841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001591] [A001591.P1757371476704944841.f1, A001591.P1757371476704944841.a, A001591.P1325393177825358437.a] [A000322, A000322.P11799606258614685425.a]

end A001591

/-! ## A001591.P2556898754029756303

`A251653(n+3)-A124313(n+3)`
-/

namespace A001591.P2556898754029756303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251653 (n + 3) - A124313 (n + 3)

end

end A001591.P2556898754029756303

namespace A001591

/-- `A251653(n+3)-A124313(n+3)` -/
def P2556898754029756303.Spec : Prop :=
  ∀ n, P2556898754029756303.a n = A001591 n

end A001591

/-! ## A001591.P7312419578176128992

`Δ[A135493(n+1)-A023424(n)]/4`
-/

namespace A001591.P7312419578176128992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135493 (n + 1) - A023424 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 4

end

end A001591.P7312419578176128992

namespace A001591

/-- `Δ[A135493(n+1)-A023424(n)]/4` -/
def P7312419578176128992.Spec : Prop :=
  ∀ n, P7312419578176128992.a n = (A001591 n : ℚ)

end A001591

/-! ## A001591.P13451538878139881300

`A092921(A077169(n+1)+n)`
-/

namespace A001591.P13451538878139881300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092921 (A077169 (n + 1) + (n : ℤ)).toNat

end

end A001591.P13451538878139881300

namespace A001591

/-- `A092921(A077169(n+1)+n)` -/
def P13451538878139881300.Spec : Prop :=
  ∀ n, P13451538878139881300.a n = A001591 n

end A001591

/-!
# A001592: Hexanacci numbers: a(n+1) = a(n)+...+a(n-5) with a(0)=...=a(4)=0, a(5)=1.

The programs for A001592, the canonical program `A001592.P16428630272280428975` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001592 has offset 0).

The definition of A001592 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001592.P9861610982337959720

`ogf(x^5/(1-x-x^2-x^3-x^4-x^5-x^6))`
-/

namespace A001592.P9861610982337959720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 1] [1, -1, -1, -1, -1, -1, -1] n

end

end A001592.P9861610982337959720

namespace A001592

/-- `ogf(x^5/(1-x-x^2-x^3-x^4-x^5-x^6))` -/
def P9861610982337959720.Spec : Prop :=
  ∀ n, P9861610982337959720.a n = A001592 n

/-- Found by the tactic `generating_function`. -/
theorem P9861610982337959720.correct : P9861610982337959720.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001592, Nat.add_sub_cancel, A001592.P9861610982337959720.a, A001592.P16428630272280428975.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A001592

/-! ## A001592.P16428630272280428975

`2*a(n-1)-a(n-7)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=1, a(6)=1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001592

/-- `2*a(n-1)-a(n-7)` -/
def P16428630272280428975.Spec : Prop :=
  ∀ n, P16428630272280428975.a n = A001592 n

theorem P16428630272280428975.correct : P16428630272280428975.Spec := by
  intro n
  simp only [A001592]

end A001592

/-! ## A001592.P12097018973785069698

`∑[A251706(abs(1-n))]`
-/

namespace A001592.P12097018973785069698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251706 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001592.P12097018973785069698

namespace A001592

/-- `∑[A251706(abs(1-n))]` -/
def P12097018973785069698.Spec : Prop :=
  ∀ n, P12097018973785069698.a n = A001592 n

end A001592

/-! ## A001592.P4956139899921007537

`A251706(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A001592.P4956139899921007537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A251706 (n - 1) + a (n - 1)

end

end A001592.P4956139899921007537

namespace A001592

/-- `A251706(n-1)+a(n-1)` -/
def P4956139899921007537.Spec : Prop :=
  ∀ n, P4956139899921007537.a n = A001592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4956139899921007537.correct : P4956139899921007537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001592] [A001592.P4956139899921007537.a, A001592.P16428630272280428975.a] [A251706, A251706.P10800495160873675911.a]

end A001592

/-! ## A001592.P11517325145627756042

`A251709(n+1)-a(n-1)` with `a(0)=0`
-/

namespace A001592.P11517325145627756042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A251709 (n + 1) - a (n - 1)

end

end A001592.P11517325145627756042

namespace A001592

/-- `A251709(n+1)-a(n-1)` -/
def P11517325145627756042.Spec : Prop :=
  ∀ n, P11517325145627756042.a n = A001592 n

end A001592

/-! ## A001592.P15684730468610231965

`∑[A251706(n)]-A251706(n)`
-/

namespace A001592.P15684730468610231965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251706 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A251706 n

end

end A001592.P15684730468610231965

namespace A001592

/-- `∑[A251706(n)]-A251706(n)` -/
def P15684730468610231965.Spec : Prop :=
  ∀ n, P15684730468610231965.a n = A001592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15684730468610231965.correct : P15684730468610231965.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001592] [A001592.P15684730468610231965.f1, A001592.P15684730468610231965.a, A001592.P16428630272280428975.a] [A251706, A251706.P10800495160873675911.a]

end A001592

/-! ## A001592.P17692231679581425141

`A251706(n+1)-A251707(n)`
-/

namespace A001592.P17692231679581425141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251706 (n + 1) - A251707 n

end

end A001592.P17692231679581425141

namespace A001592

/-- `A251706(n+1)-A251707(n)` -/
def P17692231679581425141.Spec : Prop :=
  ∀ n, P17692231679581425141.a n = A001592 n

end A001592

/-! ## A001592.P15103935275723359371

`A251707(n+1)-A251708(n)`
-/

namespace A001592.P15103935275723359371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251707 (n + 1) - A251708 n

end

end A001592.P15103935275723359371

namespace A001592

/-- `A251707(n+1)-A251708(n)` -/
def P15103935275723359371.Spec : Prop :=
  ∀ n, P15103935275723359371.a n = A001592 n

end A001592

/-! ## A001592.P7217098420877588729

`A251708(n+1)-A251709(n)`
-/

namespace A001592.P7217098420877588729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251708 (n + 1) - A251709 n

end

end A001592.P7217098420877588729

namespace A001592

/-- `A251708(n+1)-A251709(n)` -/
def P7217098420877588729.Spec : Prop :=
  ∀ n, P7217098420877588729.a n = A001592 n

end A001592

/-! ## A001592.P9644009939789831428

`Δ[A000383(n)/5]`
-/

namespace A001592.P9644009939789831428
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000383 n : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001592.P9644009939789831428

namespace A001592

/-- `Δ[A000383(n)/5]` -/
def P9644009939789831428.Spec : Prop :=
  ∀ n, P9644009939789831428.a n = (A001592 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9644009939789831428.correct : P9644009939789831428.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001592] [A001592.P9644009939789831428.f1, A001592.P9644009939789831428.a, A001592.P16428630272280428975.a] [A000383, A000383.P12521024261298436559.f1, A000383.P12521024261298436559.a]

end A001592

/-! ## A001592.P9681418415441542870

`(A000383(n+1)-A000383(n))/5`
-/

namespace A001592.P9681418415441542870
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000383 (n + 1) - A000383 n : ℚ) / 5

end

end A001592.P9681418415441542870

namespace A001592

/-- `(A000383(n+1)-A000383(n))/5` -/
def P9681418415441542870.Spec : Prop :=
  ∀ n, P9681418415441542870.a n = (A001592 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9681418415441542870.correct : P9681418415441542870.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001592] [A001592.P9681418415441542870.a, A001592.P16428630272280428975.a] [A000383, A000383.P12521024261298436559.f1, A000383.P12521024261298436559.a]

end A001592

/-! ## A001592.P13635671537329151152

`Δ[A172316(n)-Δ[A172316(n)]]`
-/

namespace A001592.P13635671537329151152
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172316 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172316 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001592.P13635671537329151152

namespace A001592

/-- `Δ[A172316(n)-Δ[A172316(n)]]` -/
def P13635671537329151152.Spec : Prop :=
  ∀ n, P13635671537329151152.a n = A001592 n

end A001592

/-! ## A001592.P12861618253274168434

`Δ[A143662(n)]-A143662(n)`
-/

namespace A001592.P12861618253274168434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143662 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A143662 n

end

end A001592.P12861618253274168434

namespace A001592

/-- `Δ[A143662(n)]-A143662(n)` -/
def P12861618253274168434.Spec : Prop :=
  ∀ n, P12861618253274168434.a n = A001592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12861618253274168434.correct : P12861618253274168434.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001592] [A001592.P12861618253274168434.f1, A001592.P12861618253274168434.a, A001592.P16428630272280428975.a] [A143662, A143662.P5880569709313616368.a]

end A001592

/-! ## A001592.P5678076270435395897

`A143662(n+1)-2*A143662(n)`
-/

namespace A001592.P5678076270435395897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143662 (n + 1) - 2 * A143662 n

end

end A001592.P5678076270435395897

namespace A001592

/-- `A143662(n+1)-2*A143662(n)` -/
def P5678076270435395897.Spec : Prop :=
  ∀ n, P5678076270435395897.a n = A001592 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5678076270435395897.correct : P5678076270435395897.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001592] [A001592.P5678076270435395897.a, A001592.P16428630272280428975.a] [A143662, A143662.P5880569709313616368.a]

end A001592

/-! ## A001592.P5203686893976137449

`A092921(A077169(n)+Δ[n²])`
-/

namespace A001592.P5203686893976137449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092921 (A077169 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A001592.P5203686893976137449

namespace A001592

/-- `A092921(A077169(n)+Δ[n²])` -/
def P5203686893976137449.Spec : Prop :=
  ∀ n, P5203686893976137449.a n = A001592 n

end A001592

/-! ## A001592.P10812109020096552135

`A092921(A167499(n))%A000322(n)`
-/

namespace A001592.P10812109020096552135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A092921 (A167499 n).toNat) (A000322 n)

end

end A001592.P10812109020096552135

namespace A001592

/-- `A092921(A167499(n))%A000322(n)` -/
def P10812109020096552135.Spec : Prop :=
  ∀ n, P10812109020096552135.a n = A001592 n

end A001592

/-!
# A001593: a(n) = 5^n + n^5.

The programs for A001593, the canonical program `A001593.P12119498645374514372` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001593 has offset 0).

The definition of A001593 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5^n+n^5` (program `A001593.P12119498645374514372`, by `A001593.P12119498645374514372.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001593.P12119498645374514372

`5^n+n^5`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001593

/-- `5^n+n^5` -/
def P12119498645374514372.Spec : Prop :=
  ∀ n, (P12119498645374514372.a n : ℤ) = A001593 n

theorem P12119498645374514372.correct : P12119498645374514372.Spec := by
  intro n
  simp only [A001593]

end A001593

/-! ## A001593.P8668883307010812064

`ogf((1-5x+36x^2-84x^3-289x^4-135x^5-4x^6)/(1-11x+45x^2-95x^3+115x^4-81x^5+31x^6-5x^7))`
-/

namespace A001593.P8668883307010812064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 36, -84, -289, -135, -4] [1, -11, 45, -95, 115, -81, 31, -5] n

end

end A001593.P8668883307010812064

namespace A001593

/-- `ogf((1-5x+36x^2-84x^3-289x^4-135x^5-4x^6)/(1-11x+45x^2-95x^3+115x^4-81x^5+31x^6-5x^7))` -/
def P8668883307010812064.Spec : Prop :=
  ∀ n, P8668883307010812064.a n = A001593 n

/-- Found by the tactic `generating_function`. -/
theorem P8668883307010812064.correct : P8668883307010812064.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001593, Nat.add_sub_cancel, A001593.P8668883307010812064.a, A001593.P12119498645374514372.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A001593

/-! ## A001593.P1023607312973262818

`abs(5*n-A220511(n))`
-/

namespace A001593.P1023607312973262818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(5 * n : ℤ) - A220511 n|

end

end A001593.P1023607312973262818

namespace A001593

/-- `abs(5*n-A220511(n))` -/
def P1023607312973262818.Spec : Prop :=
  ∀ n, P1023607312973262818.a n = A001593 n

end A001593

/-! ## A001593.P10194022635509337355

`abs(A008587(n)-or(1, A000351(n)+n*(n²²+5)))`
-/

namespace A001593.P10194022635509337355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008587 n - Int.lor 1 (A000351 n + (n * ((n ^ 2) ^ 2 + 5) : ℤ))|

end

end A001593.P10194022635509337355

namespace A001593

/-- `abs(A008587(n)-or(1, A000351(n)+n*(n²²+5)))` -/
def P10194022635509337355.Spec : Prop :=
  ∀ n, P10194022635509337355.a n = A001593 n

end A001593

/-! ## A001593.P11602415256232977770

`A055652(eq[5, A002262(n)])`
-/

namespace A001593.P11602415256232977770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055652 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A001593.P11602415256232977770

namespace A001593

/-- `A055652(eq[5, A002262(n)])` -/
def P11602415256232977770.Spec : Prop :=
  ∀ n, P11602415256232977770.a n = A001593 n

end A001593

/-! ## A001593.P10594298694967095723

`A156354(A046691(n+3)+9)`
-/

namespace A001593.P10594298694967095723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156354 (A046691 (n + 3) + 9).toNat

end

end A001593.P10594298694967095723

namespace A001593

/-- `A156354(A046691(n+3)+9)` -/
def P10594298694967095723.Spec : Prop :=
  ∀ n, P10594298694967095723.a n = A001593 n

end A001593

/-!
# A001594: a(n) = 6^n + n^6.

The programs for A001594, the canonical program `A001594.P13689490672904814705` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001594 has offset 0).

The definition of A001594 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6^n+n^6` (program `A001594.P13689490672904814705`, by `A001594.P13689490672904814705.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001594.P13689490672904814705

`6^n+n^6`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001594

/-- `6^n+n^6` -/
def P13689490672904814705.Spec : Prop :=
  ∀ n, (P13689490672904814705.a n : ℤ) = A001594 n

theorem P13689490672904814705.correct : P13689490672904814705.Spec := by
  intro n
  simp only [A001594]

end A001594

/-! ## A001594.P5103308326538377363

`A156354(eq[6, A002262(n)])`
-/

namespace A001594.P5103308326538377363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156354 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A001594.P5103308326538377363

namespace A001594

/-- `A156354(eq[6, A002262(n)])` -/
def P5103308326538377363.Spec : Prop :=
  ∀ n, P5103308326538377363.a n = A001594 n

end A001594

/-!
# A001595: a(n) = a(n-1) + a(n-2) + 1, with a(0) = a(1) = 1.

The programs for A001595, the canonical program `A001595.P7415644279485961533` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001595 has offset 0).

The definition of A001595 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+1` (program `A001595.P7415644279485961533`, by `A001595.P7415644279485961533.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001595.P7415644279485961533

`a(n-1)+a(n-2)+1` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001595

/-- `a(n-1)+a(n-2)+1` -/
def P7415644279485961533.Spec : Prop :=
  ∀ n, (P7415644279485961533.a n : ℤ) = A001595 n

theorem P7415644279485961533.correct : P7415644279485961533.Spec := by
  intro n
  simp only [A001595]

end A001595

/-! ## A001595.P67193502558909160

`2*a(n-1)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A001595.P67193502558909160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A001595.P67193502558909160

namespace A001595

/-- `2*a(n-1)-a(n-3)` -/
def P67193502558909160.Spec : Prop :=
  ∀ n, P67193502558909160.a n = A001595 n

/-- Found by the tactic `keepers_merged`. -/
theorem P67193502558909160.correct : P67193502558909160.Spec := by
  sequence_tactic Tactics.keepers_merged [A001595] [A001595.P67193502558909160.a, A001595.P7415644279485961533.a] []

end A001595

/-! ## A001595.P4365852419047224491

`A006355(n+2)-1`
-/

namespace A001595.P4365852419047224491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (n + 2) - 1

end

end A001595.P4365852419047224491

namespace A001595

/-- `A006355(n+2)-1` -/
def P4365852419047224491.Spec : Prop :=
  ∀ n, P4365852419047224491.a n = A001595 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4365852419047224491.correct : P4365852419047224491.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001595] [A001595.P4365852419047224491.a, A001595.P7415644279485961533.a] [A006355, A006355.P1385237304681338080.a]

end A001595

/-! ## A001595.P2031344040464974023

`2*A000045(n+1)-1`
-/

namespace A001595.P2031344040464974023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n + 1) - 1

end

end A001595.P2031344040464974023

namespace A001595

/-- `2*A000045(n+1)-1` -/
def P2031344040464974023.Spec : Prop :=
  ∀ n, P2031344040464974023.a n = A001595 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2031344040464974023.correct : P2031344040464974023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001595] [A001595.P2031344040464974023.a, A001595.P7415644279485961533.a] [A000045, A000045.P11838749114346432762.a]

end A001595

/-! ## A001595.P1094217138603483068

`A000071(n+3)-A000045(n)`
-/

namespace A001595.P1094217138603483068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 3) - A000045 n

end

end A001595.P1094217138603483068

namespace A001595

/-- `A000071(n+3)-A000045(n)` -/
def P1094217138603483068.Spec : Prop :=
  ∀ n, P1094217138603483068.a n = A001595 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1094217138603483068.correct : P1094217138603483068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001595] [A001595.P1094217138603483068.a, A001595.P7415644279485961533.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a]

end A001595

/-! ## A001595.P12771417027082916115

`ogf((1-x+x^2)/(1-2x+x^3))`
-/

namespace A001595.P12771417027082916115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -2, 0, 1] n

end

end A001595.P12771417027082916115

namespace A001595

/-- `ogf((1-x+x^2)/(1-2x+x^3))` -/
def P12771417027082916115.Spec : Prop :=
  ∀ n, P12771417027082916115.a n = A001595 n

/-- Found by the tactic `generating_function`. -/
theorem P12771417027082916115.correct : P12771417027082916115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001595, Nat.add_sub_cancel, A001595.P12771417027082916115.a, A001595.P7415644279485961533.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001595

/-! ## A001595.P13680338205021020729

`ceil(ϕ*a(n-1))` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A001595.P13680338205021020729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  ⌈Real.goldenRatio * (a (n - 1) : ℝ)⌉

end

end A001595.P13680338205021020729

namespace A001595

/-- `ceil(ϕ*a(n-1))` -/
def P13680338205021020729.Spec : Prop :=
  ∀ n, P13680338205021020729.a n = A001595 n

end A001595

/-! ## A001595.P2810700743562650190

`1+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A001595.P2810700743562650190
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  1 + a (n - 1) + a (n - 2)

end

end A001595.P2810700743562650190

namespace A001595

/-- `1+a(n-1)+a(n-2)` -/
def P2810700743562650190.Spec : Prop :=
  ∀ n, (P2810700743562650190.a n : ℤ) = A001595 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2810700743562650190.correct : P2810700743562650190.Spec := by
  intro n
  simp only [A001595, Nat.add_sub_cancel, A001595.P2810700743562650190.a, A001595.P7415644279485961533.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001595

/-! ## A001595.P13084856017901111058

`lcm(2, a(n-1))-a(n-3)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A001595.P13084856017901111058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  (Int.lcm 2 (a (n - 1)) : ℤ) - a (n - 3)

end

end A001595.P13084856017901111058

namespace A001595

/-- `lcm(2, a(n-1))-a(n-3)` -/
def P13084856017901111058.Spec : Prop :=
  ∀ n, P13084856017901111058.a n = A001595 n

end A001595

/-! ## A001595.P13265358295205666794

`a(n-1)-xor(-1, a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A001595.P13265358295205666794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - Int.xor (-1) (a (n - 2))

end

end A001595.P13265358295205666794

namespace A001595

/-- `a(n-1)-xor(-1, a(n-2))` -/
def P13265358295205666794.Spec : Prop :=
  ∀ n, P13265358295205666794.a n = A001595 n

end A001595

/-! ## A001595.P7713595534974390535

`2-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A001595.P7713595534974390535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 - (1 - a (n - 1) - a (n - 2))

end

end A001595.P7713595534974390535

namespace A001595

/-- `2-floor(1-a(n-1)-a(n-2))` -/
def P7713595534974390535.Spec : Prop :=
  ∀ n, P7713595534974390535.a n = A001595 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7713595534974390535.correct : P7713595534974390535.Spec := by
  sequence_tactic Tactics.keepers_merged [A001595] [A001595.P7713595534974390535.a, A001595.P7415644279485961533.a] []

end A001595

/-! ## A001595.P2044568089347155265

`n-∑[a(n-1)-(1-a(n-2))]` with `a(0)=-1, a(1)=1`
-/

namespace A001595.P2044568089347155265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 1] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001595.P2044568089347155265

namespace A001595

/-- `n-∑[a(n-1)-(1-a(n-2))]` -/
def P2044568089347155265.Spec : Prop :=
  ∀ n, P2044568089347155265.a n = A001595 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2044568089347155265.correct : P2044568089347155265.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001595] [A001595.P2044568089347155265.f1, A001595.P2044568089347155265.a, A001595.P7415644279485961533.a] []

end A001595

/-! ## A001595.P17587907262394785584

`4/2-(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A001595.P17587907262394785584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (4 : ℚ) / 2 - (1 - a (n - 1) - a (n - 2))

end

end A001595.P17587907262394785584

namespace A001595

/-- `4/2-(1-a(n-1)-a(n-2))` -/
def P17587907262394785584.Spec : Prop :=
  ∀ n, P17587907262394785584.a n = (A001595 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P17587907262394785584.correct : P17587907262394785584.Spec := by
  sequence_tactic Tactics.keepers_merged [A001595] [A001595.P17587907262394785584.a, A001595.P7415644279485961533.a] []

end A001595

/-! ## A001595.P12943522010300540112

`2-((1-a(n-1))%a(n-1)-a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A001595.P12943522010300540112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 - (Int.tmod (1 - a (n - 1)) (a (n - 1)) - a (n - 2))

end

end A001595.P12943522010300540112

namespace A001595

/-- `2-((1-a(n-1))%a(n-1)-a(n-2))` -/
def P12943522010300540112.Spec : Prop :=
  ∀ n, P12943522010300540112.a n = A001595 n

end A001595

/-! ## A001595.P7228328462019661013

`∑[A006355(n)]`
-/

namespace A001595.P7228328462019661013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001595.P7228328462019661013

namespace A001595

/-- `∑[A006355(n)]` -/
def P7228328462019661013.Spec : Prop :=
  ∀ n, P7228328462019661013.a n = A001595 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7228328462019661013.correct : P7228328462019661013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001595] [A001595.P7228328462019661013.f1, A001595.P7228328462019661013.a, A001595.P7415644279485961533.a] [A006355, A006355.P1385237304681338080.a]

end A001595

/-! ## A001595.P14764530619682685074

`or(1, A154327(n))`
-/

namespace A001595.P14764530619682685074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A154327 n)

end

end A001595.P14764530619682685074

namespace A001595

/-- `or(1, A154327(n))` -/
def P14764530619682685074.Spec : Prop :=
  ∀ n, P14764530619682685074.a n = A001595 n

end A001595

/-! ## A001595.P16902679753895422242

`or(1, A253197(n))`
-/

namespace A001595.P16902679753895422242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A253197 n)

end

end A001595.P16902679753895422242

namespace A001595

/-- `or(1, A253197(n))` -/
def P16902679753895422242.Spec : Prop :=
  ∀ n, P16902679753895422242.a n = A001595 n

end A001595

/-! ## A001595.P14062977626143040235

`abs(A128587(n+3))`
-/

namespace A001595.P14062977626143040235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A128587 (n + 3)|

end

end A001595.P14062977626143040235

namespace A001595

/-- `abs(A128587(n+3))` -/
def P14062977626143040235.Spec : Prop :=
  ∀ n, P14062977626143040235.a n = A001595 n

end A001595

/-! ## A001595.P13331311283971723509

`∑[A118658(n)]-1`
-/

namespace A001595.P13331311283971723509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A001595.P13331311283971723509

namespace A001595

/-- `∑[A118658(n)]-1` -/
def P13331311283971723509.Spec : Prop :=
  ∀ n, P13331311283971723509.a n = A001595 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13331311283971723509.correct : P13331311283971723509.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001595] [A001595.P13331311283971723509.f1, A001595.P13331311283971723509.a, A001595.P7415644279485961533.a] [A118658, A118658.P8652943087803871292.a]

end A001595

/-! ## A001595.P3148108902215303274

`A019274(n+1)+1`
-/

namespace A001595.P3148108902215303274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019274 (n + 1) + 1

end

end A001595.P3148108902215303274

namespace A001595

/-- `A019274(n+1)+1` -/
def P3148108902215303274.Spec : Prop :=
  ∀ n, P3148108902215303274.a n = A001595 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3148108902215303274.correct : P3148108902215303274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001595] [A001595.P3148108902215303274.a, A001595.P7415644279485961533.a] [A019274, A019274.P14139806031149399444.a]

end A001595

/-!
# A001596: a(n) = 7^n + n^7.

The programs for A001596, the canonical program `A001596.P7032906907282641208` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001596 has offset 0).

The definition of A001596 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7^n+n^7` (program `A001596.P7032906907282641208`, by `A001596.P7032906907282641208.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001596.P7032906907282641208

`7^n+n^7`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001596

/-- `7^n+n^7` -/
def P7032906907282641208.Spec : Prop :=
  ∀ n, (P7032906907282641208.a n : ℤ) = A001596 n

theorem P7032906907282641208.correct : P7032906907282641208.Spec := by
  intro n
  simp only [A001596]

end A001596

/-! ## A001596.P14540805256297729662

`abs(A008589(n)-A220528(n))`
-/

namespace A001596.P14540805256297729662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008589 n - A220528 n|

end

end A001596.P14540805256297729662

namespace A001596

/-- `abs(A008589(n)-A220528(n))` -/
def P14540805256297729662.Spec : Prop :=
  ∀ n, P14540805256297729662.a n = A001596 n

end A001596

/-! ## A001596.P11503650532273212145

`A156354(eq[7, A002262(n)])`
-/

namespace A001596.P11503650532273212145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156354 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A001596.P11503650532273212145

namespace A001596

/-- `A156354(eq[7, A002262(n)])` -/
def P11503650532273212145.Spec : Prop :=
  ∀ n, P11503650532273212145.a n = A001596 n

end A001596

/-! ## A001596.P17137758894802613849

`A055652(A000096(n+6)+8)`
-/

namespace A001596.P17137758894802613849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055652 (A000096 (n + 6) + 8).toNat

end

end A001596.P17137758894802613849

namespace A001596

/-- `A055652(A000096(n+6)+8)` -/
def P17137758894802613849.Spec : Prop :=
  ∀ n, P17137758894802613849.a n = A001596 n

end A001596

/-!
# A001597: Perfect powers: m^k where m > 0 and k >= 2.

The programs for A001597, there is no canonical definition to state claims against.
-/

/-! ## A001597.P11392793481467087118

`∑[A076412(n)]`
-/

namespace A001597.P11392793481467087118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001597.P11392793481467087118

/-! ## A001597.P7085105392549164172

`abs(A157985(1+n))`
-/

namespace A001597.P7085105392549164172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A157985 (1 + n)|

end

end A001597.P7085105392549164172

/-! ## A001597.P15206875150773080684

`sqrt(A340588(1+n))`
-/

namespace A001597.P15206875150773080684
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A340588 (1 + n) : ℝ)

end

end A001597.P15206875150773080684

/-! ## A001597.P96753736262024104

`root(A157985(n+1)², 2)`
-/

namespace A001597.P96753736262024104
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A157985 (n + 1) ^ 2 : ℝ) ^ (1 / (2 : ℝ))

end

end A001597.P96753736262024104

/-! ## A001597.P13598531738202844212

`A340588(n+1)^(1/2)`
-/

namespace A001597.P13598531738202844212
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A340588 (n + 1) : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A001597.P13598531738202844212

/-! ## A001597.P17343960662227313990

`A053289(n)+a(n-1)` with `a(0)=1`
-/

namespace A001597.P17343960662227313990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053289 n + a (n - 1)

end

end A001597.P17343960662227313990

/-! ## A001597.P9730524612986993408

`∪[(n+1)², A070265(n+1)]`
-/

namespace A001597.P9730524612986993408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070265 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001597.P9730524612986993408

/-! ## A001597.P16045915509969663739

`∪[(n+1)², A076467(n+1)]`
-/

namespace A001597.P16045915509969663739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001597.P16045915509969663739

/-! ## A001597.P8694068602204022087

`∪[(n+1)², A097054(n+1)]`
-/

namespace A001597.P8694068602204022087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097054 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001597.P8694068602204022087

/-! ## A001597.P10735999165246835143

`gcd(A000038(n), A157985(n+1))`
-/

namespace A001597.P10735999165246835143
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A157985 (n + 1))

end

end A001597.P10735999165246835143

/-! ## A001597.P11381360358889472496

`lcm(A020985(n), A157985(n+1))`
-/

namespace A001597.P11381360358889472496
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A157985 (n + 1))

end

end A001597.P11381360358889472496

/-! ## A001597.P7785164512709001925

`A075146(n+1)+A000040(n+1)`
-/

namespace A001597.P7785164512709001925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075146 (n + 1) + A000040 (n + 1)

end

end A001597.P7785164512709001925

/-! ## A001597.P14416437036943774519

`A377043(n+1)+A000961(n+1)`
-/

namespace A001597.P14416437036943774519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377043 (n + 1) + A000961 (n + 1)

end

end A001597.P14416437036943774519

/-! ## A001597.P2451185701625375566

`A377044(n+1)+A246655(n+1)`
-/

namespace A001597.P2451185701625375566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377044 (n + 1) + A246655 (n + 1)

end

end A001597.P2451185701625375566

/-! ## A001597.P11826484653715628060

`A076405(n+1)/A025478(n+1)`
-/

namespace A001597.P11826484653715628060
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076405 (n + 1) : ℚ) / (A025478 (n + 1) : ℚ)

end

end A001597.P11826484653715628060

/-! ## A001597.P5223791012068196566

`A025478(n+1)^A025479(n+1)`
-/

namespace A001597.P5223791012068196566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025478 (n + 1) : ℚ) ^ (A025479 (n + 1) : ℤ)

end

end A001597.P5223791012068196566

/-! ## A001597.P3175011554293506443

`∪[A076467(n+1), A030140(n+1)]`
-/

namespace A001597.P3175011554293506443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001597.P3175011554293506443

/-! ## A001597.P13669016685350321885

`∪[A075090(n+1), A075109(n+1)]`
-/

namespace A001597.P13669016685350321885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075109 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001597.P13669016685350321885

/-! ## A001597.P15499402836662777190

`∪[A025475(n+1), A131605(n+1)]`
-/

namespace A001597.P15499402836662777190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131605 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001597.P15499402836662777190

/-! ## A001597.P12464078323304560039

`∪[A076467(n+1), A093771(n+1)]`
-/

namespace A001597.P12464078323304560039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093771 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001597.P12464078323304560039

/-!
# A001598: Number of terms in {b(1)..b(n)} relatively prime to b(n), where b(n) = A001597(n).

The programs for A001598, there is no canonical definition to state claims against.
-/

/-! ## A001598.P17247137426221741695

`gcd((n+1)!, A304574(A001597(n+1)))`
-/

namespace A001598.P17247137426221741695
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.factorial (n + 1) : ℤ) (A304574 (A001597 (n + 1)).toNat)

end

end A001598.P17247137426221741695

/-!
# A001599: Harmonic or Ore numbers: numbers k such that the harmonic mean of the divisors of k is an integer.

The programs for A001599, there is no canonical definition to state claims against.
-/

/-! ## A001599.P18244952127019776947

`∪[A090945(n+1), A325021(n+1)]`
-/

namespace A001599.P18244952127019776947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325021 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001599.P18244952127019776947

/-! ## A001599.P1066771659304270981

`∪[A090945(n+1), A325023(n+1)]`
-/

namespace A001599.P1066771659304270981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325023 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001599.P1066771659304270981

/-! ## A001599.P8480089514876631329

`∪[A090945(n+1), A325025(n+1)]`
-/

namespace A001599.P8480089514876631329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001599.P8480089514876631329

/-! ## A001599.P14523120465877313469

`∪[A140798(n+1), A325025(n+1)]`
-/

namespace A001599.P14523120465877313469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140798 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325025 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001599.P14523120465877313469

/-! ## A001599.P8940816728387388328

`∪[A074247(n+1), A090945(n+1)]`
-/

namespace A001599.P8940816728387388328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074247 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001599.P8940816728387388328

/-! ## A001599.P863003994106428200

`∪[A325021(n+1), A325022(n+1)]`
-/

namespace A001599.P863003994106428200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325021 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001599.P863003994106428200

/-! ## A001599.P16814861135321111910

`∪[A035527(n+1), A090945(n+1)]`
-/

namespace A001599.P16814861135321111910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035527 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001599.P16814861135321111910

/-! ## A001599.P15038194775881376050

`∪[A007340(n+1), A046999(n+1)]`
-/

namespace A001599.P15038194775881376050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007340 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046999 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001599.P15038194775881376050

/-! ## A001599.P5631323761010824476

`∩[A349476(n+1), A388268(n+1)]`
-/

namespace A001599.P5631323761010824476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349476 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388268 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A001599.P5631323761010824476

/-! ## A001599.P3871104347568145575

`A153789(n)+a(n-1)` with `a(0)=1`
-/

namespace A001599.P3871104347568145575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A153789 n + a (n - 1)

end

end A001599.P3871104347568145575

