import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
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
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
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
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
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
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A091100: Number of Gaussian primes whose norm is less than 10^n.

The programs for A091100, there is no canonical definition to state claims against.
-/

/-! ## A091100.P2999360929117027078

`4*(A091102(n+1)+A091098(n+1))`
-/

namespace A091100.P2999360929117027078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A091102 (n + 1) + A091098 (n + 1))

end

end A091100.P2999360929117027078

/-!
# A091101: Number of first-quadrant Gaussian primes whose norm is less than 10^n.

The programs for A091101, there is no canonical definition to state claims against.
-/

/-! ## A091101.P2791517549077069187

`2*A091102(n+1)-1`
-/

namespace A091101.P2791517549077069187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A091102 (n + 1) - 1

end

end A091101.P2791517549077069187

/-! ## A091101.P13837428253146735519

`A008683(A002148(n))+2*A091102(n+1)`
-/

namespace A091101.P13837428253146735519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A002148 n).toNat + 2 * A091102 (n + 1)

end

end A091101.P13837428253146735519

/-! ## A091101.P15944870952434113864

`A008683(A057673(n))+2*A091102(n+1)`
-/

namespace A091101.P15944870952434113864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A057673 n).toNat + 2 * A091102 (n + 1)

end

end A091101.P15944870952434113864

/-! ## A091101.P11558663895717380685

`A008683(A120115(n+1))+2*A091102(n+1)`
-/

namespace A091101.P11558663895717380685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A120115 (n + 1)).toNat + 2 * A091102 (n + 1)

end

end A091101.P11558663895717380685

/-!
# A091102: Number of first half-quadrant Gaussian primes whose norm is less than 10^n.

The programs for A091102, there is no canonical definition to state claims against.
-/

/-! ## A091102.P16125629116199165580

`ceil(A091101(n+1)/2)`
-/

namespace A091102.P16125629116199165580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A091101 (n + 1) : ℚ) / 2⌉

end

end A091102.P16125629116199165580

/-! ## A091102.P11600223801851583669

`(A091101(A080197(n+1))+1)/2`
-/

namespace A091102.P11600223801851583669
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091101 (A080197 (n + 1)).toNat + 1 : ℚ) / 2

end

end A091102.P11600223801851583669

/-! ## A091102.P12095349728474316996

`round(A091101(n+1)/A076303(n+1))`
-/

namespace A091102.P12095349728474316996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A091101 (n + 1) : ℚ) / (A076303 (n + 1) : ℚ))

end

end A091102.P12095349728474316996

/-! ## A091102.P10035926288059635116

`A091100(n+1)/4-A091098(n+1)`
-/

namespace A091102.P10035926288059635116
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091100 (n + 1) : ℚ) / 4 - (A091098 (n + 1) : ℚ)

end

end A091102.P10035926288059635116

/-!
# A091103: Expansion of (1-3*x+12*x^2)/((1-3*x)*(1+3*x)).

The programs for A091103, the canonical program `A091103.P5619292512230306655` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091103 has offset 0).

The definition of A091103 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x+12x^2)/(1-9x^2))` (program `A091103.P5619292512230306655`, by `A091103.P5619292512230306655.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091103.P5619292512230306655

`ogf((1-3x+12x^2)/(1-9x^2))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091103

/-- `ogf((1-3x+12x^2)/(1-9x^2))` -/
def P5619292512230306655.Spec : Prop :=
  ∀ n, P5619292512230306655.a n = A091103 n

theorem P5619292512230306655.correct : P5619292512230306655.Spec := by
  intro n
  simp only [A091103]

end A091103

/-! ## A091103.P7163223539905576285

`9*a(n-2)` with `a(0)=1, a(1)=-3, a(2)=21`
-/

namespace A091103.P7163223539905576285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -3, 21] fun n a =>
  9 * a (n - 2)

end

end A091103.P7163223539905576285

namespace A091103

/-- `9*a(n-2)` -/
def P7163223539905576285.Spec : Prop :=
  ∀ n, P7163223539905576285.a n = A091103 n

/-- Found by the tactic `generating_function`. -/
theorem P7163223539905576285.correct : P7163223539905576285.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091103, Nat.add_sub_cancel, A091103.P7163223539905576285.a, A091103.P5619292512230306655.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091103

/-! ## A091103.P7702755224885223867

`2*A133494(n)-A084244(n)`
-/

namespace A091103.P7702755224885223867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A133494 n - A084244 n

end

end A091103.P7702755224885223867

namespace A091103

/-- `2*A133494(n)-A084244(n)` -/
def P7702755224885223867.Spec : Prop :=
  ∀ n, P7702755224885223867.a n = A091103 n

end A091103

/-! ## A091103.P5006980776568386923

`lcm(2, A025192(n))-A084244(n)`
-/

namespace A091103.P5006980776568386923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A025192 n) : ℤ) - A084244 n

end

end A091103.P5006980776568386923

namespace A091103

/-- `lcm(2, A025192(n))-A084244(n)` -/
def P5006980776568386923.Spec : Prop :=
  ∀ n, P5006980776568386923.a n = A091103 n

end A091103

/-! ## A091103.P13489523619701192292

`A025192(A000007(n)+n)-A084244(n)`
-/

namespace A091103.P13489523619701192292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 (A000007 n + (n : ℤ)).toNat - A084244 n

end

end A091103.P13489523619701192292

namespace A091103

/-- `A025192(A000007(n)+n)-A084244(n)` -/
def P13489523619701192292.Spec : Prop :=
  ∀ n, P13489523619701192292.a n = A091103 n

end A091103

/-! ## A091103.P7489238855635164563

`A000007(n)-(A084244(n)-A025192(n))`
-/

namespace A091103.P7489238855635164563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - (A084244 n - A025192 n)

end

end A091103.P7489238855635164563

namespace A091103

/-- `A000007(n)-(A084244(n)-A025192(n))` -/
def P7489238855635164563.Spec : Prop :=
  ∀ n, P7489238855635164563.a n = A091103 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7489238855635164563.correct : P7489238855635164563.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091103] [A091103.P7489238855635164563.a, A091103.P5619292512230306655.a] [A000007, A000007.P6599383543502402472.a, A025192, A025192.P8781029619259186440.a, A084244, A084244.P18278010967446381286.a]

end A091103

/-! ## A091103.P6759098161585711455

`or(A025192(n)-A084244(n), A010054(n))`
-/

namespace A091103.P6759098161585711455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A025192 n - A084244 n) (A010054 n)

end

end A091103.P6759098161585711455

namespace A091103

/-- `or(A025192(n)-A084244(n), A010054(n))` -/
def P6759098161585711455.Spec : Prop :=
  ∀ n, P6759098161585711455.a n = A091103 n

end A091103

/-! ## A091103.P17361384141688079278

`A000038(n)/2+A025192(n)-A084244(n)`
-/

namespace A091103.P17361384141688079278
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000038 n : ℚ) / 2 + (A025192 n - A084244 n : ℚ)

end

end A091103.P17361384141688079278

namespace A091103

/-- `A000038(n)/2+A025192(n)-A084244(n)` -/
def P17361384141688079278.Spec : Prop :=
  ∀ n, P17361384141688079278.a n = (A091103 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17361384141688079278.correct : P17361384141688079278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091103] [A091103.P17361384141688079278.a, A091103.P5619292512230306655.a] [A000038, A000038.P13734959004655594922.a, A025192, A025192.P8781029619259186440.a, A084244, A084244.P18278010967446381286.a, A000007, A000007.P6599383543502402472.a]

end A091103

/-!
# A091104: Expansion of (1-4x+24x^2)/((1-4x)(1+4x)).

The programs for A091104, the canonical program `A091104.P6906783936717127644` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091104 has offset 0).

The definition of A091104 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-4x+24x^2)/(1-16x^2))` (program `A091104.P6906783936717127644`, by `A091104.P6906783936717127644.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091104.P6906783936717127644

`ogf((1-4x+24x^2)/(1-16x^2))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091104

/-- `ogf((1-4x+24x^2)/(1-16x^2))` -/
def P6906783936717127644.Spec : Prop :=
  ∀ n, P6906783936717127644.a n = A091104 n

theorem P6906783936717127644.correct : P6906783936717127644.Spec := by
  intro n
  simp only [A091104]

end A091104

/-! ## A091104.P9235465412343762975

`A270126(n)-4*a(n-1)` with `a(0)=1, a(1)=-4`
-/

namespace A091104.P9235465412343762975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -4] fun n a =>
  A270126 n - 4 * a (n - 1)

end

end A091104.P9235465412343762975

namespace A091104

/-- `A270126(n)-4*a(n-1)` -/
def P9235465412343762975.Spec : Prop :=
  ∀ n, P9235465412343762975.a n = A091104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9235465412343762975.correct : P9235465412343762975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091104] [A091104.P9235465412343762975.a, A091104.P6906783936717127644.a] [A270126, A270126.P8526550611280219074.a]

end A091104

/-! ## A091104.P11514101184236214329

`Δ[A103424(n)]*A104721(n)`
-/

namespace A091104.P11514101184236214329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103424 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A104721 n

end

end A091104.P11514101184236214329

namespace A091104

/-- `Δ[A103424(n)]*A104721(n)` -/
def P11514101184236214329.Spec : Prop :=
  ∀ n, P11514101184236214329.a n = A091104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11514101184236214329.correct : P11514101184236214329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091104] [A091104.P11514101184236214329.f1, A091104.P11514101184236214329.a, A091104.P6906783936717127644.a] [A103424, A103424.P6710536826264513291.a, A104721, A104721.P3537255949525271532.a]

end A091104

/-! ## A091104.P978748769557164139

`A009117(n)*A059855(n+1)`
-/

namespace A091104.P978748769557164139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009117 n * A059855 (n + 1)

end

end A091104.P978748769557164139

namespace A091104

/-- `A009117(n)*A059855(n+1)` -/
def P978748769557164139.Spec : Prop :=
  ∀ n, P978748769557164139.a n = A091104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P978748769557164139.correct : P978748769557164139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091104] [A091104.P978748769557164139.a, A091104.P6906783936717127644.a] [A009117, A009117.P9076829232289267854.a, A059855, A059855.P15229479228477844526.a, A081294, A081294.P14054507065107062197.a]

end A091104

/-! ## A091104.P4719034467613631603

`A007051(n)%6*A009117(n)`
-/

namespace A091104.P4719034467613631603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007051 n) 6 * A009117 n

end

end A091104.P4719034467613631603

namespace A091104

/-- `A007051(n)%6*A009117(n)` -/
def P4719034467613631603.Spec : Prop :=
  ∀ n, P4719034467613631603.a n = A091104 n

end A091104

/-! ## A091104.P16445126513860954213

`Δ[A103424(n)]*Δ[A136326(n)]`
-/

namespace A091104.P16445126513860954213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103424 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136326 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (f2 (n + 1) - f2 n)

end

end A091104.P16445126513860954213

namespace A091104

/-- `Δ[A103424(n)]*Δ[A136326(n)]` -/
def P16445126513860954213.Spec : Prop :=
  ∀ n, P16445126513860954213.a n = A091104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16445126513860954213.correct : P16445126513860954213.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091104] [A091104.P16445126513860954213.f1, A091104.P16445126513860954213.f2, A091104.P16445126513860954213.a, A091104.P6906783936717127644.a] [A103424, A103424.P6710536826264513291.a, A136326, A136326.P9140108419249409803.a]

end A091104

/-!
# A091105: Expansion of (1-5x+40x^2)/((1-5x)(1+5x)).

The programs for A091105, the canonical program `A091105.P14754563747204023324` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091105 has offset 0).

The definition of A091105 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-5x+40x^2)/(1-25x^2))` (program `A091105.P14754563747204023324`, by `A091105.P14754563747204023324.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091105.P14754563747204023324

`ogf((1-5x+40x^2)/(1-25x^2))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091105

/-- `ogf((1-5x+40x^2)/(1-25x^2))` -/
def P14754563747204023324.Spec : Prop :=
  ∀ n, P14754563747204023324.a n = A091105 n

theorem P14754563747204023324.correct : P14754563747204023324.Spec := by
  intro n
  simp only [A091105]

end A091105

/-! ## A091105.P14151829385373601647

`25*a(n-2)` with `a(0)=1, a(1)=-5, a(2)=65`
-/

namespace A091105.P14151829385373601647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -5, 65] fun n a =>
  25 * a (n - 2)

end

end A091105.P14151829385373601647

namespace A091105

/-- `25*a(n-2)` -/
def P14151829385373601647.Spec : Prop :=
  ∀ n, P14151829385373601647.a n = A091105 n

/-- Found by the tactic `generating_function`. -/
theorem P14151829385373601647.correct : P14151829385373601647.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091105, Nat.add_sub_cancel, A091105.P14151829385373601647.a, A091105.P14754563747204023324.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A091105

/-!
# A091106: a(0)=a(1)=-1. For n>1: a(n)=Sum(i!i^2 Stirling2[n-1,i],i=2,..,n-1).

The programs for A091106, there is no canonical definition to state claims against.
-/

/-! ## A091106.P14426616600883323667

`1/2*(A069321(n)-A000670(n))-1`
-/

namespace A091106.P14426616600883323667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A069321 n - A000670 n : ℚ) - 1

end

end A091106.P14426616600883323667

/-! ## A091106.P11184827110420024909

`A052876(n)/2-1`
-/

namespace A091106.P11184827110420024909
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052876 n : ℚ) / 2 - 1

end

end A091106.P11184827110420024909

/-! ## A091106.P13433583999229756995

`A083411(A028310(n))-1`
-/

namespace A091106.P13433583999229756995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083411 (A028310 n).toNat - 1

end

end A091106.P13433583999229756995

/-! ## A091106.P14697475271242872127

`A256893(A133263(n))-1`
-/

namespace A091106.P14697475271242872127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256893 (A133263 n).toNat - 1

end

end A091106.P14697475271242872127

/-! ## A091106.P16490914834350330971

`A083411(A123108(2*n))-1`
-/

namespace A091106.P16490914834350330971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083411 (A123108 (2 * n)).toNat - 1

end

end A091106.P16490914834350330971

/-! ## A091106.P13207204815380021339

`A083411(A000007(n)+n)-1`
-/

namespace A091106.P13207204815380021339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083411 (A000007 n + (n : ℤ)).toNat - 1

end

end A091106.P13207204815380021339

/-! ## A091106.P12923108123595045929

`(A005649(n)-A000629(n))/2-1`
-/

namespace A091106.P12923108123595045929
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005649 n - A000629 n : ℚ) / 2 - 1

end

end A091106.P12923108123595045929

/-!
# A091107: Number of nonorientable hyperbolic 3-manifolds of cusp type 2 obtained from n ideal tetrahedra.

The programs for A091107, there is no canonical definition to state claims against.
-/

/-! ## A091107.P17805423637446878423

`ogf((x-x^2+3x^3-4x^4-x^5+4x^6)/(1-3x))`
-/

namespace A091107.P17805423637446878423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, 3, -4, -1, 4] [1, -3] n

end

end A091107.P17805423637446878423

/-! ## A091107.P4105695183712921789

`A292617(n)-(2-char[∑[n]])`
-/

namespace A091107.P4105695183712921789
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292617 n - (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A091107.P4105695183712921789

/-! ## A091107.P9128547467655416547

`Δ[A125094(n)+char[∏{p}[n, #]-1]]`
-/

namespace A091107.P9128547467655416547
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℤ) - 1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125094 n + ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A091107.P9128547467655416547

/-!
# A091108: Number of cusped orientable hyperbolic 3-manifolds obtained from n ideal tetrahedra.

The programs for A091108, there is no canonical definition to state claims against.
-/

/-! ## A091108.P14689466230920191700

`A092304(n+1)-A091145(n+1)`
-/

namespace A091108.P14689466230920191700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092304 (n + 1) - A091145 (n + 1)

end

end A091108.P14689466230920191700

/-!
# A091109: Number of occurrences of smallest prime factor in all partitions of n-th composite number: a(n)=A066633(A002808(n), A056608(n)).

The programs for A091109, there is no canonical definition to state claims against.
-/

/-! ## A091109.P1209320398191376641

`A066633(C(A002808(n+1), 2)+A056608(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A091109.P1209320398191376641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066633 ((Nat.choose (A002808 (n + 1)).toNat 2 : ℤ) + A056608 (n + 1)).toNat

end

end A091109.P1209320398191376641

/-!
# A091110: Number of editing steps (deletion, insertion, or substitution) to transform the binary representation of n into the ternary representation of n.

The programs for A091110, there is no canonical definition to state claims against.
-/

/-! ## A091110.P17324955282008493609

`A175834(A008585(n)-A307322(n+1))`
-/

namespace A091110.P17324955282008493609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175834 (A008585 n - A307322 (n + 1)).toNat

end

end A091110.P17324955282008493609

/-! ## A091110.P14253375922192931862

`A362613(A163939(n+1)-A332286(n))`
-/

namespace A091110.P14253375922192931862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362613 (A163939 (n + 1) - A332286 n).toNat

end

end A091110.P14253375922192931862

/-!
# A091113: Nonprimes of the form 4*k+1.

The programs for A091113, the canonical program `A091113.P2066234327924851190` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091113 has offset 1).

The definition of A091113 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091113.P3031013127054898783

`record[A171435(1+4*n)]`
-/

namespace A091113.P3031013127054898783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (1 + 4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091113.P3031013127054898783

namespace A091113

/-- `record[A171435(1+4*n)]` -/
def P3031013127054898783.Spec : Prop :=
  ∀ n, P3031013127054898783.a n = A091113 (n + 1)

end A091113

/-! ## A091113.P2066234327924851190

`4*A045751(n+1)+1`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A091113

/-- `4*A045751(n+1)+1` -/
def P2066234327924851190.Spec : Prop :=
  ∀ n, P2066234327924851190.a n = A091113 (n + 1)

theorem P2066234327924851190.correct : P2066234327924851190.Spec := by
  intro n
  simp only [A091113, Nat.add_sub_cancel]

end A091113

/-! ## A091113.P16848711478845752372

`filter[2*n+1, A373978(#)]`
-/

namespace A091113.P16848711478845752372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373978 (f1 j) = 1) n)

end

end A091113.P16848711478845752372

namespace A091113

/-- `filter[2*n+1, A373978(#)]` -/
def P16848711478845752372.Spec : Prop :=
  ∀ n, (P16848711478845752372.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P11739255624989880133

`filter[1+4*n, A005171(#)]`
-/

namespace A091113.P11739255624989880133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 4 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j) = 1) n)

end

end A091113.P11739255624989880133

namespace A091113

/-- `filter[1+4*n, A005171(#)]` -/
def P11739255624989880133.Spec : Prop :=
  ∀ n, (P11739255624989880133.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P13612970460103173195

`4*comp[A005098(n+1)]+1`
-/

namespace A091113.P13612970460103173195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005098 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A091113.P13612970460103173195

namespace A091113

/-- `4*comp[A005098(n+1)]+1` -/
def P13612970460103173195.Spec : Prop :=
  ∀ n, (P13612970460103173195.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P3581720266390825446

`4*lt[A020639(4*n+1), n+2]+1`
-/

namespace A091113.P3581720266390825446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (4 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A091113.P3581720266390825446

namespace A091113

/-- `4*lt[A020639(4*n+1), n+2]+1` -/
def P3581720266390825446.Spec : Prop :=
  ∀ n, (P3581720266390825446.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P15389861589423999238

`eq[1, A373978(n+1)]+1`
-/

namespace A091113.P15389861589423999238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373978 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091113.P15389861589423999238

namespace A091113

/-- `eq[1, A373978(n+1)]+1` -/
def P15389861589423999238.Spec : Prop :=
  ∀ n, (P15389861589423999238.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P3139278520959752280

`A016813(comp[round(p?[2*n+2*n+1]/4)])`
-/

namespace A091113.P3139278520959752280
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℚ) / 4)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A091113.P3139278520959752280

namespace A091113

/-- `A016813(comp[round(p?[2*n+2*n+1]/4)])` -/
def P3139278520959752280.Spec : Prop :=
  ∀ n, P3139278520959752280.a n = A091113 (n + 1)

end A091113

/-! ## A091113.P15717371897827328783

`filter[A016813(n), A292438(#)]`
-/

namespace A091113.P15717371897827328783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A091113.P15717371897827328783

namespace A091113

/-- `filter[A016813(n), A292438(#)]` -/
def P15717371897827328783.Spec : Prop :=
  ∀ n, P15717371897827328783.a n = A091113 (n + 1)

end A091113

/-! ## A091113.P17626707842518652033

`filter[A222945(n), A292438(#)]`
-/

namespace A091113.P17626707842518652033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A091113.P17626707842518652033

namespace A091113

/-- `filter[A222945(n), A292438(#)]` -/
def P17626707842518652033.Spec : Prop :=
  ∀ n, P17626707842518652033.a n = A091113 (n + 1)

end A091113

/-! ## A091113.P7527473608962961534

`∩[A014076(n+1), A016813(n)]`
-/

namespace A091113.P7527473608962961534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091113.P7527473608962961534

namespace A091113

/-- `∩[A014076(n+1), A016813(n)]` -/
def P7527473608962961534.Spec : Prop :=
  ∀ n, (P7527473608962961534.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P2154766760852130461

`∩[A014076(n+1), A222945(n)]`
-/

namespace A091113.P2154766760852130461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222945 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091113.P2154766760852130461

namespace A091113

/-- `∩[A014076(n+1), A222945(n)]` -/
def P2154766760852130461.Spec : Prop :=
  ∀ n, (P2154766760852130461.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P9177871548484195929

`∩[A014076(n+1), A026448(n+1)]`
-/

namespace A091113.P9177871548484195929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026448 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091113.P9177871548484195929

namespace A091113

/-- `∩[A014076(n+1), A026448(n+1)]` -/
def P9177871548484195929.Spec : Prop :=
  ∀ n, (P9177871548484195929.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P14093414026717706397

`∩[A014076(n+1), A047438(n+1)]`
-/

namespace A091113.P14093414026717706397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047438 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091113.P14093414026717706397

namespace A091113

/-- `∩[A014076(n+1), A047438(n+1)]` -/
def P14093414026717706397.Spec : Prop :=
  ∀ n, (P14093414026717706397.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P18050457182148660502

`∩[A016813(n), A264828(n+1)]`
-/

namespace A091113.P18050457182148660502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264828 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091113.P18050457182148660502

namespace A091113

/-- `∩[A016813(n), A264828(n+1)]` -/
def P18050457182148660502.Spec : Prop :=
  ∀ n, (P18050457182148660502.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P11639585388100814588

`∩[A222945(n), A264828(n+1)]`
-/

namespace A091113.P11639585388100814588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222945 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264828 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091113.P11639585388100814588

namespace A091113

/-- `∩[A222945(n), A264828(n+1)]` -/
def P11639585388100814588.Spec : Prop :=
  ∀ n, (P11639585388100814588.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P332184780819144451

`∩[A016813(n), A018252(n+1)]`
-/

namespace A091113.P332184780819144451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091113.P332184780819144451

namespace A091113

/-- `∩[A016813(n), A018252(n+1)]` -/
def P332184780819144451.Spec : Prop :=
  ∀ n, (P332184780819144451.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P7909917850526826708

`∩[A014076(n+1), A042948(n)]`
-/

namespace A091113.P7909917850526826708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091113.P7909917850526826708

namespace A091113

/-- `∩[A014076(n+1), A042948(n)]` -/
def P7909917850526826708.Spec : Prop :=
  ∀ n, (P7909917850526826708.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P9821200784322891332

`∩[A016813(n), A141468(n+1)]`
-/

namespace A091113.P9821200784322891332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091113.P9821200784322891332

namespace A091113

/-- `∩[A016813(n), A141468(n+1)]` -/
def P9821200784322891332.Spec : Prop :=
  ∀ n, (P9821200784322891332.a n : ℤ) = A091113 (n + 1)

end A091113

/-! ## A091113.P15787356380910780686

`∩[A018252(n+1), A222945(n)]`
-/

namespace A091113.P15787356380910780686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222945 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091113.P15787356380910780686

namespace A091113

/-- `∩[A018252(n+1), A222945(n)]` -/
def P15787356380910780686.Spec : Prop :=
  ∀ n, (P15787356380910780686.a n : ℤ) = A091113 (n + 1)

end A091113

/-!
# A091114: Number of partitions of n-th composite number containing the smallest prime factor: a(n) = A027293(A002808(n), A056608(n)).

The programs for A091114, the canonical program `A091114.P8433630693913833599` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091114 has offset 1).

The definition of A091114 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A027293, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A091114.P8433630693913833599

`A027293(C(A002808(n+1), 2)+A056608(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A091114

/-- `A027293(C(A002808(n+1), 2)+A056608(n+1))` -/
def P8433630693913833599.Spec : Prop :=
  ∀ n, P8433630693913833599.a n = A091114 (n + 1)

theorem P8433630693913833599.correct : P8433630693913833599.Spec := by
  intro n
  simp only [A091114, Nat.add_sub_cancel]

end A091114

/-! ## A091114.P3272710706896906873

`A000041(A085271(n+1))`
-/

namespace A091114.P3272710706896906873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A085271 (n + 1)).toNat

end

end A091114.P3272710706896906873

namespace A091114

/-- `A000041(A085271(n+1))` -/
def P3272710706896906873.Spec : Prop :=
  ∀ n, P3272710706896906873.a n = A091114 (n + 1)

end A091114

/-! ## A091114.P13578579843239100635

`A035363(2*A085271(n+1))`
-/

namespace A091114.P13578579843239100635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * A085271 (n + 1)).toNat

end

end A091114.P13578579843239100635

namespace A091114

/-- `A035363(2*A085271(n+1))` -/
def P13578579843239100635.Spec : Prop :=
  ∀ n, P13578579843239100635.a n = A091114 (n + 1)

end A091114

/-! ## A091114.P13856413771312882169

`A058696(A085271(n+1)/2)`
-/

namespace A091114.P13856413771312882169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058696 (SequenceMachineLib.roundAway ((A085271 (n + 1) : ℚ) / 2)).toNat

end

end A091114.P13856413771312882169

namespace A091114

/-- `A058696(A085271(n+1)/2)` -/
def P13856413771312882169.Spec : Prop :=
  ∀ n, P13856413771312882169.a n = A091114 (n + 1)

end A091114

/-! ## A091114.P2912853380198383909

`∑{d}[A085271(n+1), A000837(#)]`
-/

namespace A091114.P2912853380198383909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085271 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000837 d

end

end A091114.P2912853380198383909

namespace A091114

/-- `∑{d}[A085271(n+1), A000837(#)]` -/
def P2912853380198383909.Spec : Prop :=
  ∀ n, P2912853380198383909.a n = A091114 (n + 1)

end A091114

/-!
# A091115: Number of primes of the form 6k+1 less than 10^n.

The programs for A091115, there is no canonical definition to state claims against.
-/

/-! ## A091115.P8285727882839371313

`A091163(n+1)+A091161(n+1)`
-/

namespace A091115.P8285727882839371313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091163 (n + 1) + A091161 (n + 1)

end

end A091115.P8285727882839371313

/-! ## A091115.P8935233821707085457

`A006880(n+1)%(A091119(n+1)+2)`
-/

namespace A091115.P8935233821707085457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006880 (n + 1)) (A091119 (n + 1) + 2)

end

end A091115.P8935233821707085457

/-! ## A091115.P2386611756503306035

`A091098(n+1)+A091163(n+1)-A091162(n+1)`
-/

namespace A091115.P2386611756503306035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) + (A091163 (n + 1) - A091162 (n + 1))

end

end A091115.P2386611756503306035

/-! ## A091115.P9436461552503323645

`A091099(n+1)+A091098(n+1)-(A091119(n+1)+1)`
-/

namespace A091115.P9436461552503323645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091099 (n + 1) + A091098 (n + 1) - (A091119 (n + 1) + 1)

end

end A091115.P9436461552503323645

/-! ## A091115.P7755271394799783079

`A091161(n+1)+A091099(n+1)-(A091164(n+1)+1)`
-/

namespace A091115.P7755271394799783079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091161 (n + 1) + (A091099 (n + 1) - (A091164 (n + 1) + 1))

end

end A091115.P7755271394799783079

/-!
# A091116: Number of primes of the form 3k+2 less than 10^n.

The programs for A091116, there is no canonical definition to state claims against.
-/

/-! ## A091116.P4017540208488324012

`A091119(n+1)+1`
-/

namespace A091116.P4017540208488324012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091119 (n + 1) + 1

end

end A091116.P4017540208488324012

/-! ## A091116.P12450365434100931956

`A091162(n+1)+A091164(n+1)+1`
-/

namespace A091116.P12450365434100931956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091162 (n + 1) + (A091164 (n + 1) + 1)

end

end A091116.P12450365434100931956

/-! ## A091116.P3032572777161688754

`A006880(n+1)-(A091115(n+1)+1)`
-/

namespace A091116.P3032572777161688754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 (n + 1) - (A091115 (n + 1) + 1)

end

end A091116.P3032572777161688754

/-! ## A091116.P2701436119571036682

`A091098(n+1)+A091099(n+1)-A091115(n+1)`
-/

namespace A091116.P2701436119571036682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) + (A091099 (n + 1) - A091115 (n + 1))

end

end A091116.P2701436119571036682

/-! ## A091116.P139042835030574170

`A091099(n+1)+A091162(n+1)-A091163(n+1)`
-/

namespace A091116.P139042835030574170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091099 (n + 1) + (A091162 (n + 1) - A091163 (n + 1))

end

end A091116.P139042835030574170

/-!
# A091117: Number of primes of the form 5k+2 less than 10^n.

The programs for A091117, there is no canonical definition to state claims against.
-/

/-! ## A091117.P13747634068351530556

`A073507(1+n)+1`
-/

namespace A091117.P13747634068351530556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073507 (1 + n) + 1

end

end A091117.P13747634068351530556

/-! ## A091117.P4262614599593891917

`-xor(A073507(-xor(n, -1)), -1)`
-/

namespace A091117.P4262614599593891917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (A073507 (-Int.xor (n : ℤ) (-1)).toNat) (-1)

end

end A091117.P4262614599593891917

/-! ## A091117.P201032225278297804

`A091166(n+1)+A091169(n+1)+1`
-/

namespace A091117.P201032225278297804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091166 (n + 1) + (A091169 (n + 1) + 1)

end

end A091117.P201032225278297804

/-! ## A091117.P14420666025058447251

`∑[A087632(n+1)]+1`
-/

namespace A091117.P14420666025058447251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087632 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A091117.P14420666025058447251

/-!
# A091119: Number of primes of the form 6k+5 less than 10^n.

The programs for A091119, there is no canonical definition to state claims against.
-/

/-! ## A091119.P10598547838036877686

`A006880(n+1)-2-A091115(n+1)`
-/

namespace A091119.P10598547838036877686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 (n + 1) - 2 - A091115 (n + 1)

end

end A091119.P10598547838036877686

/-! ## A091119.P2670883355600557113

`A091116(n+1)-1`
-/

namespace A091119.P2670883355600557113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091116 (n + 1) - 1

end

end A091119.P2670883355600557113

/-! ## A091119.P5403920976405015084

`A091164(n+1)+A091162(n+1)`
-/

namespace A091119.P5403920976405015084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091164 (n + 1) + A091162 (n + 1)

end

end A091119.P5403920976405015084

/-! ## A091119.P4781819923956734356

`A091164(n+1)+A091098(n+1)-A091161(n+1)`
-/

namespace A091119.P4781819923956734356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091164 (n + 1) + (A091098 (n + 1) - A091161 (n + 1))

end

end A091119.P4781819923956734356

/-! ## A091119.P14939158733441265985

`A091162(n+1)+A091099(n+1)-(A091163(n+1)+1)`
-/

namespace A091119.P14939158733441265985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091162 (n + 1) + (A091099 (n + 1) - (A091163 (n + 1) + 1))

end

end A091119.P14939158733441265985

/-!
# A091120: Number of primes of the form 7k+1 less than 10^n.

The programs for A091120, there is no canonical definition to state claims against.
-/

/-! ## A091120.P8160431934221514728

`floor(A261423(A190802(n+1))/6)`
-/

namespace A091120.P8160431934221514728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A261423 (A190802 (n + 1)).toNat : ℚ) / 6⌋

end

end A091120.P8160431934221514728

/-!
# A091121: Number of primes of the form 7k+2 less than 10^n.

The programs for A091121, there is no canonical definition to state claims against.
-/

/-! ## A091121.P9480043276615897775

`A127763(10^n)-(n%4+n)/2`
-/

namespace A091121.P9480043276615897775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127763 (10 ^ n) : ℚ) - ((n % 4 + n : ℕ) : ℚ) / 2

end

end A091121.P9480043276615897775

/-!
# A091122: Number of primes of the form 7k+3 less than 10^n.

The programs for A091122, there is no canonical definition to state claims against.
-/

/-! ## A091122.P15355498522271517949

`A255070(∑[A033844(n)²])`
-/

namespace A091122.P15355498522271517949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033844 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255070 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A091122.P15355498522271517949

/-!
# A091123: Number of primes of the form 7k+4 less than 10^n.

The programs for A091123, there is no canonical definition to state claims against.
-/

/-! ## A091123.P9878426286809082980

`∑[∑[A274576(A076906(2*(n+1)))]]`
-/

namespace A091123.P9878426286809082980
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274576 (A076906 (2 * (n + 1))).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091123.P9878426286809082980

/-!
# A091124: Number of primes of the form 7k+5 less than 10^n.

The programs for A091124, there is no canonical definition to state claims against.
-/

/-! ## A091124.P2934776225525184825

`A004396(A093388(n)+A000129(n))`
-/

namespace A091124.P2934776225525184825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A093388 n + A000129 n).toNat

end

end A091124.P2934776225525184825

/-!
# A091125: Number of primes of the form 7k+6 less than 10^n.

The programs for A091125, there is no canonical definition to state claims against.
-/

/-! ## A091125.P12223035797370531954

`A280226(A083301(n))+n-1`
-/

namespace A091125.P12223035797370531954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280226 (A083301 n).toNat + ((n : ℤ) - 1)

end

end A091125.P12223035797370531954

/-!
# A091126: Number of primes of the form 8k+1 less than 10^n.

The programs for A091126, there is no canonical definition to state claims against.
-/

/-! ## A091126.P11394749633136003601

`A091098(n+1)-A091128(n+1)`
-/

namespace A091126.P11394749633136003601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) - A091128 (n + 1)

end

end A091126.P11394749633136003601

/-! ## A091126.P14275454040749996609

`A091098(n+1)%A091128(A291769(n))`
-/

namespace A091126.P14275454040749996609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091098 (n + 1)) (A091128 (A291769 n).toNat)

end

end A091126.P14275454040749996609

/-! ## A091126.P14594517160652493922

`A091098(A000027(n+1))%A091128(n+1)`
-/

namespace A091126.P14594517160652493922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091098 (A000027 (n + 1)).toNat) (A091128 (n + 1))

end

end A091126.P14594517160652493922

/-! ## A091126.P661927872722348698

`A091098(A289555(n+1))%A091128(n+1)`
-/

namespace A091126.P661927872722348698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091098 (A289555 (n + 1)).toNat) (A091128 (n + 1))

end

end A091126.P661927872722348698

/-! ## A091126.P1692447948302372304

`A091162(n+1)+A091161(n+1)-A091128(n+1)`
-/

namespace A091126.P1692447948302372304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091162 (n + 1) + A091161 (n + 1) - A091128 (n + 1)

end

end A091126.P1692447948302372304

/-!
# A091127: Number of primes of the form 8k+3 less than 10^n.

The programs for A091127, there is no canonical definition to state claims against.
-/

/-! ## A091127.P16604200592456948782

`A091099(n+1)-A091129(n+1)`
-/

namespace A091127.P16604200592456948782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091099 (n + 1) - A091129 (n + 1)

end

end A091127.P16604200592456948782

/-! ## A091127.P15554656678789550123

`A091098(n+1)+A091295(n+1)-A091129(n+1)`
-/

namespace A091127.P15554656678789550123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) + (A091295 (n + 1) - A091129 (n + 1))

end

end A091127.P15554656678789550123

/-! ## A091127.P1699661348938719121

`A091098(n+1)+A093153(n+1)+1-A091129(n+1)`
-/

namespace A091127.P1699661348938719121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) + (A093153 (n + 1) + 1) - A091129 (n + 1)

end

end A091127.P1699661348938719121

/-! ## A091127.P9084188720266579962

`(A093153(n+1)+A006880(n+1))/2-A091129(n+1)`
-/

namespace A091127.P9084188720266579962
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093153 (n + 1) + A006880 (n + 1) : ℚ) / 2 - (A091129 (n + 1) : ℚ)

end

end A091127.P9084188720266579962

/-! ## A091127.P4795328533733710133

`A091126(n+1)+A091295(n+1)+A091128(n+1)-A091129(n+1)`
-/

namespace A091127.P4795328533733710133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091126 (n + 1) + (A091295 (n + 1) + A091128 (n + 1)) - A091129 (n + 1)

end

end A091127.P4795328533733710133

/-!
# A091128: Number of primes of the form 8k+5 less than 10^n.

The programs for A091128, there is no canonical definition to state claims against.
-/

/-! ## A091128.P8270411413160614330

`A091098(n+1)-A091126(n+1)`
-/

namespace A091128.P8270411413160614330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) - A091126 (n + 1)

end

end A091128.P8270411413160614330

/-! ## A091128.P18288051226228374733

`A091098(n+1)+A057428(n)*A091126(n+1)`
-/

namespace A091128.P18288051226228374733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) + A057428 n * A091126 (n + 1)

end

end A091128.P18288051226228374733

/-! ## A091128.P14908039504696161084

`A091099(n+1)-(A091295(n+1)+A091126(n+1))`
-/

namespace A091128.P14908039504696161084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091099 (n + 1) - (A091295 (n + 1) + A091126 (n + 1))

end

end A091128.P14908039504696161084

/-! ## A091128.P7127458558279401743

`A091099(n+1)-(A093153(n+1)+1)-A091126(n+1)`
-/

namespace A091128.P7127458558279401743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091099 (n + 1) - (A093153 (n + 1) + 1) - A091126 (n + 1)

end

end A091128.P7127458558279401743

/-! ## A091128.P10828474533970845053

`A091127(n+1)+A091129(n+1)-A091295(n+1)-A091126(n+1)`
-/

namespace A091128.P10828474533970845053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091127 (n + 1) + (A091129 (n + 1) - A091295 (n + 1)) - A091126 (n + 1)

end

end A091128.P10828474533970845053

/-!
# A091129: Number of primes of the form 8k+7 less than 10^n.

The programs for A091129, there is no canonical definition to state claims against.
-/

/-! ## A091129.P8151176091076139242

`A091099(n+1)-A091127(n+1)`
-/

namespace A091129.P8151176091076139242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091099 (n + 1) - A091127 (n + 1)

end

end A091129.P8151176091076139242

/-! ## A091129.P3513228147949517539

`A091098(n+1)+A091295(n+1)-A091127(n+1)`
-/

namespace A091129.P3513228147949517539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) + (A091295 (n + 1) - A091127 (n + 1))

end

end A091129.P3513228147949517539

/-! ## A091129.P5832618185615312295

`A091098(n+1)+A093153(n+1)+1-A091127(n+1)`
-/

namespace A091129.P5832618185615312295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) + (A093153 (n + 1) + 1) - A091127 (n + 1)

end

end A091129.P5832618185615312295

/-! ## A091129.P12564711441791775365

`(A093153(n+1)+A006880(n+1))/2-A091127(n+1)`
-/

namespace A091129.P12564711441791775365
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093153 (n + 1) + A006880 (n + 1) : ℚ) / 2 - (A091127 (n + 1) : ℚ)

end

end A091129.P12564711441791775365

/-! ## A091129.P8626387119789209964

`A091126(n+1)+A091295(n+1)+A091128(n+1)-A091127(n+1)`
-/

namespace A091129.P8626387119789209964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091126 (n + 1) + (A091295 (n + 1) + A091128 (n + 1)) - A091127 (n + 1)

end

end A091129.P8626387119789209964

/-!
# A091131: Decimal expansion of e - 1.

The programs for A091131, there is no canonical definition to state claims against.
-/

/-! ## A091131.P7065766911429644650

`A001113(n)-floor(acot(n))`
-/

namespace A091131.P7065766911429644650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A091131.P7065766911429644650

/-! ## A091131.P13332891991682214877

`A001113(abs(1-n)+1)`
-/

namespace A091131.P13332891991682214877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 ((|1 - (n : ℤ)| + 1).toNat + 1)

end

end A091131.P13332891991682214877

/-! ## A091131.P6794159265282476826

`A001113(n)-A000007(n)`
-/

namespace A091131.P6794159265282476826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) - A000007 n

end

end A091131.P6794159265282476826

/-! ## A091131.P16725106014499608021

`A001113(n)/A054977(n)`
-/

namespace A091131.P16725106014499608021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001113 (n + 1) : ℚ) / (A054977 n : ℚ)

end

end A091131.P16725106014499608021

/-! ## A091131.P12633329540004365299

`A001113(n)^abs(A062157(n))`
-/

namespace A091131.P12633329540004365299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001113 (n + 1) : ℚ) ^ (|A062157 n| : ℤ)

end

end A091131.P12633329540004365299

/-! ## A091131.P17307502225187034206

`A001113(n)^A057428(n)²`
-/

namespace A091131.P17307502225187034206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001113 (n + 1) : ℚ) ^ (A057428 n ^ 2 : ℤ)

end

end A091131.P17307502225187034206

/-! ## A091131.P4591098852033473100

`A001113(n)+A057427(n)-1`
-/

namespace A091131.P4591098852033473100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) + (A057427 n - 1)

end

end A091131.P4591098852033473100

/-! ## A091131.P11964482634691318680

`A001113(n)+A040000(n)-2`
-/

namespace A091131.P11964482634691318680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) + (A040000 n - 2)

end

end A091131.P11964482634691318680

/-! ## A091131.P2356010032276600728

`A001113(n)-A278226(n)%2`
-/

namespace A091131.P2356010032276600728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) - Int.tmod (A278226 n) 2

end

end A091131.P2356010032276600728

/-! ## A091131.P3472504276432591781

`A001113(n)+n-A028310(n)`
-/

namespace A091131.P3472504276432591781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) + ((n : ℤ) - A028310 n)

end

end A091131.P3472504276432591781

/-! ## A091131.P10712824367506098229

`A001113(n)-C(A032634(n), n)`
-/

namespace A091131.P10712824367506098229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) - (Nat.choose (A032634 n).toNat n : ℤ)

end

end A091131.P10712824367506098229

/-! ## A091131.P12968329120107392709

`A001113(n)-A109578(2*n+1)`
-/

namespace A091131.P12968329120107392709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) - A109578 (2 * n + 1)

end

end A091131.P12968329120107392709

/-! ## A091131.P9044762591782571508

`A001113(n)/gcd(2, A000040(n+1))`
-/

namespace A091131.P9044762591782571508
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001113 (n + 1) : ℚ) / (Int.gcd 2 (A000040 (n + 1)) : ℚ)

end

end A091131.P9044762591782571508

/-! ## A091131.P16074719670480503984

`A001113(n)-A008683(A008574(n))`
-/

namespace A091131.P16074719670480503984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) - A008683 (A008574 n).toNat

end

end A091131.P16074719670480503984

/-! ## A091131.P5922322483678238161

`A001113(n)^A001221(A001316(n))`
-/

namespace A091131.P5922322483678238161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001113 (n + 1) : ℚ) ^ (A001221 (A001316 n).toNat : ℤ)

end

end A091131.P5922322483678238161

/-! ## A091131.P7962576307558740155

`gcd(A001113(n), A001113(A028310(n)))`
-/

namespace A091131.P7962576307558740155
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001113 (n + 1)) (A001113 ((A028310 n).toNat + 1))

end

end A091131.P7962576307558740155

/-! ## A091131.P12629363019116551457

`A001113(n)+A001622(n)-A104457(n)`
-/

namespace A091131.P12629363019116551457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1) + (A001622 (n + 1) - A104457 (n + 1))

end

end A091131.P12629363019116551457

/-! ## A091131.P3908358968605416137

`A007318(A007318(a(n-1)))*A001113(n)` with `a(0)=1`
-/

namespace A091131.P3908358968605416137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007318 (A007318 (a (n - 1)).toNat).toNat * A001113 (n + 1)

end

end A091131.P3908358968605416137

/-! ## A091131.P10946716647183977781

`A053139(n+1)+A001113(n)-A127705(n+1)`
-/

namespace A091131.P10946716647183977781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053139 (n + 1) + (A001113 (n + 1) - A127705 (n + 1))

end

end A091131.P10946716647183977781

/-! ## A091131.P14816867157362638413

`A004233(n+1)+A001113(n)-A363832(n+1)`
-/

namespace A091131.P14816867157362638413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004233 (n + 1) + A001113 (n + 1) - A363832 (n + 1)

end

end A091131.P14816867157362638413

/-!
# A091134: Number of Gaussian primes a+b*i such that sqrt(a^2 + b^2) <= 10^n.

The programs for A091134, there is no canonical definition to state claims against.
-/

/-! ## A091134.P5462835461489386253

`8*A091098(2*(n+1))+4*A091099(n+1)+4`
-/

namespace A091134.P5462835461489386253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A091098 (2 * (n + 1)) + 4 * A091099 (n + 1) + 4

end

end A091134.P5462835461489386253

/-! ## A091134.P2040020356070885322

`record[A091100(xor(1, n)+1)]`
-/

namespace A091134.P2040020356070885322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091100 (Nat.xor 1 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091134.P2040020356070885322

/-!
# A091135: Number of Dyck paths of semilength n+4, having exactly two long ascents (i.e., ascents of length at least two).

The programs for A091135, the canonical program `A091135.P6015780726055354531` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091135 has offset 0).

The definition of A091135 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091135.P17099913468211130685

`(n²+9*n+20)/2+2^(n+1)*(n²+3*n-4)`
-/

namespace A091135.P17099913468211130685
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 9 * n + 20 : ℚ) / 2 + ((2 ^ (n + 1) : ℤ) * ((n ^ 2 + 3 * n : ℤ) - 4) : ℚ)

end

end A091135.P17099913468211130685

namespace A091135

/-- `(n²+9*n+20)/2+2^(n+1)*(n²+3*n-4)` -/
def P17099913468211130685.Spec : Prop :=
  ∀ n, P17099913468211130685.a n = (A091135 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17099913468211130685.correct : P17099913468211130685.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091135, Nat.add_sub_cancel, A091135.P17099913468211130685.a, A091135.P6015780726055354531.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A091135

/-! ## A091135.P6015780726055354531

`ogf((2-3x)/(1-9x+33x^2-63x^3+66x^4-36x^5+8x^6))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091135

/-- `ogf((2-3x)/(1-9x+33x^2-63x^3+66x^4-36x^5+8x^6))` -/
def P6015780726055354531.Spec : Prop :=
  ∀ n, P6015780726055354531.a n = A091135 n

theorem P6015780726055354531.correct : P6015780726055354531.Spec := by
  intro n
  simp only [A091135]

end A091135

/-! ## A091135.P11426229363453001579

`∑[∑[∑[A268586(n+3)]]]`
-/

namespace A091135.P11426229363453001579
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268586 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091135.P11426229363453001579

namespace A091135

/-- `∑[∑[∑[A268586(n+3)]]]` -/
def P11426229363453001579.Spec : Prop :=
  ∀ n, P11426229363453001579.a n = A091135 n

end A091135

/-! ## A091135.P9026842149195447043

`((n+2)/2+1)*A045618(n)`
-/

namespace A091135.P9026842149195447043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℚ) / 2 + 1) * (A045618 n : ℚ)

end

end A091135.P9026842149195447043

namespace A091135

/-- `((n+2)/2+1)*A045618(n)` -/
def P9026842149195447043.Spec : Prop :=
  ∀ n, P9026842149195447043.a n = (A091135 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9026842149195447043.correct : P9026842149195447043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091135] [A091135.P9026842149195447043.a, A091135.P6015780726055354531.a] [A045618, A045618.P16738991353215400118.a]

end A091135

/-! ## A091135.P17373786143315613274

`∑[A058877(n+2)+2*a(n-1)]` with `a(0)=2`
-/

namespace A091135.P17373786143315613274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  A058877 (n + 2) + 2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091135.P17373786143315613274

namespace A091135

/-- `∑[A058877(n+2)+2*a(n-1)]` -/
def P17373786143315613274.Spec : Prop :=
  ∀ n, P17373786143315613274.a n = A091135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17373786143315613274.correct : P17373786143315613274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091135] [A091135.P17373786143315613274.f1, A091135.P17373786143315613274.a, A091135.P6015780726055354531.a] [A058877, A058877.P1227274421615768529.a]

end A091135

/-! ## A091135.P8830967844736467164

`∑[∑[A001788(n+1)+A000337(n+1)]]`
-/

namespace A091135.P8830967844736467164
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001788 (n + 1) + A000337 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091135.P8830967844736467164

namespace A091135

/-- `∑[∑[A001788(n+1)+A000337(n+1)]]` -/
def P8830967844736467164.Spec : Prop :=
  ∀ n, P8830967844736467164.a n = A091135 n

end A091135

/-! ## A091135.P8368813993219836734

`A166073((n+3)²-∑[n+1])`
-/

namespace A091135.P8368813993219836734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166073 ((n + 3) ^ 2 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A091135.P8368813993219836734

namespace A091135

/-- `A166073((n+3)²-∑[n+1])` -/
def P8368813993219836734.Spec : Prop :=
  ∀ n, P8368813993219836734.a n = A091135 n

end A091135

/-!
# A091136: Smallest number m such that number of times m divides k! is almost k/n for large k, i.e., smallest m with A090624(m)=n.

The programs for A091136, there is no canonical definition to state claims against.
-/

/-! ## A091136.P3336116237669634245

`A141310(n)^n^and(9, n)`
-/

namespace A091136.P3336116237669634245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 n ^ n ^ Nat.land 9 n

end

end A091136.P3336116237669634245

/-! ## A091136.P14344518723404176560

`A020639(n+1)^n^and(9, n)`
-/

namespace A091136.P14344518723404176560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) ^ n ^ Nat.land 9 n

end

end A091136.P14344518723404176560

/-! ## A091136.P4870535570253100258

`∑{#}[A118185(2*(n+1)), C(n, #)]`
-/

namespace A091136.P4870535570253100258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118185 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose n k

end

end A091136.P4870535570253100258

/-! ## A091136.P12978496470713586523

`((n+1)*∏{p}[n+1, #^val((n-1)!, #)])%A004137(3*(n+1))`
-/

namespace A091136.P12978496470713586523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (Nat.factorial ((n : ℤ) - 1).toNat) p) : ℕ) : ℤ) (A004137 (3 * (n + 1)))

end

end A091136.P12978496470713586523

/-!
# A091137: The Hirzebruch numbers. a(n) = Product_{2 <= p <= n+1, p prime} p^floor(n / (p - 1)).

The programs for A091137, the canonical program `A091137.P5644376634537276402` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091137 has offset 0).

The definition of A091137 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A363596, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A091137.P5644376634537276402

`(n+1)!*A363596(n)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A091137

/-- `(n+1)!*A363596(n)` -/
def P5644376634537276402.Spec : Prop :=
  ∀ n, P5644376634537276402.a n = A091137 n

theorem P5644376634537276402.correct : P5644376634537276402.Spec := by
  intro n
  simp only [A091137]

end A091137

/-! ## A091137.P5863974561692513720

`A027760(n)*a(n-1)` with `a(0)=1`
-/

namespace A091137.P5863974561692513720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A027760 n * a (n - 1)

end

end A091137.P5863974561692513720

namespace A091137

/-- `A027760(n)*a(n-1)` -/
def P5863974561692513720.Spec : Prop :=
  ∀ n, P5863974561692513720.a n = A091137 n

end A091137

/-! ## A091137.P3115209323788908034

`∏[A141056(n)]`
-/

namespace A091137.P3115209323788908034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141056 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A091137.P3115209323788908034

namespace A091137

/-- `∏[A141056(n)]` -/
def P3115209323788908034.Spec : Prop :=
  ∀ n, P3115209323788908034.a n = A091137 n

end A091137

/-! ## A091137.P6667820851788891329

`A165313(∑[1+n])`
-/

namespace A091137.P6667820851788891329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165313 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A091137.P6667820851788891329

namespace A091137

/-- `A165313(∑[1+n])` -/
def P6667820851788891329.Spec : Prop :=
  ∀ n, P6667820851788891329.a n = A091137 n

end A091137

/-! ## A091137.P12404814109197789418

`record[A165313(n+1)]`
-/

namespace A091137.P12404814109197789418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165313 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091137.P12404814109197789418

namespace A091137

/-- `record[A165313(n+1)]` -/
def P12404814109197789418.Spec : Prop :=
  ∀ n, P12404814109197789418.a n = A091137 n

end A091137

/-! ## A091137.P1912991158538839313

`a(n-1)*A176591(n)` with `a(0)=1, a(1)=2`
-/

namespace A091137.P1912991158538839313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) * A176591 n

end

end A091137.P1912991158538839313

namespace A091137

/-- `a(n-1)*A176591(n)` -/
def P1912991158538839313.Spec : Prop :=
  ∀ n, P1912991158538839313.a n = A091137 n

end A091137

/-! ## A091137.P17935116801146332102

`A001316(n)*A165641(n)`
-/

namespace A091137.P17935116801146332102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n * A165641 n

end

end A091137.P17935116801146332102

namespace A091137

/-- `A001316(n)*A165641(n)` -/
def P17935116801146332102.Spec : Prop :=
  ∀ n, P17935116801146332102.a n = A091137 n

end A091137

/-! ## A091137.P14365200996799317102

`A000142(n+1)*A363596(n)`
-/

namespace A091137.P14365200996799317102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 1) * A363596 n

end

end A091137.P14365200996799317102

namespace A091137

/-- `A000142(n+1)*A363596(n)` -/
def P14365200996799317102.Spec : Prop :=
  ∀ n, P14365200996799317102.a n = A091137 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14365200996799317102.correct : P14365200996799317102.Spec := by
  sequence_tactic Tactics.offset_window_closers [A091137] [A091137.P14365200996799317102.a, A091137.P5644376634537276402.a] []

end A091137

/-! ## A091137.P1101205722132776703

`∏[A027760(n+1)]/A027760(n+1)`
-/

namespace A091137.P1101205722132776703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027760 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A027760 (n + 1) : ℚ)

end

end A091137.P1101205722132776703

namespace A091137

/-- `∏[A027760(n+1)]/A027760(n+1)` -/
def P1101205722132776703.Spec : Prop :=
  ∀ n, P1101205722132776703.a n = (A091137 n : ℚ)

end A091137

/-!
# A091138: E.g.f. A(x) satisfies A(A(x)) = x/(1-x)^2.

The programs for A091138, there is no canonical definition to state claims against.
-/

/-! ## A091138.P17689975065623309730

`A353667(A193936(n+1))%A052560(n)`
-/

namespace A091138.P17689975065623309730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A353667 (A193936 (n + 1)).toNat) (A052560 n)

end

end A091138.P17689975065623309730

/-! ## A091138.P14559808998876810052

`A076826(n+1)*A093803(A000142(n+1))`
-/

namespace A091138.P14559808998876810052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076826 (n + 1) * A093803 (A000142 (n + 1)).toNat

end

end A091138.P14559808998876810052

/-! ## A091138.P12024964145766909527

`A076826(n+1)*A093803(A193936(n+1))`
-/

namespace A091138.P12024964145766909527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076826 (n + 1) * A093803 (A193936 (n + 1)).toNat

end

end A091138.P12024964145766909527

/-!
# A091139: Row sums of triangle A091063.

The programs for A091139, there is no canonical definition to state claims against.
-/

/-! ## A091139.P1074696979126419718

`A157271(A056593(n))`
-/

namespace A091139.P1074696979126419718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (A056593 n).toNat

end

end A091139.P1074696979126419718

/-! ## A091139.P9996449918623507093

`A323089(∑[A002062(n)])`
-/

namespace A091139.P9996449918623507093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323089 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A091139.P9996449918623507093

/-! ## A091139.P12873835731829485609

`A204892(A007841(n))-1`
-/

namespace A091139.P12873835731829485609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204892 (A007841 n).toNat - 1

end

end A091139.P12873835731829485609

/-!
# A091140: a(n) = 2*a(n-1) + 4*a(n-2) - 2*a(n-3) with initial terms 1, 3, 9.

The programs for A091140, the canonical program `A091140.P587042715601345519` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091140 has offset 1).

The definition of A091140 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+4*a(n-2)-2*a(n-3)` (program `A091140.P587042715601345519`, by `A091140.P587042715601345519.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091140.P2492081744045588913

`ogf((1+x-x^2)/(1-2x-4x^2+2x^3))`
-/

namespace A091140.P2492081744045588913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, -2, -4, 2] n

end

end A091140.P2492081744045588913

namespace A091140

/-- `ogf((1+x-x^2)/(1-2x-4x^2+2x^3))` -/
def P2492081744045588913.Spec : Prop :=
  ∀ n, P2492081744045588913.a n = A091140 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2492081744045588913.correct : P2492081744045588913.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091140, Nat.add_sub_cancel, A091140.P2492081744045588913.a, A091140.P587042715601345519.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091140

/-! ## A091140.P587042715601345519

`2*a(n-1)+4*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=3, a(2)=9`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091140

/-- `2*a(n-1)+4*a(n-2)-2*a(n-3)` -/
def P587042715601345519.Spec : Prop :=
  ∀ n, P587042715601345519.a n = A091140 (n + 1)

theorem P587042715601345519.correct : P587042715601345519.Spec := by
  intro n
  simp only [A091140, Nat.add_sub_cancel]

end A091140

/-! ## A091140.P14394908675862191861

`A091142(2+n)/2`
-/

namespace A091140.P14394908675862191861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091142 (2 + n) : ℚ) / 2

end

end A091140.P14394908675862191861

namespace A091140

/-- `A091142(2+n)/2` -/
def P14394908675862191861.Spec : Prop :=
  ∀ n, P14394908675862191861.a n = (A091140 (n + 1) : ℚ)

end A091140

/-! ## A091140.P5729561020810696061

`Δ[A091141(n+1)/3]`
-/

namespace A091140.P5729561020810696061
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091141 (n + 1) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A091140.P5729561020810696061

namespace A091140

/-- `Δ[A091141(n+1)/3]` -/
def P5729561020810696061.Spec : Prop :=
  ∀ n, P5729561020810696061.a n = (A091140 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5729561020810696061.correct : P5729561020810696061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091140] [A091140.P5729561020810696061.f1, A091140.P5729561020810696061.a, A091140.P587042715601345519.a] [A091141, A091141.P1282894558408962365.a]

end A091140

/-! ## A091140.P7714368852875529449

`Δ[A091141(n+1)]-A091142(n+2)`
-/

namespace A091140.P7714368852875529449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091141 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A091142 (n + 2)

end

end A091140.P7714368852875529449

namespace A091140

/-- `Δ[A091141(n+1)]-A091142(n+2)` -/
def P7714368852875529449.Spec : Prop :=
  ∀ n, P7714368852875529449.a n = A091140 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7714368852875529449.correct : P7714368852875529449.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091140] [A091140.P7714368852875529449.f1, A091140.P7714368852875529449.a, A091140.P587042715601345519.a] [A091141, A091141.P1282894558408962365.a, A091142, A091142.P17986835963942788074.a]

end A091140

/-! ## A091140.P18260787392612018390

`(A091141(n+2)-A091141(n+1))/3`
-/

namespace A091140.P18260787392612018390
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091141 (n + 2) - A091141 (n + 1) : ℚ) / 3

end

end A091140.P18260787392612018390

namespace A091140

/-- `(A091141(n+2)-A091141(n+1))/3` -/
def P18260787392612018390.Spec : Prop :=
  ∀ n, P18260787392612018390.a n = (A091140 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18260787392612018390.correct : P18260787392612018390.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091140] [A091140.P18260787392612018390.a, A091140.P587042715601345519.a] [A091141, A091141.P1282894558408962365.a]

end A091140

/-! ## A091140.P2148988575442896686

`A091141(n+2)-(A091142(n+2)+A091141(n+1))`
-/

namespace A091140.P2148988575442896686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091141 (n + 2) - (A091142 (n + 2) + A091141 (n + 1))

end

end A091140.P2148988575442896686

namespace A091140

/-- `A091141(n+2)-(A091142(n+2)+A091141(n+1))` -/
def P2148988575442896686.Spec : Prop :=
  ∀ n, P2148988575442896686.a n = A091140 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2148988575442896686.correct : P2148988575442896686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091140] [A091140.P2148988575442896686.a, A091140.P587042715601345519.a] [A091141, A091141.P1282894558408962365.a, A091142, A091142.P17986835963942788074.a]

end A091140

/-!
# A091141: a(n) = 2*a(n-1) + 4*a(n-2) - 2*a(n-3) with initial terms 1, 4, 13.

The programs for A091141, the canonical program `A091141.P1282894558408962365` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091141 has offset 1).

The definition of A091141 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+4*a(n-2)-2*a(n-3)` (program `A091141.P1282894558408962365`, by `A091141.P1282894558408962365.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091141.P11249744329460945038

`ogf((1+2x+x^2)/(1-2x-4x^2+2x^3))`
-/

namespace A091141.P11249744329460945038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1] [1, -2, -4, 2] n

end

end A091141.P11249744329460945038

namespace A091141

/-- `ogf((1+2x+x^2)/(1-2x-4x^2+2x^3))` -/
def P11249744329460945038.Spec : Prop :=
  ∀ n, P11249744329460945038.a n = A091141 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11249744329460945038.correct : P11249744329460945038.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091141, Nat.add_sub_cancel, A091141.P11249744329460945038.a, A091141.P1282894558408962365.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091141

/-! ## A091141.P1282894558408962365

`2*a(n-1)+4*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=4, a(2)=13`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091141

/-- `2*a(n-1)+4*a(n-2)-2*a(n-3)` -/
def P1282894558408962365.Spec : Prop :=
  ∀ n, P1282894558408962365.a n = A091141 (n + 1)

theorem P1282894558408962365.correct : P1282894558408962365.Spec := by
  intro n
  simp only [A091141, Nat.add_sub_cancel]

end A091141

/-! ## A091141.P11346140628258975594

`a(n-1)+3*A091140(n)` with `a(0)=1`
-/

namespace A091141.P11346140628258975594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 3 * A091140 n

end

end A091141.P11346140628258975594

namespace A091141

/-- `a(n-1)+3*A091140(n)` -/
def P11346140628258975594.Spec : Prop :=
  ∀ n, P11346140628258975594.a n = A091141 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11346140628258975594.correct : P11346140628258975594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091141] [A091141.P11346140628258975594.a, A091141.P1282894558408962365.a] [A091140, A091140.P587042715601345519.a]

end A091141

/-! ## A091141.P7863868540104155789

`A091140(n+1)+Δ[A091142(A028310(n))]`
-/

namespace A091141.P7863868540104155789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091142 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091140 (n + 1) + (f1 (n + 1) - f1 n)

end

end A091141.P7863868540104155789

namespace A091141

/-- `A091140(n+1)+Δ[A091142(A028310(n))]` -/
def P7863868540104155789.Spec : Prop :=
  ∀ n, P7863868540104155789.a n = A091141 (n + 1)

end A091141

/-! ## A091141.P9008025834951580943

`A091140(n+1)+A091142(n+1)-A091142(A028310(n))`
-/

namespace A091141.P9008025834951580943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091140 (n + 1) + (A091142 (n + 1) - A091142 (A028310 n).toNat)

end

end A091141.P9008025834951580943

namespace A091141

/-- `A091140(n+1)+A091142(n+1)-A091142(A028310(n))` -/
def P9008025834951580943.Spec : Prop :=
  ∀ n, P9008025834951580943.a n = A091141 (n + 1)

end A091141

/-! ## A091141.P16401386672938736625

`Δ[A091140(n+1)]-A091142(n+1)`
-/

namespace A091141.P16401386672938736625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091140 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A091142 (n + 1)

end

end A091141.P16401386672938736625

namespace A091141

/-- `Δ[A091140(n+1)]-A091142(n+1)` -/
def P16401386672938736625.Spec : Prop :=
  ∀ n, P16401386672938736625.a n = A091141 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16401386672938736625.correct : P16401386672938736625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091141] [A091141.P16401386672938736625.f1, A091141.P16401386672938736625.a, A091141.P1282894558408962365.a] [A091140, A091140.P587042715601345519.a, A091142, A091142.P17986835963942788074.a]

end A091141

/-! ## A091141.P13446416863482997592

`A091140(n+2)-(A091142(n+1)+A091140(n+1))`
-/

namespace A091141.P13446416863482997592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091140 (n + 2) - (A091142 (n + 1) + A091140 (n + 1))

end

end A091141.P13446416863482997592

namespace A091141

/-- `A091140(n+2)-(A091142(n+1)+A091140(n+1))` -/
def P13446416863482997592.Spec : Prop :=
  ∀ n, P13446416863482997592.a n = A091141 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13446416863482997592.correct : P13446416863482997592.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091141] [A091141.P13446416863482997592.a, A091141.P1282894558408962365.a] [A091140, A091140.P587042715601345519.a, A091142, A091142.P17986835963942788074.a]

end A091141

/-! ## A091141.P3826188529638319265

`Δ[A091142(n+2)/2]-A091142(n+1)`
-/

namespace A091141.P3826188529638319265
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091142 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A091142 (n + 1) : ℚ)

end

end A091141.P3826188529638319265

namespace A091141

/-- `Δ[A091142(n+2)/2]-A091142(n+1)` -/
def P3826188529638319265.Spec : Prop :=
  ∀ n, P3826188529638319265.a n = (A091141 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3826188529638319265.correct : P3826188529638319265.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091141] [A091141.P3826188529638319265.f1, A091141.P3826188529638319265.a, A091141.P1282894558408962365.a] [A091142, A091142.P17986835963942788074.a]

end A091141

/-!
# A091142: a(n) = 2*a(n-1) + 4*a(n-2) - 2*a(n-3) with initial terms 1, 2, 6.

The programs for A091142, the canonical program `A091142.P17986835963942788074` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091142 has offset 1).

The definition of A091142 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+4*a(n-2)-2*a(n-3)` (program `A091142.P17986835963942788074`, by `A091142.P17986835963942788074.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A091142.P13231184796803822137

`ogf((1-2x^2)/(1-2x-4x^2+2x^3))`
-/

namespace A091142.P13231184796803822137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2] [1, -2, -4, 2] n

end

end A091142.P13231184796803822137

namespace A091142

/-- `ogf((1-2x^2)/(1-2x-4x^2+2x^3))` -/
def P13231184796803822137.Spec : Prop :=
  ∀ n, P13231184796803822137.a n = A091142 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13231184796803822137.correct : P13231184796803822137.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091142, Nat.add_sub_cancel, A091142.P13231184796803822137.a, A091142.P17986835963942788074.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091142

/-! ## A091142.P17986835963942788074

`2*a(n-1)+4*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=6`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091142

/-- `2*a(n-1)+4*a(n-2)-2*a(n-3)` -/
def P17986835963942788074.Spec : Prop :=
  ∀ n, P17986835963942788074.a n = A091142 (n + 1)

theorem P17986835963942788074.correct : P17986835963942788074.Spec := by
  intro n
  simp only [A091142, Nat.add_sub_cancel]

end A091142

/-! ## A091142.P11961714087000479018

`∑[A091141(n+1)-A091140(n+1)]+1`
-/

namespace A091142.P11961714087000479018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091141 (n + 1) - A091140 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A091142.P11961714087000479018

namespace A091142

/-- `∑[A091141(n+1)-A091140(n+1)]+1` -/
def P11961714087000479018.Spec : Prop :=
  ∀ n, P11961714087000479018.a n = A091142 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11961714087000479018.correct : P11961714087000479018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091142] [A091142.P11961714087000479018.f1, A091142.P11961714087000479018.a, A091142.P17986835963942788074.a] [A091140, A091140.P587042715601345519.a, A091141, A091141.P1282894558408962365.a]

end A091142

/-! ## A091142.P3079277499147755009

`Δ[A091140(n+1)]-A091141(n+1)`
-/

namespace A091142.P3079277499147755009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091140 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A091141 (n + 1)

end

end A091142.P3079277499147755009

namespace A091142

/-- `Δ[A091140(n+1)]-A091141(n+1)` -/
def P3079277499147755009.Spec : Prop :=
  ∀ n, P3079277499147755009.a n = A091142 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3079277499147755009.correct : P3079277499147755009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091142] [A091142.P3079277499147755009.f1, A091142.P3079277499147755009.a, A091142.P17986835963942788074.a] [A091140, A091140.P587042715601345519.a, A091141, A091141.P1282894558408962365.a]

end A091142

/-! ## A091142.P6699087125070740650

`A091140(n+2)-(A091141(n+1)+A091140(n+1))`
-/

namespace A091142.P6699087125070740650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091140 (n + 2) - (A091141 (n + 1) + A091140 (n + 1))

end

end A091142.P6699087125070740650

namespace A091142

/-- `A091140(n+2)-(A091141(n+1)+A091140(n+1))` -/
def P6699087125070740650.Spec : Prop :=
  ∀ n, P6699087125070740650.a n = A091142 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6699087125070740650.correct : P6699087125070740650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091142] [A091142.P6699087125070740650.a, A091142.P17986835963942788074.a] [A091140, A091140.P587042715601345519.a, A091141, A091141.P1282894558408962365.a]

end A091142

/-! ## A091142.P9669204192890112796

`A091140(n+3)%A091141(n+2)`
-/

namespace A091142.P9669204192890112796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091140 (n + 3)) (A091141 (n + 2))

end

end A091142.P9669204192890112796

namespace A091142

/-- `A091140(n+3)%A091141(n+2)` -/
def P9669204192890112796.Spec : Prop :=
  ∀ n, P9669204192890112796.a n = A091142 (n + 1)

end A091142

/-!
# A091143: Number of Pythagorean triples mod 2^n; i.e., number of solutions to x^2 + y^2 = z^2 mod 2^n.

The programs for A091143, the canonical program `A091143.P15692410574933453105` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091143 has offset 0).

The definition of A091143 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091143.P17267286184147598349

`ogf(1/(1-4x-8x^2+32x^3))`
-/

namespace A091143.P17267286184147598349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, -8, 32] n

end

end A091143.P17267286184147598349

namespace A091143

/-- `ogf(1/(1-4x-8x^2+32x^3))` -/
def P17267286184147598349.Spec : Prop :=
  ∀ n, P17267286184147598349.a n = A091143 n

/-- Found by the tactic `generating_function`. -/
theorem P17267286184147598349.correct : P17267286184147598349.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A091143, Nat.add_sub_cancel, A091143.P17267286184147598349.a, A091143.P15692410574933453105.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A091143

/-! ## A091143.P15692410574933453105

`4*a(n-1)+8*a(n-2)-32*a(n-3)` with `a(0)=1, a(1)=4, a(2)=24`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091143

/-- `4*a(n-1)+8*a(n-2)-32*a(n-3)` -/
def P15692410574933453105.Spec : Prop :=
  ∀ n, P15692410574933453105.a n = A091143 n

theorem P15692410574933453105.correct : P15692410574933453105.Spec := by
  intro n
  simp only [A091143]

end A091143

/-! ## A091143.P15483801780474811118

`4^n+8*a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A091143.P15483801780474811118
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 ^ n + 8 * a (n - 2)

end

end A091143.P15483801780474811118

namespace A091143

/-- `4^n+8*a(n-2)` -/
def P15483801780474811118.Spec : Prop :=
  ∀ n, (P15483801780474811118.a n : ℤ) = A091143 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15483801780474811118.correct : P15483801780474811118.Spec := by
  sequence_tactic Tactics.keepers_merged [A091143] [A091143.P15483801780474811118.a, A091143.P15692410574933453105.a] []

end A091143

/-! ## A091143.P11277196175756779639

`∑{#}[floor(n/2), 2^(2*n-#)]`
-/

namespace A091143.P11277196175756779639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ ((2 * n : ℤ) - (k : ℤ) : ℤ)

end

end A091143.P11277196175756779639

namespace A091143

/-- `∑{#}[floor(n/2), 2^(2*n-#)]` -/
def P11277196175756779639.Spec : Prop :=
  ∀ n, P11277196175756779639.a n = (A091143 n : ℚ)

end A091143

/-! ## A091143.P4739740926529292442

`2^n*A122746(n)`
-/

namespace A091143.P4739740926529292442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A122746 n

end

end A091143.P4739740926529292442

namespace A091143

/-- `2^n*A122746(n)` -/
def P4739740926529292442.Spec : Prop :=
  ∀ n, P4739740926529292442.a n = A091143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4739740926529292442.correct : P4739740926529292442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091143] [A091143.P4739740926529292442.a, A091143.P15692410574933453105.a] [A122746, A122746.P12132296288740603717.a]

end A091143

/-! ## A091143.P5716795654239855131

`2^n*A032085(n+2)`
-/

namespace A091143.P5716795654239855131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A032085 (n + 2)

end

end A091143.P5716795654239855131

namespace A091143

/-- `2^n*A032085(n+2)` -/
def P5716795654239855131.Spec : Prop :=
  ∀ n, P5716795654239855131.a n = A091143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5716795654239855131.correct : P5716795654239855131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091143] [A091143.P5716795654239855131.a, A091143.P15692410574933453105.a] [A032085, A032085.P11728261101407275475.a]

end A091143

/-! ## A091143.P610697179409479577

`(∏[gcd(2, n)]-1)*A094015(n)`
-/

namespace A091143.P610697179409479577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1) * A094015 n

end

end A091143.P610697179409479577

namespace A091143

/-- `(∏[gcd(2, n)]-1)*A094015(n)` -/
def P610697179409479577.Spec : Prop :=
  ∀ n, P610697179409479577.a n = A091143 n

end A091143

/-! ## A091143.P5790260004915177354

`2^(n-1)*A233411(n+2)`
-/

namespace A091143.P5790260004915177354
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A233411 (n + 2) : ℚ)

end

end A091143.P5790260004915177354

namespace A091143

/-- `2^(n-1)*A233411(n+2)` -/
def P5790260004915177354.Spec : Prop :=
  ∀ n, P5790260004915177354.a n = (A091143 n : ℚ)

end A091143

/-! ## A091143.P17047647397797299511

`2^(n-2)*A208901(n+3)`
-/

namespace A091143.P17047647397797299511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A208901 (n + 3) : ℚ)

end

end A091143.P17047647397797299511

namespace A091143

/-- `2^(n-2)*A208901(n+3)` -/
def P17047647397797299511.Spec : Prop :=
  ∀ n, P17047647397797299511.a n = (A091143 n : ℚ)

end A091143

/-! ## A091143.P14750531944441138909

`A004171(n)-A094015(n)`
-/

namespace A091143.P14750531944441138909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004171 n - A094015 n

end

end A091143.P14750531944441138909

namespace A091143

/-- `A004171(n)-A094015(n)` -/
def P14750531944441138909.Spec : Prop :=
  ∀ n, P14750531944441138909.a n = A091143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14750531944441138909.correct : P14750531944441138909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091143] [A091143.P14750531944441138909.a, A091143.P15692410574933453105.a] [A004171, A004171.P4825528214568774058.a, A094015, A094015.P9062174375745411170.a]

end A091143

/-! ## A091143.P14654769294748917439

`A052551(n)*A094015(n)`
-/

namespace A091143.P14654769294748917439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052551 n * A094015 n

end

end A091143.P14654769294748917439

namespace A091143

/-- `A052551(n)*A094015(n)` -/
def P14654769294748917439.Spec : Prop :=
  ∀ n, P14654769294748917439.a n = A091143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14654769294748917439.correct : P14654769294748917439.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091143] [A091143.P14654769294748917439.a, A091143.P15692410574933453105.a] [A052551, A052551.P12451787209951696191.a, A094015, A094015.P9062174375745411170.a]

end A091143

/-! ## A091143.P16308078607274096858

`A151821(n+1)*A354294(n)`
-/

namespace A091143.P16308078607274096858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151821 (n + 1) * A354294 n

end

end A091143.P16308078607274096858

namespace A091143

/-- `A151821(n+1)*A354294(n)` -/
def P16308078607274096858.Spec : Prop :=
  ∀ n, P16308078607274096858.a n = A091143 n

end A091143

/-! ## A091143.P12944360337421198689

`A122746(n)*A152166(2*n)`
-/

namespace A091143.P12944360337421198689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122746 n * A152166 (2 * n)

end

end A091143.P12944360337421198689

namespace A091143

/-- `A122746(n)*A152166(2*n)` -/
def P12944360337421198689.Spec : Prop :=
  ∀ n, P12944360337421198689.a n = A091143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12944360337421198689.correct : P12944360337421198689.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091143] [A091143.P12944360337421198689.a, A091143.P15692410574933453105.a] [A122746, A122746.P12132296288740603717.a, A152166, A152166.P11103362206813854241.a]

end A091143

/-! ## A091143.P16581369657134394586

`A052551(n)*A060546(3*n)`
-/

namespace A091143.P16581369657134394586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052551 n * A060546 (3 * n)

end

end A091143.P16581369657134394586

namespace A091143

/-- `A052551(n)*A060546(3*n)` -/
def P16581369657134394586.Spec : Prop :=
  ∀ n, P16581369657134394586.a n = A091143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16581369657134394586.correct : P16581369657134394586.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091143] [A091143.P16581369657134394586.a, A091143.P15692410574933453105.a] [A052551, A052551.P12451787209951696191.a, A060546, A060546.P1654444225821562750.a, A016116, A016116.P661627231399665482.a]

end A091143

/-! ## A091143.P5467517434466411439

`2*A000079(n)²-A094015(n)`
-/

namespace A091143.P5467517434466411439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000079 n ^ 2 - A094015 n

end

end A091143.P5467517434466411439

namespace A091143

/-- `2*A000079(n)²-A094015(n)` -/
def P5467517434466411439.Spec : Prop :=
  ∀ n, P5467517434466411439.a n = A091143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5467517434466411439.correct : P5467517434466411439.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091143] [A091143.P5467517434466411439.a, A091143.P15692410574933453105.a] [A000079, A000079.P10855139691139572931.a, A094015, A094015.P9062174375745411170.a]

end A091143

/-! ## A091143.P6825432583866876696

`A007179(n+1)*A007179(n+2)`
-/

namespace A091143.P6825432583866876696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007179 (n + 1) * A007179 (n + 2)

end

end A091143.P6825432583866876696

namespace A091143

/-- `A007179(n+1)*A007179(n+2)` -/
def P6825432583866876696.Spec : Prop :=
  ∀ n, P6825432583866876696.a n = A091143 n

end A091143

/-! ## A091143.P8335711894519569136

`A000079(2*n+1)-A094015(n)`
-/

namespace A091143.P8335711894519569136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * n + 1) - A094015 n

end

end A091143.P8335711894519569136

namespace A091143

/-- `A000079(2*n+1)-A094015(n)` -/
def P8335711894519569136.Spec : Prop :=
  ∀ n, P8335711894519569136.a n = A091143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8335711894519569136.correct : P8335711894519569136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091143] [A091143.P8335711894519569136.a, A091143.P15692410574933453105.a] [A000079, A000079.P10855139691139572931.a, A094015, A094015.P9062174375745411170.a]

end A091143

/-! ## A091143.P9792928976133460514

`A122746(n)*A131572(2*n+1)`
-/

namespace A091143.P9792928976133460514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122746 n * A131572 (2 * n + 1)

end

end A091143.P9792928976133460514

namespace A091143

/-- `A122746(n)*A131572(2*n+1)` -/
def P9792928976133460514.Spec : Prop :=
  ∀ n, P9792928976133460514.a n = A091143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9792928976133460514.correct : P9792928976133460514.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091143] [A091143.P9792928976133460514.a, A091143.P15692410574933453105.a] [A122746, A122746.P12132296288740603717.a, A131572, A131572.P9577111679709135137.a]

end A091143

/-! ## A091143.P9127852277746881682

`A122746(n)*A164073(2*n+1)`
-/

namespace A091143.P9127852277746881682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122746 n * A164073 (2 * n + 1)

end

end A091143.P9127852277746881682

namespace A091143

/-- `A122746(n)*A164073(2*n+1)` -/
def P9127852277746881682.Spec : Prop :=
  ∀ n, P9127852277746881682.a n = A091143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9127852277746881682.correct : P9127852277746881682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091143] [A091143.P9127852277746881682.a, A091143.P15692410574933453105.a] [A122746, A122746.P12132296288740603717.a, A164073, A164073.P6166109323877883918.a]

end A091143

/-! ## A091143.P10775132544897706883

`A032085(n+2)*A060546(2*n)`
-/

namespace A091143.P10775132544897706883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032085 (n + 2) * A060546 (2 * n)

end

end A091143.P10775132544897706883

namespace A091143

/-- `A032085(n+2)*A060546(2*n)` -/
def P10775132544897706883.Spec : Prop :=
  ∀ n, P10775132544897706883.a n = A091143 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10775132544897706883.correct : P10775132544897706883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091143] [A091143.P10775132544897706883.a, A091143.P15692410574933453105.a] [A032085, A032085.P11728261101407275475.a, A060546, A060546.P1654444225821562750.a, A016116, A016116.P661627231399665482.a]

end A091143

/-!
# A091144: a(n) = binomial(n^2, n)/(1+(n-1)*n).

The programs for A091144, the canonical program `A091144.P15605289047946874653` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091144 has offset 0).

The definition of A091144 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091144.P15605289047946874653

`C(n², n)/(1+(n-1)*n)`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091144

/-- `C(n², n)/(1+(n-1)*n)` -/
def P15605289047946874653.Spec : Prop :=
  ∀ n, P15605289047946874653.a n = (A091144 n : ℚ)

end A091144

/-! ## A091144.P13288784331425680036

`A014062(n)/A002061(n)`
-/

namespace A091144.P13288784331425680036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014062 n : ℚ) / (A002061 n : ℚ)

end

end A091144.P13288784331425680036

namespace A091144

/-- `A014062(n)/A002061(n)` -/
def P13288784331425680036.Spec : Prop :=
  ∀ n, P13288784331425680036.a n = (A091144 n : ℚ)

end A091144

/-! ## A091144.P3219198731028086096

`A014062(n)/sqrt(A058031(n))`
-/

namespace A091144.P3219198731028086096
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A014062 n : ℝ) / Real.sqrt (A058031 n : ℝ)

end

end A091144.P3219198731028086096

namespace A091144

/-- `A014062(n)/sqrt(A058031(n))` -/
def P3219198731028086096.Spec : Prop :=
  ∀ n, P3219198731028086096.a n = (A091144 n : ℝ)

end A091144

/-! ## A091144.P6752863811190001142

`2*A014062(n)/A051890(n)`
-/

namespace A091144.P6752863811190001142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A014062 n : ℚ) / (A051890 n : ℚ))

end

end A091144.P6752863811190001142

namespace A091144

/-- `2*A014062(n)/A051890(n)` -/
def P6752863811190001142.Spec : Prop :=
  ∀ n, P6752863811190001142.a n = (A091144 n : ℚ)

end A091144

/-! ## A091144.P9903140059421663436

`A070914(2*n²)`
-/

namespace A091144.P9903140059421663436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070914 (2 * n ^ 2)

end

end A091144.P9903140059421663436

namespace A091144

/-- `A070914(2*n²)` -/
def P9903140059421663436.Spec : Prop :=
  ∀ n, P9903140059421663436.a n = A091144 n

end A091144

/-!
# A091145: Number of cusped nonorientable hyperbolic 3-manifolds obtained from n ideal tetrahedra.

The programs for A091145, there is no canonical definition to state claims against.
-/

/-! ## A091145.P12091609407088389897

`A092304(n+1)-A091108(n+1)`
-/

namespace A091145.P12091609407088389897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092304 (n + 1) - A091108 (n + 1)

end

end A091145.P12091609407088389897

/-! ## A091145.P6434228227920531530

`A060715(A345334(2*n+5)+A326002(n))`
-/

namespace A091145.P6434228227920531530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060715 (A345334 (2 * n + 5) + A326002 n).toNat

end

end A091145.P6434228227920531530

/-!
# A091146: a(n) = ceiling((n - sqrt(n))^n).

The programs for A091146, there is no canonical definition to state claims against.
-/

/-! ## A091146.P13601016468406386064

`ceil((n-sqrt(n))^n)`
-/

namespace A091146.P13601016468406386064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℝ) - Real.sqrt (n : ℝ)) ^ n⌉

end

end A091146.P13601016468406386064

/-! ## A091146.P16331224744400562169

`A000010(a(n-2)^n)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=3, a(4)=16`
-/

namespace A091146.P16331224744400562169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 3, 16] fun n a =>
  A000010 (a (n - 2) ^ n).toNat

end

end A091146.P16331224744400562169

/-!
# A091147: Expansion of (1-x-sqrt(1-2*x-15*x^2))/(8*x^2).

The programs for A091147, the canonical program `A091147.P12961140139336904514` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091147 has offset 0).

The definition of A091147 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091147.P12961140139336904514

`((2*n+1)*a(n-1)-15*(1-n)*a(n-2))/(n+2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091147

/-- `((2*n+1)*a(n-1)-15*(1-n)*a(n-2))/(n+2)` -/
def P12961140139336904514.Spec : Prop :=
  ∀ n, P12961140139336904514.a n = (A091147 n : ℚ)

end A091147

/-! ## A091147.P3910523455504948456

`A014433(n+1)/4`
-/

namespace A091147.P3910523455504948456
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014433 (n + 1) : ℚ) / 4

end

end A091147.P3910523455504948456

namespace A091147

/-- `A014433(n+1)/4` -/
def P3910523455504948456.Spec : Prop :=
  ∀ n, P3910523455504948456.a n = (A091147 n : ℚ)

end A091147

/-! ## A091147.P3824563631426012009

`Δ[∑[A014433(n)]/4]`
-/

namespace A091147.P3824563631426012009
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014433 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A091147.P3824563631426012009

namespace A091147

/-- `Δ[∑[A014433(n)]/4]` -/
def P3824563631426012009.Spec : Prop :=
  ∀ n, P3824563631426012009.a n = (A091147 n : ℚ)

end A091147

/-! ## A091147.P4057427732781174671

`A098520(n+1)/(n+1)`
-/

namespace A091147.P4057427732781174671
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098520 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A091147.P4057427732781174671

namespace A091147

/-- `A098520(n+1)/(n+1)` -/
def P4057427732781174671.Spec : Prop :=
  ∀ n, P4057427732781174671.a n = (A091147 n : ℚ)

end A091147

/-! ## A091147.P9360455606693864693

`A344557(∑[n])`
-/

namespace A091147.P9360455606693864693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344557 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A091147.P9360455606693864693

namespace A091147

/-- `A344557(∑[n])` -/
def P9360455606693864693.Spec : Prop :=
  ∀ n, P9360455606693864693.a n = A091147 n

end A091147

/-! ## A091147.P6229265663094524980

`∑{#}[n, (-1)^(n-#)*C(n, #)*A129400(#)]`
-/

namespace A091147.P6229265663094524980
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A129400 k : ℚ)

end

end A091147.P6229265663094524980

namespace A091147

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A129400(#)]` -/
def P6229265663094524980.Spec : Prop :=
  ∀ n, P6229265663094524980.a n = (A091147 n : ℚ)

end A091147

/-! ## A091147.P11893707072017450289

`A306684(2*n+∑[n+3]+7)`
-/

namespace A091147.P11893707072017450289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306684 (2 * n + (∑ j ∈ Finset.range (n + 1), f1 j + 7))

end

end A091147.P11893707072017450289

namespace A091147

/-- `A306684(2*n+∑[n+3]+7)` -/
def P11893707072017450289.Spec : Prop :=
  ∀ n, P11893707072017450289.a n = A091147 n

end A091147

/-! ## A091147.P627262946298781712

`A084604(A028387(n))/(n+1)`
-/

namespace A091147.P627262946298781712
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084604 (A028387 n).toNat : ℚ) / (n + 1 : ℚ)

end

end A091147.P627262946298781712

namespace A091147

/-- `A084604(A028387(n))/(n+1)` -/
def P627262946298781712.Spec : Prop :=
  ∀ n, P627262946298781712.a n = (A091147 n : ℚ)

end A091147

/-!
# A091148: Expansion of (1-x-sqrt(1-2x-19x^2))/(10x^2).

The programs for A091148, the canonical program `A091148.P9253221120876796197` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091148 has offset 0).

The definition of A091148 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 119 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091148.P6041956236212697396

`A014434(n+1)/5`
-/

namespace A091148.P6041956236212697396
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014434 (n + 1) : ℚ) / 5

end

end A091148.P6041956236212697396

namespace A091148

/-- `A014434(n+1)/5` -/
def P6041956236212697396.Spec : Prop :=
  ∀ n, P6041956236212697396.a n = (A091148 n : ℚ)

end A091148

/-! ## A091148.P9253221120876796197

`∑{#}[n, (-1)^(n-#)*C(n, #)*A249925(#)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A091148

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A249925(#)]` -/
def P9253221120876796197.Spec : Prop :=
  ∀ n, P9253221120876796197.a n = (A091148 n : ℚ)

end A091148

/-! ## A091148.P15509631911450252727

`A306684(A055999(n+3))`
-/

namespace A091148.P15509631911450252727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306684 (A055999 (n + 3)).toNat

end

end A091148.P15509631911450252727

namespace A091148

/-- `A306684(A055999(n+3))` -/
def P15509631911450252727.Spec : Prop :=
  ∀ n, P15509631911450252727.a n = A091148 n

end A091148

/-!
# A091149: Expansion of (1 - x - sqrt(1 - 2*x - 23*x^2))/(12*x^2).

The programs for A091149, there is no canonical definition to state claims against.
-/

/-! ## A091149.P6587903084115642942

`A014435(n+1)/6`
-/

namespace A091149.P6587903084115642942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014435 (n + 1) : ℚ) / 6

end

end A091149.P6587903084115642942

/-! ## A091149.P14953062405386540538

`a(n-1)*ratio[A014435(n)]` with `a(0)=1`
-/

namespace A091149.P14953062405386540538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014435 n

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A091149.P14953062405386540538

/-! ## A091149.P5753358959358849505

`A306684(A055999(n+4)-1)`
-/

namespace A091149.P5753358959358849505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306684 (A055999 (n + 4) - 1).toNat

end

end A091149.P5753358959358849505

/-!
# A091150: Triangle, read by rows, where the n-th row lists the coefficients of the polynomial of degree n that generates the n-th diagonal of this sequence.

The programs for A091150, there is no canonical definition to state claims against.
-/

/-! ## A091150.P4030273318334157249

`A091351(n)-A133010(A091351(n))`
-/

namespace A091150.P4030273318334157249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091351 n - A133010 (A091351 n).toNat

end

end A091150.P4030273318334157249

/-! ## A091150.P237569304312424004

`A091351(n)-A124761(A069777(n))`
-/

namespace A091150.P237569304312424004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091351 n - A124761 (A069777 n).toNat

end

end A091150.P237569304312424004

/-! ## A091150.P12584269353296844186

`A091351(n)-A185044(A370890(n))`
-/

namespace A091150.P12584269353296844186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091351 n - A185044 (A370890 n).toNat

end

end A091150.P12584269353296844186

/-! ## A091150.P9054809921047921899

`A091351(n)+A010815(A005935(n+2))`
-/

namespace A091150.P9054809921047921899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091351 n + A010815 (A005935 (n + 2)).toNat

end

end A091150.P9054809921047921899

/-!
# A091151: Row sums of triangle A091150, in which the n-th row lists the coefficients of the polynomial of degree n that generates the n-th diagonal.

The programs for A091151, there is no canonical definition to state claims against.
-/

/-! ## A091151.P9540655814076815849

`∑{#}[n, A091150(C(n+1, 2)+#)]`
-/

namespace A091151.P9540655814076815849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A091150 (Nat.choose (n + 1) 2 + k)

end

end A091151.P9540655814076815849

/-! ## A091151.P11449132262564279080

`record[ratio[A091150(n)]]`
-/

namespace A091151.P11449132262564279080
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091150 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091151.P11449132262564279080

/-! ## A091151.P12008144211963018941

`A091150(∑[n+1]+1)`
-/

namespace A091151.P12008144211963018941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091150 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A091151.P12008144211963018941

/-! ## A091151.P808442364669836715

`record[A091150(A038722(n+1)+1)]`
-/

namespace A091151.P808442364669836715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091150 (A038722 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091151.P808442364669836715

/-! ## A091151.P14943821938445190081

`record[A091150(n+1)/A007318(n)]`
-/

namespace A091151.P14943821938445190081
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091150 (n + 1) : ℚ) / (A007318 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091151.P14943821938445190081

/-!
# A091152: Second column of triangle A091150, in which the n-th row lists the coefficients of the polynomial of degree n that generates the n-th diagonal.

The programs for A091152, there is no canonical definition to state claims against.
-/

/-! ## A091152.P7044790953472449021

`∑{#}[n, A091150(C(n+1, 2)+#)*2^#]`
-/

namespace A091152.P7044790953472449021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A091150 (Nat.choose (n + 1) 2 + k) * (2 ^ k : ℤ)

end

end A091152.P7044790953472449021

/-! ## A091152.P9848560975759884165

`A091150(∑[n+2]+3)`
-/

namespace A091152.P9848560975759884165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091150 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A091152.P9848560975759884165

/-! ## A091152.P678188865060562241

`record[A091150(A005369(2*n)*(n+2))]`
-/

namespace A091152.P678188865060562241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091150 (A005369 (2 * n) * (n + 2 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091152.P678188865060562241

/-! ## A091152.P2156686646629482953

`record[A091150(A133263(A008611(n)))]`
-/

namespace A091152.P2156686646629482953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091150 (A133263 (A008611 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091152.P2156686646629482953

/-! ## A091152.P14547557301829283273

`record[A091150(A133263(A057979(n)))]`
-/

namespace A091152.P14547557301829283273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091150 (A133263 (A057979 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091152.P14547557301829283273

/-!
# A091153: Third column of triangle A091150, in which the n-th row lists the coefficients of the polynomial of degree n that generates the n-th diagonal.

The programs for A091153, there is no canonical definition to state claims against.
-/

/-! ## A091153.P11794157589912212040

`∑{#}[n, A091150(C(n+1, 2)+#)*3^#]`
-/

namespace A091153.P11794157589912212040
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A091150 (Nat.choose (n + 1) 2 + k) * (3 ^ k : ℤ)

end

end A091153.P11794157589912212040

/-! ## A091153.P2487803488729931616

`A091150(A167614(n+2))`
-/

namespace A091153.P2487803488729931616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091150 (A167614 (n + 2)).toNat

end

end A091153.P2487803488729931616

/-! ## A091153.P9478334520187076546

`record[root(A091150(n+5), A091150(n+1))]`
-/

namespace A091153.P9478334520187076546
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A091150 (n + 5) : ℝ) ^ (1 / (A091150 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091153.P9478334520187076546

/-! ## A091153.P12887276792370216351

`record[A091150(A167614(A286552(n)))]`
-/

namespace A091153.P12887276792370216351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091150 (A167614 (A286552 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091153.P12887276792370216351

/-!
# A091154: Numerator of Maclaurin expansion of (t*sqrt(t^2+1) + arcsinh(t))/2, the arc length of Archimedes' spiral.

The programs for A091154, the canonical program `A091154.P3915821087696335756` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091154 has offset 1).

The definition of A091154 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 175 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091154.P3915821087696335756

`A002596(n)/(2*n+1)*A056617(n)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A091154

/-- `A002596(n)/(2*n+1)*A056617(n)` -/
def P3915821087696335756.Spec : Prop :=
  ∀ n, P3915821087696335756.a n = (A091154 (n + 1) : ℚ)

end A091154

/-! ## A091154.P17436711907041901395

`A002596(n)/gcd(A002596(n), A247328(n+1))`
-/

namespace A091154.P17436711907041901395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002596 n : ℚ) / (Int.gcd (A002596 n) (A247328 (n + 1)) : ℚ)

end

end A091154.P17436711907041901395

namespace A091154

/-- `A002596(n)/gcd(A002596(n), A247328(n+1))` -/
def P17436711907041901395.Spec : Prop :=
  ∀ n, P17436711907041901395.a n = (A091154 (n + 1) : ℚ)

end A091154

/-! ## A091154.P4197856243679163097

`A055786(n)/A009001(A004273(n))`
-/

namespace A091154.P4197856243679163097
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055786 n : ℚ) / (A009001 (A004273 n).toNat : ℚ)

end

end A091154.P4197856243679163097

namespace A091154

/-- `A055786(n)/A009001(A004273(n))` -/
def P4197856243679163097.Spec : Prop :=
  ∀ n, P4197856243679163097.a n = (A091154 (n + 1) : ℚ)

end A091154

/-! ## A091154.P4676517085872146431

`A002596(n)/A001790(n)*A055786(n)`
-/

namespace A091154.P4676517085872146431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002596 n : ℚ) / (A001790 n : ℚ) * (A055786 n : ℚ)

end

end A091154.P4676517085872146431

namespace A091154

/-- `A002596(n)/A001790(n)*A055786(n)` -/
def P4676517085872146431.Spec : Prop :=
  ∀ n, P4676517085872146431.a n = (A091154 (n + 1) : ℚ)

end A091154

/-! ## A091154.P11899357775336647831

`A002596(n)/gcd(A001790(n), A005408(n))`
-/

namespace A091154.P11899357775336647831
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002596 n : ℚ) / (Int.gcd (A001790 n) (A005408 n) : ℚ)

end

end A091154.P11899357775336647831

namespace A091154

/-- `A002596(n)/gcd(A001790(n), A005408(n))` -/
def P11899357775336647831.Spec : Prop :=
  ∀ n, P11899357775336647831.a n = (A091154 (n + 1) : ℚ)

end A091154

/-!
# A091157: Primes occurring in the sequence 3, 1, 4, 5, 9, 14, 23, ... (A000285 prefixed with 3).

The programs for A091157, there is no canonical definition to state claims against.
-/

/-! ## A091157.P15826363837813170123

`A104449(A091158(n+1)-1)`
-/

namespace A091157.P15826363837813170123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 (A091158 (n + 1) - 1).toNat

end

end A091157.P15826363837813170123

/-! ## A091157.P12468119239917087518

`p?[a(n-1)+a(n-2)]` with `a(0)=3, a(1)=1`
-/

namespace A091157.P12468119239917087518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 1] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A091157.P12468119239917087518

/-! ## A091157.P11079310495075933901

`p?[a(n-1)-floor(-a(n-2))]` with `a(0)=3, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A091157.P11079310495075933901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091157.P11079310495075933901

/-! ## A091157.P9606026054607698883

`p?[a(n-1)-ceil(-a(n-2))]` with `a(0)=3, a(1)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A091157.P9606026054607698883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091157.P9606026054607698883

/-! ## A091157.P9741777384772943263

`p?[a(n-1)-round(-a(n-2))]` with `a(0)=3, a(1)=1`

`round` is left out, it is the identity on integers.
-/

namespace A091157.P9741777384772943263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091157.P9741777384772943263

/-!
# A091161: Number of primes of the form 12k + 1 less than 10^n.

The programs for A091161, there is no canonical definition to state claims against.
-/

/-! ## A091161.P8399586969747880592

`A091098(n+1)-A091162(n+1)`
-/

namespace A091161.P8399586969747880592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) - A091162 (n + 1)

end

end A091161.P8399586969747880592

/-! ## A091161.P9210204044366327837

`A091115(n+1)-A091163(n+1)`
-/

namespace A091161.P9210204044366327837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091115 (n + 1) - A091163 (n + 1)

end

end A091161.P9210204044366327837

/-! ## A091161.P1398875468219053777

`A091115(n+1)%record[A091163(A304101(n))]`
-/

namespace A091161.P1398875468219053777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091163 (A304101 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091115 (n + 1)) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A091161.P1398875468219053777

/-! ## A091161.P15321693555471904633

`A091098(A000027(n+1))%A091162(n+1)`
-/

namespace A091161.P15321693555471904633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091098 (A000027 (n + 1)).toNat) (A091162 (n + 1))

end

end A091161.P15321693555471904633

/-! ## A091161.P5918655081821451902

`A091115(A000027(n+1))%A091163(n+1)`
-/

namespace A091161.P5918655081821451902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091115 (A000027 (n + 1)).toNat) (A091163 (n + 1))

end

end A091161.P5918655081821451902

/-!
# A091162: Number of primes of the form 12k + 5 less than 10^n.

The programs for A091162, there is no canonical definition to state claims against.
-/

/-! ## A091162.P10782529249627794732

`A091098(n+1)-A091161(n+1)`
-/

namespace A091162.P10782529249627794732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) - A091161 (n + 1)

end

end A091162.P10782529249627794732

/-! ## A091162.P5679478507082620096

`A091119(n+1)-A091164(n+1)`
-/

namespace A091162.P5679478507082620096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091119 (n + 1) - A091164 (n + 1)

end

end A091162.P5679478507082620096

/-! ## A091162.P4931347477042272087

`A091098(n+1)+A057428(n)*A091161(n+1)`
-/

namespace A091162.P4931347477042272087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) + A057428 n * A091161 (n + 1)

end

end A091162.P4931347477042272087

/-! ## A091162.P3702674053941496729

`A091098(n+1)+A091163(n+1)-A091115(n+1)`
-/

namespace A091162.P3702674053941496729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) + (A091163 (n + 1) - A091115 (n + 1))

end

end A091162.P3702674053941496729

/-! ## A091162.P17765950550860221900

`A091163(n+1)+A091119(n+1)+1-A091099(n+1)`
-/

namespace A091162.P17765950550860221900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091163 (n + 1) + (A091119 (n + 1) + 1) - A091099 (n + 1)

end

end A091162.P17765950550860221900

/-!
# A091163: Number of primes of the form 12k + 7 less than 10^n.

The programs for A091163, there is no canonical definition to state claims against.
-/

/-! ## A091163.P15564379062701934954

`A091115(n+1)-A091161(n+1)`
-/

namespace A091163.P15564379062701934954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091115 (n + 1) - A091161 (n + 1)

end

end A091163.P15564379062701934954

/-! ## A091163.P5004580916261681818

`A091099(n+1)-(A091164(n+1)+1)`
-/

namespace A091163.P5004580916261681818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091099 (n + 1) - (A091164 (n + 1) + 1)

end

end A091163.P5004580916261681818

/-! ## A091163.P16777912397181290634

`A091115(n+1)+A057428(n)*A091161(n+1)`
-/

namespace A091163.P16777912397181290634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091115 (n + 1) + A057428 n * A091161 (n + 1)

end

end A091163.P16777912397181290634

/-! ## A091163.P16924611075464799177

`A091115(n+1)+A091162(n+1)-A091098(n+1)`
-/

namespace A091163.P16924611075464799177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091115 (n + 1) + (A091162 (n + 1) - A091098 (n + 1))

end

end A091163.P16924611075464799177

/-! ## A091163.P11996217428270443001

`A006880(n+1)%(A091119(n+1)+2)-A091161(n+1)`
-/

namespace A091163.P11996217428270443001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006880 (n + 1)) (A091119 (n + 1) + 2) - A091161 (n + 1)

end

end A091163.P11996217428270443001

/-!
# A091164: Number of primes of the form 12k + 11 less than 10^n.

The programs for A091164, there is no canonical definition to state claims against.
-/

/-! ## A091164.P6398264043532502

`A091119(n+1)-A091162(n+1)`
-/

namespace A091164.P6398264043532502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091119 (n + 1) - A091162 (n + 1)

end

end A091164.P6398264043532502

/-! ## A091164.P3341454827308050916

`A091099(n+1)-(A091163(n+1)+1)`
-/

namespace A091164.P3341454827308050916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091099 (n + 1) - (A091163 (n + 1) + 1)

end

end A091164.P3341454827308050916

/-! ## A091164.P14273967214523402112

`A091119(n+1)+A091161(n+1)-A091098(n+1)`
-/

namespace A091164.P14273967214523402112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091119 (n + 1) + (A091161 (n + 1) - A091098 (n + 1))

end

end A091164.P14273967214523402112

/-! ## A091164.P4864518774464888584

`A091098(n+1)+A093153(n+1)-A091163(n+1)`
-/

namespace A091164.P4864518774464888584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091098 (n + 1) + (A093153 (n + 1) - A091163 (n + 1))

end

end A091164.P4864518774464888584

/-! ## A091164.P10141389040023245880

`A006880(n+1)-2-A091115(n+1)-A091162(n+1)`
-/

namespace A091164.P10141389040023245880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 (n + 1) - 2 - A091115 (n + 1) - A091162 (n + 1)

end

end A091164.P10141389040023245880

/-!
# A091165: Number of primes of the form 30k + 1 less than 10^n.

The programs for A091165, there is no canonical definition to state claims against.
-/

/-! ## A091165.P6943229893223131959

`A073505(n+1)-A091167(n+1)`
-/

namespace A091165.P6943229893223131959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073505 (n + 1) - A091167 (n + 1)

end

end A091165.P6943229893223131959

/-! ## A091165.P18379901530943207878

`∑[A087630(n+1)]-A091167(n+1)`
-/

namespace A091165.P18379901530943207878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087630 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A091167 (n + 1)

end

end A091165.P18379901530943207878

/-!
# A091166: Number of primes of the form 30k + 7 less than 10^n.

The programs for A091166, there is no canonical definition to state claims against.
-/

/-! ## A091166.P14699845111582786418

`A073507(n+1)-A091169(n+1)`
-/

namespace A091166.P14699845111582786418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073507 (n + 1) - A091169 (n + 1)

end

end A091166.P14699845111582786418

/-! ## A091166.P9758578289306772724

`A091117(n+1)-(A091169(n+1)+1)`
-/

namespace A091166.P9758578289306772724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091117 (n + 1) - (A091169 (n + 1) + 1)

end

end A091166.P9758578289306772724

/-! ## A091166.P3673699247977194782

`A073507(n+1)+A057428(n)*A091169(n+1)`
-/

namespace A091166.P3673699247977194782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073507 (n + 1) + A057428 n * A091169 (n + 1)

end

end A091166.P3673699247977194782

/-! ## A091166.P14207658948648575073

`∑[A087632(n+1)]-A091169(n+1)`
-/

namespace A091166.P14207658948648575073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087632 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A091169 (n + 1)

end

end A091166.P14207658948648575073

/-!
# A091167: Number of primes of the form 30k + 11 less than 10^n.

The programs for A091167, there is no canonical definition to state claims against.
-/

/-! ## A091167.P9163521860435533062

`A073505(n+1)-A091165(n+1)`
-/

namespace A091167.P9163521860435533062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073505 (n + 1) - A091165 (n + 1)

end

end A091167.P9163521860435533062

/-! ## A091167.P8398821071950106249

`∑[A087630(n+1)]-A091165(n+1)`
-/

namespace A091167.P8398821071950106249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087630 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A091165 (n + 1)

end

end A091167.P8398821071950106249

/-! ## A091167.P4250771597028130812

`A091166(n+1)-A326702(A000079(n))`
-/

namespace A091167.P4250771597028130812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091166 (n + 1) - A326702 (A000079 n).toNat

end

end A091167.P4250771597028130812

/-!
# A091168: Number of primes of the form 30k + 13 less than 10^n.

The programs for A091168, there is no canonical definition to state claims against.
-/

/-! ## A091168.P16809519519034348262

`A073506(n+1)-(A091171(n+1)+1)`
-/

namespace A091168.P16809519519034348262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073506 (n + 1) - (A091171 (n + 1) + 1)

end

end A091168.P16809519519034348262

/-! ## A091168.P6424622361184430734

`∑[A087631(n+1)]-(A091171(n+1)+1)`
-/

namespace A091168.P6424622361184430734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087631 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A091171 (n + 1) + 1)

end

end A091168.P6424622361184430734

/-!
# A091169: Number of primes of the form 30k + 17 less than 10^n.

The programs for A091169, there is no canonical definition to state claims against.
-/

/-! ## A091169.P5114179348555041372

`A073507(n+1)-A091166(n+1)`
-/

namespace A091169.P5114179348555041372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073507 (n + 1) - A091166 (n + 1)

end

end A091169.P5114179348555041372

/-! ## A091169.P12587753871638168752

`A091117(n+1)-(A091166(n+1)+1)`
-/

namespace A091169.P12587753871638168752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091117 (n + 1) - (A091166 (n + 1) + 1)

end

end A091169.P12587753871638168752

/-! ## A091169.P1414887555159030777

`∑[A087632(n+1)]-A091166(n+1)`
-/

namespace A091169.P1414887555159030777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087632 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A091166 (n + 1)

end

end A091169.P1414887555159030777

/-!
# A091170: Number of primes of the form 30k + 19 less than 10^n.

The programs for A091170, there is no canonical definition to state claims against.
-/

/-! ## A091170.P618943472900510669

`A073508(n+1)-A091172(n+1)`
-/

namespace A091170.P618943472900510669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073508 (n + 1) - A091172 (n + 1)

end

end A091170.P618943472900510669

/-! ## A091170.P6458316592139037451

`A073508(n+1)+A057428(n)*A091172(n+1)`
-/

namespace A091170.P6458316592139037451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073508 (n + 1) + A057428 n * A091172 (n + 1)

end

end A091170.P6458316592139037451

/-! ## A091170.P15887577419681069888

`∑[A087633(n+1)]-A091172(n+1)`
-/

namespace A091170.P15887577419681069888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087633 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A091172 (n + 1)

end

end A091170.P15887577419681069888

/-!
# A091171: Number of primes of the form 30k + 23 less than 10^n.

The programs for A091171, there is no canonical definition to state claims against.
-/

/-! ## A091171.P2609846100869859514

`A073506(n+1)-(A091168(n+1)+1)`
-/

namespace A091171.P2609846100869859514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073506 (n + 1) - (A091168 (n + 1) + 1)

end

end A091171.P2609846100869859514

/-! ## A091171.P13928769977963370215

`∑[A087631(n+1)]-(A091168(n+1)+1)`
-/

namespace A091171.P13928769977963370215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087631 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A091168 (n + 1) + 1)

end

end A091171.P13928769977963370215

/-!
# A091172: Number of primes of the form 30k + 29 less than 10^n.

The programs for A091172, there is no canonical definition to state claims against.
-/

/-! ## A091172.P244636240433041185

`A073508(n+1)-A091170(n+1)`
-/

namespace A091172.P244636240433041185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073508 (n + 1) - A091170 (n + 1)

end

end A091172.P244636240433041185

/-! ## A091172.P17997969743619443588

`A073508(n+1)+A057428(n)*A091170(n+1)`
-/

namespace A091172.P17997969743619443588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073508 (n + 1) + A057428 n * A091170 (n + 1)

end

end A091172.P17997969743619443588

/-! ## A091172.P8822032568053099542

`∑[A087633(n+1)]-A091170(n+1)`
-/

namespace A091172.P8822032568053099542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087633 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A091170 (n + 1)

end

end A091172.P8822032568053099542

/-!
# A091173: Triangle, read by rows, where the n-th row lists the coefficients of the polynomial of degree n, with root -1, that generates the n-th diagonal of this sequence.

The programs for A091173, there is no canonical definition to state claims against.
-/

/-! ## A091173.P11548815592052887904

`A319951(A126970(n)+A124445(n))`
-/

namespace A091173.P11548815592052887904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319951 (A126970 n + A124445 n).toNat

end

end A091173.P11548815592052887904

/-! ## A091173.P8587432819212677424

`A048766(A110877(n)*A186366(n+1))`
-/

namespace A091173.P8587432819212677424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A110877 n * A186366 (n + 1)).toNat

end

end A091173.P8587432819212677424

/-! ## A091173.P418891174171554295

`A089762(A118024(n))*A125790(n)`
-/

namespace A091173.P418891174171554295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089762 (A118024 n).toNat * A125790 n

end

end A091173.P418891174171554295

/-!
# A091174: Leftmost column of triangle A091173, in which the n-th row lists the coefficients of the polynomial that generates the n-th diagonal.

The programs for A091174, there is no canonical definition to state claims against.
-/

/-! ## A091174.P1194843778957444800

`A091173(∑[n])`
-/

namespace A091174.P1194843778957444800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091173 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A091174.P1194843778957444800

/-! ## A091174.P16706711857103201502

`A096182(A057649(n))`
-/

namespace A091174.P16706711857103201502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096182 (A057649 n).toNat

end

end A091174.P16706711857103201502

/-! ## A091174.P13189704717903238258

`A026834(A360232(n))`
-/

namespace A091174.P13189704717903238258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026834 (A360232 n).toNat

end

end A091174.P13189704717903238258

/-! ## A091174.P7218074934941776819

`A350425(A352018(n))`
-/

namespace A091174.P7218074934941776819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350425 (A352018 n).toNat

end

end A091174.P7218074934941776819

/-!
# A091175: Row sums of triangle A091173, in which the n-th row lists the coefficients of the polynomial that generates the n-th diagonal.

The programs for A091175, there is no canonical definition to state claims against.
-/

/-! ## A091175.P103633599189553058

`A091173(∑[n+1]+1)`
-/

namespace A091175.P103633599189553058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091173 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A091175.P103633599189553058

/-! ## A091175.P11173353031286660534

`record[A091173(A056536(n+1))]`
-/

namespace A091175.P11173353031286660534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091173 (A056536 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091175.P11173353031286660534

/-! ## A091175.P508410188224673812

`record[A091173(n)/A036073(n)]`
-/

namespace A091175.P508410188224673812
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091173 n : ℚ) / (A036073 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091175.P508410188224673812

/-! ## A091175.P11344029449237075940

`record[A091173(n+2)/A091173(n)]`
-/

namespace A091175.P11344029449237075940
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091173 (n + 2) : ℚ) / (A091173 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091175.P11344029449237075940

/-!
# A091176: Numbers n such that prime(n) is of the form 2*k^2 - 1.

The programs for A091176, the canonical program `A091176.P14351759321267290959` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091176 has offset 1).

The definition of A091176 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091176.P14351759321267290959

`A278114(A066049(n+1))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A091176

/-- `A278114(A066049(n+1))` -/
def P14351759321267290959.Spec : Prop :=
  ∀ n, P14351759321267290959.a n = A091176 (n + 1)

theorem P14351759321267290959.correct : P14351759321267290959.Spec := by
  intro n
  simp only [A091176, Nat.add_sub_cancel]

end A091176

/-! ## A091176.P16289523799831395936

`A160698(n+2)+A130706(n+1)`
-/

namespace A091176.P16289523799831395936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160698 (n + 2) + A130706 (n + 1)

end

end A091176.P16289523799831395936

namespace A091176

/-- `A160698(n+2)+A130706(n+1)` -/
def P16289523799831395936.Spec : Prop :=
  ∀ n, P16289523799831395936.a n = A091176 (n + 1)

end A091176

/-! ## A091176.P4461199239168125086

`A000720(p?[abs(1-2*n²)])`
-/

namespace A091176.P4461199239168125086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (2 * n ^ 2 : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A091176.P4461199239168125086

namespace A091176

/-- `A000720(p?[abs(1-2*n²)])` -/
def P4461199239168125086.Spec : Prop :=
  ∀ n, P4461199239168125086.a n = A091176 (n + 1)

end A091176

/-! ## A091176.P4760790680991497975

`A061395(p?[A056220(n)])`
-/

namespace A091176.P4760790680991497975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A091176.P4760790680991497975

namespace A091176

/-- `A061395(p?[A056220(n)])` -/
def P4760790680991497975.Spec : Prop :=
  ∀ n, P4760790680991497975.a n = A091176 (n + 1)

end A091176

/-! ## A091176.P15627935087171995928

`A058933(A066436(n+1))`
-/

namespace A091176.P15627935087171995928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A066436 (n + 1)).toNat

end

end A091176.P15627935087171995928

namespace A091176

/-- `A058933(A066436(n+1))` -/
def P15627935087171995928.Spec : Prop :=
  ∀ n, P15627935087171995928.a n = A091176 (n + 1)

end A091176

/-!
# A091177: Numbers m such that the m-th prime is of the form 3*k-1.

The programs for A091177, the canonical program `A091177.P17069457608177262001` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091177 has offset 1).

The definition of A091177 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5011 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091177.P7315721246953323741

`A138969(n+1)+A057427(n)`
-/

namespace A091177.P7315721246953323741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138969 (n + 1) + A057427 n

end

end A091177.P7315721246953323741

namespace A091177

/-- `A138969(n+1)+A057427(n)` -/
def P7315721246953323741.Spec : Prop :=
  ∀ n, P7315721246953323741.a n = A091177 (n + 1)

end A091177

/-! ## A091177.P371551891033239897

`A138969(n+1)-A057428(n)`
-/

namespace A091177.P371551891033239897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138969 (n + 1) - A057428 n

end

end A091177.P371551891033239897

namespace A091177

/-- `A138969(n+1)-A057428(n)` -/
def P371551891033239897.Spec : Prop :=
  ∀ n, P371551891033239897.a n = A091177 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P371551891033239897.correct : P371551891033239897.Spec := by
  intro n
  simp only [A091177, Nat.add_sub_cancel, A091177.P371551891033239897.a, A091177.P17069457608177262001.f1, A091177.P17069457608177262001.f2, A091177.P17069457608177262001.a, A039701, A039701.P15201722471215268317.a, A057428, A057428.P8574537373872850588.a, A138969, A138969.P667284554888184623.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A091177

/-! ## A091177.P4483705797286111782

`A133677((n+1)%(2*n+1)+1)`
-/

namespace A091177.P4483705797286111782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133677 ((n + 1) % (2 * n + 1) + 1)

end

end A091177.P4483705797286111782

namespace A091177

/-- `A133677((n+1)%(2*n+1)+1)` -/
def P4483705797286111782.Spec : Prop :=
  ∀ n, P4483705797286111782.a n = A091177 (n + 1)

end A091177

/-! ## A091177.P3569837152578913032

`lt[A028815(n)%3, 1]`
-/

namespace A091177.P3569837152578913032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028815 n) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A091177.P3569837152578913032

namespace A091177

/-- `lt[A028815(n)%3, 1]` -/
def P3569837152578913032.Spec : Prop :=
  ∀ n, (P3569837152578913032.a n : ℤ) = A091177 (n + 1)

end A091177

/-! ## A091177.P17069457608177262001

`lt[1, A039701(n+1)]+1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A091177

/-- `lt[1, A039701(n+1)]+1` -/
def P17069457608177262001.Spec : Prop :=
  ∀ n, (P17069457608177262001.a n : ℤ) = A091177 (n + 1)

theorem P17069457608177262001.correct : P17069457608177262001.Spec := by
  intro n
  simp only [A091177, Nat.add_sub_cancel]

end A091177

/-! ## A091177.P15518809809026423619

`lt[1, A227991(n+1)]+1`
-/

namespace A091177.P15518809809026423619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227991 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091177.P15518809809026423619

namespace A091177

/-- `lt[1, A227991(n+1)]+1` -/
def P15518809809026423619.Spec : Prop :=
  ∀ n, (P15518809809026423619.a n : ℤ) = A091177 (n + 1)

end A091177

/-! ## A091177.P9705272505611384147

`lt[1, A000040(n+1)%3]+1`
-/

namespace A091177.P9705272505611384147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091177.P9705272505611384147

namespace A091177

/-- `lt[1, A000040(n+1)%3]+1` -/
def P9705272505611384147.Spec : Prop :=
  ∀ n, (P9705272505611384147.a n : ℤ) = A091177 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9705272505611384147.correct : P9705272505611384147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091177] [A091177.P9705272505611384147.f1, A091177.P9705272505611384147.f2, A091177.P9705272505611384147.a, A091177.P17069457608177262001.f1, A091177.P17069457608177262001.f2, A091177.P17069457608177262001.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A039701, A039701.P15201722471215268317.a]

end A091177

/-! ## A091177.P16508513825602313187

`A065475(A138969(n+1))`
-/

namespace A091177.P16508513825602313187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (A138969 (n + 1)).toNat

end

end A091177.P16508513825602313187

namespace A091177

/-- `A065475(A138969(n+1))` -/
def P16508513825602313187.Spec : Prop :=
  ∀ n, P16508513825602313187.a n = A091177 (n + 1)

end A091177

/-! ## A091177.P3591259223749821333

`A181440(A133677(n+2))`
-/

namespace A091177.P3591259223749821333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181440 (A133677 (n + 2)).toNat

end

end A091177.P3591259223749821333

namespace A091177

/-- `A181440(A133677(n+2))` -/
def P3591259223749821333.Spec : Prop :=
  ∀ n, P3591259223749821333.a n = A091177 (n + 1)

end A091177

/-! ## A091177.P6037679207888228083

`A057427(n)+eq[A057427(n), A068503(n+1)]`
-/

namespace A091177.P6037679207888228083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068503 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ)

end

end A091177.P6037679207888228083

namespace A091177

/-- `A057427(n)+eq[A057427(n), A068503(n+1)]` -/
def P6037679207888228083.Spec : Prop :=
  ∀ n, P6037679207888228083.a n = A091177 (n + 1)

end A091177

/-! ## A091177.P8162807500813414191

`A057427(n)+eq[A057427(n), A132194(n+1)]`
-/

namespace A091177.P8162807500813414191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132194 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ)

end

end A091177.P8162807500813414191

namespace A091177

/-- `A057427(n)+eq[A057427(n), A132194(n+1)]` -/
def P8162807500813414191.Spec : Prop :=
  ∀ n, P8162807500813414191.a n = A091177 (n + 1)

end A091177

/-! ## A091177.P10599310236591347410

`record[A061395(2+3*n)]`
-/

namespace A091177.P10599310236591347410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 + 3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091177.P10599310236591347410

namespace A091177

/-- `record[A061395(2+3*n)]` -/
def P10599310236591347410.Spec : Prop :=
  ∀ n, P10599310236591347410.a n = A091177 (n + 1)

end A091177

/-! ## A091177.P13005054192065084025

`A000720(p?[3*n-1])`
-/

namespace A091177.P13005054192065084025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A091177.P13005054192065084025

namespace A091177

/-- `A000720(p?[3*n-1])` -/
def P13005054192065084025.Spec : Prop :=
  ∀ n, P13005054192065084025.a n = A091177 (n + 1)

end A091177

/-! ## A091177.P3056579716888931133

`lt[1, record[A006530(n+1)]%3]`
-/

namespace A091177.P3056579716888931133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091177.P3056579716888931133

namespace A091177

/-- `lt[1, record[A006530(n+1)]%3]` -/
def P3056579716888931133.Spec : Prop :=
  ∀ n, (P3056579716888931133.a n : ℤ) = A091177 (n + 1)

end A091177

/-! ## A091177.P12171218029628061343

`lt[1, record[A000010(n+1)+1]%3]+1`
-/

namespace A091177.P12171218029628061343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091177.P12171218029628061343

namespace A091177

/-- `lt[1, record[A000010(n+1)+1]%3]+1` -/
def P12171218029628061343.Spec : Prop :=
  ∀ n, (P12171218029628061343.a n : ℤ) = A091177 (n + 1)

end A091177

/-! ## A091177.P16968903281807721340

`A049084(A003627(n+1))`
-/

namespace A091177.P16968903281807721340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (A003627 (n + 1)).toNat

end

end A091177.P16968903281807721340

namespace A091177

/-- `A049084(A003627(n+1))` -/
def P16968903281807721340.Spec : Prop :=
  ∀ n, P16968903281807721340.a n = A091177 (n + 1)

end A091177

/-! ## A091177.P5368717820279374795

`A033270(A171747(n+1))`
-/

namespace A091177.P5368717820279374795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 (A171747 (n + 1)).toNat

end

end A091177.P5368717820279374795

namespace A091177

/-- `A033270(A171747(n+1))` -/
def P5368717820279374795.Spec : Prop :=
  ∀ n, P5368717820279374795.a n = A091177 (n + 1)

end A091177

/-! ## A091177.P11038227186267397310

`A003963(A112774(n+1))`
-/

namespace A091177.P11038227186267397310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A112774 (n + 1)).toNat

end

end A091177.P11038227186267397310

namespace A091177

/-- `A003963(A112774(n+1))` -/
def P11038227186267397310.Spec : Prop :=
  ∀ n, P11038227186267397310.a n = A091177 (n + 1)

end A091177

/-! ## A091177.P11560463841798163692

`A393606(A167614(n+1))`
-/

namespace A091177.P11560463841798163692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393606 (A167614 (n + 1)).toNat

end

end A091177.P11560463841798163692

namespace A091177

/-- `A393606(A167614(n+1))` -/
def P11560463841798163692.Spec : Prop :=
  ∀ n, P11560463841798163692.a n = A091177 (n + 1)

end A091177

/-!
# A091178: Numbers k such that k-th prime is of the form 6*m+1.

The programs for A091178, the canonical program `A091178.P17670734462985012813` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091178 has offset 1).

The definition of A091178 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091178.P387109822521986970

`1+A138968(n+1)`
-/

namespace A091178.P387109822521986970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A138968 (n + 1)

end

end A091178.P387109822521986970

namespace A091178

/-- `1+A138968(n+1)` -/
def P387109822521986970.Spec : Prop :=
  ∀ n, P387109822521986970.a n = A091178 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P387109822521986970.correct : P387109822521986970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091178] [A091178.P387109822521986970.a, A091178.P17670734462985012813.f1, A091178.P17670734462985012813.f2, A091178.P17670734462985012813.a] [A138968, A138968.P6581736171150018830.a, A160592, A160592.P15698679299650213589.a, A160594, A160594.P8669518195614110326.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A068228, A068228.P2780938449886948151.f1, A068228.P2780938449886948151.a, A068229, A068229.P4621681780880692968.f1, A068229.P4621681780880692968.a]

end A091178

/-! ## A091178.P1638423718366262469

`A138972(1+n)+2`
-/

namespace A091178.P1638423718366262469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138972 (1 + n) + 2

end

end A091178.P1638423718366262469

namespace A091178

/-- `A138972(1+n)+2` -/
def P1638423718366262469.Spec : Prop :=
  ∀ n, P1638423718366262469.a n = A091178 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1638423718366262469.correct : P1638423718366262469.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091178] [A091178.P1638423718366262469.a, A091178.P17670734462985012813.f1, A091178.P17670734462985012813.f2, A091178.P17670734462985012813.a] [A138972, A138972.P14593272602870209204.a, A160592, A160592.P15698679299650213589.a, A160594, A160594.P8669518195614110326.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A068228, A068228.P2780938449886948151.f1, A068228.P2780938449886948151.a, A068229, A068229.P4621681780880692968.f1, A068229.P4621681780880692968.a, A138968, A138968.P6581736171150018830.a]

end A091178

/-! ## A091178.P17670734462985012813

`∪[A160592(n+1), A160594(n+1)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A091178

/-- `∪[A160592(n+1), A160594(n+1)]` -/
def P17670734462985012813.Spec : Prop :=
  ∀ n, (P17670734462985012813.a n : ℤ) = A091178 (n + 1)

theorem P17670734462985012813.correct : P17670734462985012813.Spec := by
  intro n
  simp only [A091178, Nat.add_sub_cancel]

end A091178

/-! ## A091178.P10432625719052096636

`A171820(2+n)`
-/

namespace A091178.P10432625719052096636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171820 (2 + n)

end

end A091178.P10432625719052096636

namespace A091178

/-- `A171820(2+n)` -/
def P10432625719052096636.Spec : Prop :=
  ∀ n, P10432625719052096636.a n = A091178 (n + 1)

end A091178

/-! ## A091178.P8256037359013790935

`A009056(A138972(n+1))`
-/

namespace A091178.P8256037359013790935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (A138972 (n + 1)).toNat

end

end A091178.P8256037359013790935

namespace A091178

/-- `A009056(A138972(n+1))` -/
def P8256037359013790935.Spec : Prop :=
  ∀ n, P8256037359013790935.a n = A091178 (n + 1)

end A091178

/-! ## A091178.P8755244968680043736

`A020725(A138968(n+1))`
-/

namespace A091178.P8755244968680043736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A138968 (n + 1)).toNat

end

end A091178.P8755244968680043736

namespace A091178

/-- `A020725(A138968(n+1))` -/
def P8755244968680043736.Spec : Prop :=
  ∀ n, P8755244968680043736.a n = A091178 (n + 1)

end A091178

/-! ## A091178.P6717948037219210453

`eq[0, A132194(n+1)]+1`
-/

namespace A091178.P6717948037219210453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132194 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091178.P6717948037219210453

namespace A091178

/-- `eq[0, A132194(n+1)]+1` -/
def P6717948037219210453.Spec : Prop :=
  ∀ n, (P6717948037219210453.a n : ℤ) = A091178 (n + 1)

end A091178

/-! ## A091178.P10284079763789019814

`eq[1, A039701(1+n)]+1`
-/

namespace A091178.P10284079763789019814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039701 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091178.P10284079763789019814

namespace A091178

/-- `eq[1, A039701(1+n)]+1` -/
def P10284079763789019814.Spec : Prop :=
  ∀ n, (P10284079763789019814.a n : ℤ) = A091178 (n + 1)

end A091178

/-! ## A091178.P11089445965390320591

`eq[1, A039704(n+1)]+1`
-/

namespace A091178.P11089445965390320591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039704 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091178.P11089445965390320591

namespace A091178

/-- `eq[1, A039704(n+1)]+1` -/
def P11089445965390320591.Spec : Prop :=
  ∀ n, (P11089445965390320591.a n : ℤ) = A091178 (n + 1)

end A091178

/-! ## A091178.P665468175961997697

`eq[1, A073637(n+1)]+1`
-/

namespace A091178.P665468175961997697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073637 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091178.P665468175961997697

namespace A091178

/-- `eq[1, A073637(n+1)]+1` -/
def P665468175961997697.Spec : Prop :=
  ∀ n, (P665468175961997697.a n : ℤ) = A091178 (n + 1)

end A091178

/-! ## A091178.P10605343110278016184

`eq[1, A099618(n+1)]+1`
-/

namespace A091178.P10605343110278016184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099618 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091178.P10605343110278016184

namespace A091178

/-- `eq[1, A099618(n+1)]+1` -/
def P10605343110278016184.Spec : Prop :=
  ∀ n, (P10605343110278016184.a n : ℤ) = A091178 (n + 1)

end A091178

/-! ## A091178.P4438107354054033017

`eq[1, A134323(n+1)]+1`
-/

namespace A091178.P4438107354054033017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134323 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091178.P4438107354054033017

namespace A091178

/-- `eq[1, A134323(n+1)]+1` -/
def P4438107354054033017.Spec : Prop :=
  ∀ n, (P4438107354054033017.a n : ℤ) = A091178 (n + 1)

end A091178

/-! ## A091178.P5961157725482942680

`lt[1, A068503(n+1)]+1`
-/

namespace A091178.P5961157725482942680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068503 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091178.P5961157725482942680

namespace A091178

/-- `lt[1, A068503(n+1)]+1` -/
def P5961157725482942680.Spec : Prop :=
  ∀ n, (P5961157725482942680.a n : ℤ) = A091178 (n + 1)

end A091178

/-! ## A091178.P279610698910426746

`lt[1, A272198(n+1)²]+1`
-/

namespace A091178.P279610698910426746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272198 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091178.P279610698910426746

namespace A091178

/-- `lt[1, A272198(n+1)²]+1` -/
def P279610698910426746.Spec : Prop :=
  ∀ n, (P279610698910426746.a n : ℤ) = A091178 (n + 1)

end A091178

/-! ## A091178.P2068045669427750082

`lt[1, A272203(n+1)²]+1`
-/

namespace A091178.P2068045669427750082
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272203 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091178.P2068045669427750082

namespace A091178

/-- `lt[1, A272203(n+1)²]+1` -/
def P2068045669427750082.Spec : Prop :=
  ∀ n, (P2068045669427750082.a n : ℤ) = A091178 (n + 1)

end A091178

/-! ## A091178.P5279570709148522271

`eq[1, A000040(n+1)%3]+1`
-/

namespace A091178.P5279570709148522271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091178.P5279570709148522271

namespace A091178

/-- `eq[1, A000040(n+1)%3]+1` -/
def P5279570709148522271.Spec : Prop :=
  ∀ n, (P5279570709148522271.a n : ℤ) = A091178 (n + 1)

end A091178

/-! ## A091178.P13532591394402808023

`lt[1, A040976(n+1)%3]+1`
-/

namespace A091178.P13532591394402808023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A040976 (n + 1)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091178.P13532591394402808023

namespace A091178

/-- `lt[1, A040976(n+1)%3]+1` -/
def P13532591394402808023.Spec : Prop :=
  ∀ n, (P13532591394402808023.a n : ℤ) = A091178 (n + 1)

end A091178

/-! ## A091178.P12253096110494112307

`lt[1, (A000040(abs(1-n)+1)+1)%3]`
-/

namespace A091178.P12253096110494112307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (|1 - (n : ℤ)| + 1).toNat + 1) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091178.P12253096110494112307

namespace A091178

/-- `lt[1, (A000040(abs(1-n)+1)+1)%3]` -/
def P12253096110494112307.Spec : Prop :=
  ∀ n, (P12253096110494112307.a n : ℤ) = A091178 (n + 1)

end A091178

/-! ## A091178.P16675997346305535565

`filter[A344180(n), A099618(#)]`
-/

namespace A091178.P16675997346305535565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A099618 (f1 j).toNat = 1) n)

end

end A091178.P16675997346305535565

namespace A091178

/-- `filter[A344180(n), A099618(#)]` -/
def P16675997346305535565.Spec : Prop :=
  ∀ n, P16675997346305535565.a n = A091178 (n + 1)

end A091178

/-! ## A091178.P4991927051906376883

`filter[A049579(n+1), A099618(#)]`
-/

namespace A091178.P4991927051906376883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049579 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A099618 (f1 j).toNat = 1) n)

end

end A091178.P4991927051906376883

namespace A091178

/-- `filter[A049579(n+1), A099618(#)]` -/
def P4991927051906376883.Spec : Prop :=
  ∀ n, P4991927051906376883.a n = A091178 (n + 1)

end A091178

/-!
# A091179: A088878 indexed by A000040.

The programs for A091179, there is no canonical definition to state claims against.
-/

/-! ## A091179.P11316117462981355358

`eq[3, A103959(1+n)]+1`
-/

namespace A091179.P11316117462981355358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103959 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091179.P11316117462981355358

/-! ## A091179.P10989689929334430908

`lt[A103959(n+2)+1, 6]+2`
-/

namespace A091179.P10989689929334430908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103959 (n + 2) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A091179.P10989689929334430908

/-! ## A091179.P1702964330893759896

`record[(n+2)/A007913(A103959(n+2)+1)]`
-/

namespace A091179.P1702964330893759896
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A007913 (A103959 (n + 2) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A091179.P1702964330893759896

/-! ## A091179.P3127162375794335227

`A000720(A088878(1+n))`
-/

namespace A091179.P3127162375794335227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A088878 (1 + n)).toNat

end

end A091179.P3127162375794335227

/-! ## A091179.P8242497175924680691

`A099801(A174100(n+1))`
-/

namespace A091179.P8242497175924680691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099801 (A174100 (n + 1)).toNat

end

end A091179.P8242497175924680691

/-! ## A091179.P9707825011356272836

`A061395(2*A088878(n+1))`
-/

namespace A091179.P9707825011356272836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A088878 (n + 1)).toNat

end

end A091179.P9707825011356272836

/-! ## A091179.P13720001453933193263

`A061395(A091180(n+1)+2)`
-/

namespace A091179.P13720001453933193263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A091180 (n + 1) + 2).toNat

end

end A091179.P13720001453933193263

/-! ## A091179.P5756948513994710423

`eq[2, A000005(A112773(n+1)-2)]`
-/

namespace A091179.P5756948513994710423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A112773 (n + 1) - 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091179.P5756948513994710423

/-! ## A091179.P10846229203874368268

`eq[1, A001222(3*(record[A006530(n+1)]-1)+1)]`
-/

namespace A091179.P10846229203874368268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (3 * (f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n) - 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091179.P10846229203874368268

/-! ## A091179.P9551123051099114824

`A003963(A088878(n+1))`
-/

namespace A091179.P9551123051099114824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A088878 (n + 1)).toNat

end

end A091179.P9551123051099114824

/-! ## A091179.P15509803850233711093

`A056239(p?[A034936(n+1)+2])`
-/

namespace A091179.P15509803850233711093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034936 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A091179.P15509803850233711093

/-! ## A091179.P12569330712051533033

`eq[1, A001222(3*lt[n, A014963(n+1)]+1)]`
-/

namespace A091179.P12569330712051533033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (3 * SequenceMachineLib.nth (fun j => (f3 j : ℤ) < f4 j) n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091179.P12569330712051533033

/-! ## A091179.P566333779873531671

`eq[3, A249420(n+1)]+1`
-/

namespace A091179.P566333779873531671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249420 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A091179.P566333779873531671

/-! ## A091179.P9801816859063534979

`eq[2, A089452(n+2)]+2`
-/

namespace A091179.P9801816859063534979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089452 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A091179.P9801816859063534979

/-! ## A091179.P1323273844401497116

`A241917(A091180(n+1)+2)+2`
-/

namespace A091179.P1323273844401497116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241917 (A091180 (n + 1) + 2).toNat + 2

end

end A091179.P1323273844401497116

/-! ## A091179.P9883001601369756264

`A003963(A091180(n+1)+2)/2`
-/

namespace A091179.P9883001601369756264
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003963 (A091180 (n + 1) + 2).toNat : ℚ) / 2

end

end A091179.P9883001601369756264

/-!
# A091180: Primes of the form 3*p - 2 such that p is a prime.

The programs for A091180, there is no canonical definition to state claims against.
-/

/-! ## A091180.P17882209738064928724

`3*A088878(n+1)-2`
-/

namespace A091180.P17882209738064928724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A088878 (n + 1) - 2

end

end A091180.P17882209738064928724

/-! ## A091180.P7339619493162081352

`6*A174100(n+1)+1`
-/

namespace A091180.P7339619493162081352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A174100 (n + 1) + 1

end

end A091180.P7339619493162081352

/-! ## A091180.P5618267908113093751

`A259677(n+1)/A088878(n+1)`
-/

namespace A091180.P5618267908113093751
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259677 (n + 1) : ℚ) / (A088878 (n + 1) : ℚ)

end

end A091180.P5618267908113093751

/-! ## A091180.P2567148891684146060

`p?[A163628(n+1)-1]`
-/

namespace A091180.P2567148891684146060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163628 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091180.P2567148891684146060

/-! ## A091180.P2479953808720680722

`p?[A001748(n+1)-2]`
-/

namespace A091180.P2479953808720680722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001748 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091180.P2479953808720680722

/-! ## A091180.P16387471932883038214

`p?[3*p?[2*n+1]-2]`
-/

namespace A091180.P16387471932883038214
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091180.P16387471932883038214

/-! ## A091180.P11605904251315556046

`p?[2*A179893(n+2)+1]`
-/

namespace A091180.P11605904251315556046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A179893 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091180.P11605904251315556046

/-! ## A091180.P14984665160382520896

`p?[2*A168565(n+2)-1]`
-/

namespace A091180.P14984665160382520896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A168565 (n + 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091180.P14984665160382520896

/-! ## A091180.P11510654861485134125

`p?[A176003(n+1)]`
-/

namespace A091180.P11510654861485134125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176003 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091180.P11510654861485134125

/-! ## A091180.P14537563593559861416

`p?[A112773(n+1)-2]`
-/

namespace A091180.P14537563593559861416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112773 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091180.P14537563593559861416

/-! ## A091180.P4022757986208602056

`p?[3*A000040(n+1)-2]`
-/

namespace A091180.P4022757986208602056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000040 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091180.P4022757986208602056

/-! ## A091180.P16469559541954730899

`p?[3*A040976(n+1)+4]`
-/

namespace A091180.P16469559541954730899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A040976 (n + 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091180.P16469559541954730899

/-! ## A091180.P6923954095219598146

`∩[A063637(n+1), A176003(n+1)]`
-/

namespace A091180.P6923954095219598146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063637 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176003 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091180.P6923954095219598146

/-! ## A091180.P4724765160526329205

`p?[A000040(n+1)+A100484(n+1)-2]`
-/

namespace A091180.P4724765160526329205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A100484 (n + 1) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091180.P4724765160526329205

/-! ## A091180.P14245135093447803640

`p?[A000040(n+1)+2*A006093(n+1)]`
-/

namespace A091180.P14245135093447803640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 2 * A006093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091180.P14245135093447803640

/-! ## A091180.P15522002789284767908

`p?[A000040(n+1)+2*A039915(n+1)]`
-/

namespace A091180.P15522002789284767908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 2 * A039915 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A091180.P15522002789284767908

/-! ## A091180.P10425825690480477177

`∩[A063637(n+1), A081765(n+1)]`
-/

namespace A091180.P10425825690480477177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063637 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081765 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091180.P10425825690480477177

/-! ## A091180.P10519462089428457743

`∩[A081765(n+1), A109611(n+1)]`
-/

namespace A091180.P10519462089428457743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081765 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091180.P10519462089428457743

/-! ## A091180.P13814708988130915212

`∩[A063637(n+1), A213382(n+1)]`
-/

namespace A091180.P13814708988130915212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063637 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091180.P13814708988130915212

/-!
# A091181: A091180 indexed by A000040.

The programs for A091181, there is no canonical definition to state claims against.
-/

/-! ## A091181.P194245194137297429

`A000720(A091180(n+1))`
-/

namespace A091181.P194245194137297429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A091180 (n + 1)).toNat

end

end A091181.P194245194137297429

/-! ## A091181.P9172562506386693043

`A020901(A091179(n+1))`
-/

namespace A091181.P9172562506386693043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020901 (A091179 (n + 1)).toNat

end

end A091181.P9172562506386693043

/-! ## A091181.P2692058457309655013

`A066328(and(-1, A091180(n+1)))`
-/

namespace A091181.P2692058457309655013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (Int.land (-1) (A091180 (n + 1))).toNat

end

end A091181.P2692058457309655013

/-! ## A091181.P12320984879500723372

`A061395(2*A091180(n+1))`
-/

namespace A091181.P12320984879500723372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A091180 (n + 1)).toNat

end

end A091181.P12320984879500723372

/-! ## A091181.P10363162475970946673

`A289508(or(1, A091180(n+1)))`
-/

namespace A091181.P10363162475970946673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289508 (Int.lor 1 (A091180 (n + 1))).toNat

end

end A091181.P10363162475970946673

/-! ## A091181.P16169509455195617044

`A036234(A091180(n+1)-1)`
-/

namespace A091181.P16169509455195617044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A091180 (n + 1) - 1).toNat

end

end A091181.P16169509455195617044

/-! ## A091181.P2968036602861227044

`A204892(A091180(n+1)-2)`
-/

namespace A091181.P2968036602861227044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204892 (A091180 (n + 1) - 2).toNat

end

end A091181.P2968036602861227044

/-!
# A091182: Number of ways to write n = x + y (x >= y > 0) with xy - 1 and xy + 1 both prime.

The programs for A091182, there is no canonical definition to state claims against.
-/

/-! ## A091182.P10393485460415706801

`A001222(ceil((n+1)*∏{p}[n+1, #/(n+3)]))%A332930(n)`
-/

namespace A091182.P10393485460415706801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001222 ⌈(n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f1 n), (p : ℚ) / (n + 3 : ℚ))⌉.toNat) (A332930 n)

end

end A091182.P10393485460415706801

/-! ## A091182.P17229009506401974272

`A110475(A003056(record[A111217(n+1)]))`
-/

namespace A091182.P17229009506401974272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111217 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110475 (A003056 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat).toNat

end

end A091182.P17229009506401974272

/-! ## A091182.P1103612477067235761

`A238646(A018293(n+1))%A014963(n+1)`
-/

namespace A091182.P1103612477067235761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A238646 (A018293 (n + 1)).toNat) (A014963 (n + 1))

end

end A091182.P1103612477067235761

/-! ## A091182.P7687926061370253094

`A039649(n+1)%A347208(A014963(n+1))`
-/

namespace A091182.P7687926061370253094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A039649 (n + 1)) (A347208 (A014963 (n + 1)).toNat)

end

end A091182.P7687926061370253094

/-! ## A091182.P4092312639194325135

`A340728(A119685(n+1))`
-/

namespace A091182.P4092312639194325135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340728 (A119685 (n + 1)).toNat

end

end A091182.P4092312639194325135

/-!
# A091183: Index of first occurrence of n in A091182.

The programs for A091183, there is no canonical definition to state claims against.
-/

/-! ## A091183.P13867196342288575359

`fo[A091182(n+1)]+1`
-/

namespace A091183.P13867196342288575359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091182 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A091183.P13867196342288575359

/-!
# A091184: a(n) = (least prime beginning with prime(n) and having as many digits) - (least integer beginning with prime(n) and having as many digits).

The programs for A091184, there is no canonical definition to state claims against.
-/

/-! ## A091184.P2517051675972513048

`A077505(∏{p}[p?[round(8*n/7)]², #])`
-/

namespace A091184.P2517051675972513048
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077505 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A091184.P2517051675972513048

/-!
# A091185: a(n) = A090938(n)/n.

The programs for A091185, there is no canonical definition to state claims against.
-/

/-! ## A091185.P10080006927531414789

`A090938(n+1)/(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A091185.P10080006927531414789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090938 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A091185.P10080006927531414789

/-! ## A091185.P7083433574807167538

`p?[ceil(2/acot(n))]-A091276(n+1)`
-/

namespace A091185.P7083433574807167538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A091276 (n + 1)

end

end A091185.P7083433574807167538

/-! ## A091185.P3069042372970514767

`Δ[A007504(n)]-A091276(n+1)`
-/

namespace A091185.P3069042372970514767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A091276 (n + 1)

end

end A091185.P3069042372970514767

/-! ## A091185.P17066722459794669431

`p?[A001057(n)]-A091276(n+1)`
-/

namespace A091185.P17066722459794669431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A091276 (n + 1)

end

end A091185.P17066722459794669431

/-! ## A091185.P13443702019956153149

`p?[A259153(n)]-A091276(n+1)`
-/

namespace A091185.P13443702019956153149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259153 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A091276 (n + 1)

end

end A091185.P13443702019956153149

/-! ## A091185.P553054719927167974

`A000040(n+1)-A091276(n+1)`
-/

namespace A091185.P553054719927167974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A091276 (n + 1)

end

end A091185.P553054719927167974

/-! ## A091185.P5117484464988210322

`A216884(n+1)-A091276(n+1)`
-/

namespace A091185.P5117484464988210322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216884 (n + 1) - A091276 (n + 1)

end

end A091185.P5117484464988210322

/-! ## A091185.P12282964362505788009

`A216886(n+1)-A091276(n+1)`
-/

namespace A091185.P12282964362505788009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216886 (n + 1) - A091276 (n + 1)

end

end A091185.P12282964362505788009

/-! ## A091185.P6050559265433145478

`p?[A000037(n+1)]-A091276(n+1)`
-/

namespace A091185.P6050559265433145478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A091276 (n + 1)

end

end A091185.P6050559265433145478

/-! ## A091185.P5272578454219470128

`record[A006530(n+2)]-A091276(n+1)`
-/

namespace A091185.P5272578454219470128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A091276 (n + 1)

end

end A091185.P5272578454219470128

/-!
# A091186: Triangle read by rows, in which n-th row gives expansion of x^n/((1-x)(1-x-x^2)^n).

The programs for A091186, the canonical program `A091186.P14938220433037246398` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091186 has offset 0).

The definition of A091186 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A091186.P14938220433037246398

`2*T(n-1,k)+T(n-1,k-1)-T(n-2,k-1)-T(row(n)-3, col(n))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A091186

/-- `2*T(n-1,k)+T(n-1,k-1)-T(n-2,k-1)-T(row(n)-3, col(n))` -/
def P14938220433037246398.Spec : Prop :=
  ∀ n, P14938220433037246398.a n = A091186 n

theorem P14938220433037246398.correct : P14938220433037246398.Spec := by
  intro n
  simp only [A091186]

end A091186

/-! ## A091186.P348928998549868890

`gcd(T(n-1,k)+T(n-1,k-1)+T(n-2,k), Δ[abs(T(n-1,k))])` with `a(0)=1`
-/

namespace A091186.P348928998549868890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.gcd (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A091186.P348928998549868890

namespace A091186

/-- `gcd(T(n-1,k)+T(n-1,k-1)+T(n-2,k), Δ[abs(T(n-1,k))])` -/
def P348928998549868890.Spec : Prop :=
  ∀ n, (P348928998549868890.a n : ℤ) = A091186 n

end A091186

/-! ## A091186.P17294159115057894685

`T(n-2,k)+T(n-1,k-1)+T(n-1,k)-char[∑[n]]` with `a(0)=1, a(1)=1`
-/

namespace A091186.P17294159115057894685
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A091186.P17294159115057894685

namespace A091186

/-- `T(n-2,k)+T(n-1,k-1)+T(n-1,k)-char[∑[n]]` -/
def P17294159115057894685.Spec : Prop :=
  ∀ n, P17294159115057894685.a n = A091186 n

end A091186

/-! ## A091186.P620373865784986660

`T(n-1,k)+T(n-1,k-1)+T(n-2,k)-(round(sqrt(2*n+1))-round(sqrt(2*n)))` with `a(0)=1, a(1)=1`
-/

namespace A091186.P620373865784986660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n - (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ)) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)))

end

end A091186.P620373865784986660

namespace A091186

/-- `T(n-1,k)+T(n-1,k-1)+T(n-2,k)-(round(sqrt(2*n+1))-round(sqrt(2*n)))` -/
def P620373865784986660.Spec : Prop :=
  ∀ n, P620373865784986660.a n = A091186 n

end A091186

/-! ## A091186.P16397799915637065537

`A037027(n)-T(n-1,k+1)` with `a(0)=1`
-/

namespace A091186.P16397799915637065537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A037027 n - SequenceMachineLib.triUpRight a n

end

end A091186.P16397799915637065537

namespace A091186

/-- `A037027(n)-T(n-1,k+1)` -/
def P16397799915637065537.Spec : Prop :=
  ∀ n, P16397799915637065537.a n = A091186 n

end A091186

/-! ## A091186.P5245430352354283251

`A155161(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A091186.P5245430352354283251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A155161 n + SequenceMachineLib.triUp a n

end

end A091186.P5245430352354283251

namespace A091186

/-- `A155161(n)+T(n-1,k)` -/
def P5245430352354283251.Spec : Prop :=
  ∀ n, P5245430352354283251.a n = A091186 n

end A091186

/-! ## A091186.P5177525310300189019

`2*A037027(n)-A209577(n+1)`
-/

namespace A091186.P5177525310300189019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A037027 n - A209577 (n + 1)

end

end A091186.P5177525310300189019

namespace A091186

/-- `2*A037027(n)-A209577(n+1)` -/
def P5177525310300189019.Spec : Prop :=
  ∀ n, P5177525310300189019.a n = A091186 n

end A091186

/-! ## A091186.P6806593094223309580

`A210229(A271439(n)+A010054(n))`
-/

namespace A091186.P6806593094223309580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210229 (A271439 n + A010054 n).toNat

end

end A091186.P6806593094223309580

namespace A091186

/-- `A210229(A271439(n)+A010054(n))` -/
def P6806593094223309580.Spec : Prop :=
  ∀ n, P6806593094223309580.a n = A091186 n

end A091186

/-! ## A091186.P9784630139371523096

`A037027(n)+A122075(n)-A210229(n+1)`
-/

namespace A091186.P9784630139371523096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037027 n + (A122075 n - A210229 (n + 1))

end

end A091186.P9784630139371523096

namespace A091186

/-- `A037027(n)+A122075(n)-A210229(n+1)` -/
def P9784630139371523096.Spec : Prop :=
  ∀ n, P9784630139371523096.a n = A091186 n

end A091186

/-! ## A091186.P3534654178437162404

`A210229(n+1)+A122075(n)-A210230(n+1)`
-/

namespace A091186.P3534654178437162404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210229 (n + 1) + (A122075 n - A210230 (n + 1))

end

end A091186.P3534654178437162404

namespace A091186

/-- `A210229(n+1)+A122075(n)-A210230(n+1)` -/
def P3534654178437162404.Spec : Prop :=
  ∀ n, P3534654178437162404.a n = A091186 n

end A091186

/-!
# A091187: Triangle read by rows: T(n,k) is the number of ordered trees with n edges and k branches.

The programs for A091187, the canonical program `A091187.P5641360087202149170` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091187 has offset 1).

The definition of A091187 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091187.P2043796418951601709

`A091869(∑[char[∑[n]]]²-n)`
-/

namespace A091187.P2043796418951601709
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091869 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A091187.P2043796418951601709

namespace A091187

/-- `A091869(∑[char[∑[n]]]²-n)` -/
def P2043796418951601709.Spec : Prop :=
  ∀ n, P2043796418951601709.a n = A091187 (n + 1)

end A091187

/-! ## A091187.P16488286703485519418

`A001006(col(n))*A007318(n)`
-/

namespace A091187.P16488286703485519418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001006 (SequenceMachineLib.triCol n) * A007318 n

end

end A091187.P16488286703485519418

namespace A091187

/-- `A001006(col(n))*A007318(n)` -/
def P16488286703485519418.Spec : Prop :=
  ∀ n, P16488286703485519418.a n = A091187 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16488286703485519418.correct : P16488286703485519418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A091187] [A091187.P16488286703485519418.a, A091187.P5641360087202149170.a] [A001006, A001006.P11199602840237397285.a, A002262, A002262.P17823619022233514403.a, A007318, A007318.P11755526479805562006.a]

end A091187

/-! ## A091187.P5641360087202149170

`A001006(A002262(n))*A007318(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A091187

/-- `A001006(A002262(n))*A007318(n)` -/
def P5641360087202149170.Spec : Prop :=
  ∀ n, P5641360087202149170.a n = A091187 (n + 1)

theorem P5641360087202149170.correct : P5641360087202149170.Spec := by
  intro n
  simp only [A091187, Nat.add_sub_cancel]

end A091187

/-! ## A091187.P1567221024996131403

`A007318(n)*A064645(A112367(n))`
-/

namespace A091187.P1567221024996131403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A064645 (A112367 n).toNat

end

end A091187.P1567221024996131403

namespace A091187

/-- `A007318(n)*A064645(A112367(n))` -/
def P1567221024996131403.Spec : Prop :=
  ∀ n, P1567221024996131403.a n = A091187 (n + 1)

end A091187

/-! ## A091187.P1951279284644627287

`abs(A001006(A002262(n))*A130595(n))`
-/

namespace A091187.P1951279284644627287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001006 (A002262 n).toNat * A130595 n|

end

end A091187.P1951279284644627287

namespace A091187

/-- `abs(A001006(A002262(n))*A130595(n))` -/
def P1951279284644627287.Spec : Prop :=
  ∀ n, P1951279284644627287.a n = A091187 (n + 1)

end A091187

/-! ## A091187.P15120012770282500056

`abs(A064645(A112367(n))*A117440(n))`
-/

namespace A091187.P15120012770282500056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A064645 (A112367 n).toNat * A117440 n|

end

end A091187.P15120012770282500056

namespace A091187

/-- `abs(A064645(A112367(n))*A117440(n))` -/
def P15120012770282500056.Spec : Prop :=
  ∀ n, P15120012770282500056.a n = A091187 (n + 1)

end A091187

/-! ## A091187.P15163699516887298207

`Δ[A102363(n)]*A001006(A002262(n))`
-/

namespace A091187.P15163699516887298207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A001006 (A002262 n).toNat

end

end A091187.P15163699516887298207

namespace A091187

/-- `Δ[A102363(n)]*A001006(A002262(n))` -/
def P15163699516887298207.Spec : Prop :=
  ∀ n, P15163699516887298207.a n = A091187 (n + 1)

end A091187

/-! ## A091187.P15227796770801640230

`Δ[A102363(n)]*A064645(A112367(n))`
-/

namespace A091187.P15227796770801640230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A064645 (A112367 n).toNat

end

end A091187.P15227796770801640230

namespace A091187

/-- `Δ[A102363(n)]*A064645(A112367(n))` -/
def P15227796770801640230.Spec : Prop :=
  ∀ n, P15227796770801640230.a n = A091187 (n + 1)

end A091187

/-! ## A091187.P7484689352192758669

`A001006(A144328(n+1))*A007318(n)`
-/

namespace A091187.P7484689352192758669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001006 (A144328 (n + 1)).toNat * A007318 n

end

end A091187.P7484689352192758669

namespace A091187

/-- `A001006(A144328(n+1))*A007318(n)` -/
def P7484689352192758669.Spec : Prop :=
  ∀ n, P7484689352192758669.a n = A091187 (n + 1)

end A091187

/-! ## A091187.P634089597036016417

`A001006(A002260(n+1)-1)*A007318(n)`
-/

namespace A091187.P634089597036016417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001006 (A002260 (n + 1) - 1).toNat * A007318 n

end

end A091187.P634089597036016417

namespace A091187

/-- `A001006(A002260(n+1)-1)*A007318(n)` -/
def P634089597036016417.Spec : Prop :=
  ∀ n, P634089597036016417.a n = A091187 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P634089597036016417.correct : P634089597036016417.Spec := by
  intro n
  simp only [A091187, Nat.add_sub_cancel, A091187.P634089597036016417.a, A091187.P5641360087202149170.a, A001006, A001006.P11199602840237397285.a, A002260, A002260.P9170571874073898642.a, A002262, A002262.P17823619022233514403.a, A007318, A007318.P11755526479805562006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A091187

/-!
# A091188: G.f. A(x) satisfies both A(-x)*A(x) = A(x^2) and xA(x)^2 = B(xA(x^2)) where B(x) = x*(1+x)/(1-x).

The programs for A091188, there is no canonical definition to state claims against.
-/

/-! ## A091188.P11675093183076076157

`A094275(A195865(n))`
-/

namespace A091188.P11675093183076076157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094275 (A195865 n).toNat

end

end A091188.P11675093183076076157

/-! ## A091188.P5562548772865762694

`A194966(A222006(n))`
-/

namespace A091188.P5562548772865762694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194966 (A222006 n).toNat

end

end A091188.P5562548772865762694

/-! ## A091188.P13742810323020600809

`A121902(22*A157253(n))`
-/

namespace A091188.P13742810323020600809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121902 (22 * A157253 n).toNat

end

end A091188.P13742810323020600809

/-! ## A091188.P16627239283462961945

`A195865(n)-A048831(A146450(n+2))`
-/

namespace A091188.P16627239283462961945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195865 n - A048831 (A146450 (n + 2)).toNat

end

end A091188.P16627239283462961945

/-! ## A091188.P4562805576349489527

`A094275(A222006(n))-A297861(A187187(n+1))`
-/

namespace A091188.P4562805576349489527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094275 (A222006 n).toNat - A297861 (A187187 (n + 1)).toNat

end

end A091188.P4562805576349489527

/-!
# A091190: G.f. A(x) satisfies x*A(x)^3 = B(x*A(x^3)) where B(x) = x/(1 - 3*x).

The programs for A091190, there is no canonical definition to state claims against.
-/

/-! ## A091190.P15452211936389923362

`A254730(A148572(n))+A115390(n)`
-/

namespace A091190.P15452211936389923362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254730 (A148572 n).toNat + A115390 n

end

end A091190.P15452211936389923362

/-! ## A091190.P17753535491149318253

`A342097(A181061(n))+A115390(n)`
-/

namespace A091190.P17753535491149318253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342097 (A181061 n).toNat + A115390 n

end

end A091190.P17753535491149318253

/-! ## A091190.P617524733026880485

`A376934(A376948(n))+A115390(n)`
-/

namespace A091190.P617524733026880485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376934 (A376948 n).toNat + A115390 n

end

end A091190.P617524733026880485

/-! ## A091190.P5591505191037933990

`A264228(n+1)-A118199(A309861(n))`
-/

namespace A091190.P5591505191037933990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264228 (n + 1) - A118199 (A309861 n).toNat

end

end A091190.P5591505191037933990

/-! ## A091190.P8331500410356554434

`A115390(n)+A115364(A323352(2*n+1))`
-/

namespace A091190.P8331500410356554434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115390 n + A115364 (A323352 (2 * n + 1)).toNat

end

end A091190.P8331500410356554434

/-!
# A091191: Primitive abundant numbers: abundant numbers (A005101) having no abundant proper divisor.

The programs for A091191, there is no canonical definition to state claims against.
-/

/-! ## A091191.P17270739251435136190

`∪[A071395(n+1), A275082(n+1)]`
-/

namespace A091191.P17270739251435136190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A091191.P17270739251435136190

/-! ## A091191.P12288675065217221674

`filter[A305800(n+1), A294930(#)]`
-/

namespace A091191.P12288675065217221674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P12288675065217221674

/-! ## A091191.P15774171640818333829

`filter[A305801(n+1), A294930(#)]`
-/

namespace A091191.P15774171640818333829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P15774171640818333829

/-! ## A091191.P7197086330211142020

`filter[A305890(n+1), A294930(#)]`
-/

namespace A091191.P7197086330211142020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P7197086330211142020

/-! ## A091191.P2438244609592630153

`filter[A305900(n+1), A294930(#)]`
-/

namespace A091191.P2438244609592630153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P2438244609592630153

/-! ## A091191.P7557856490892293956

`filter[A305903(n+1), A294930(#)]`
-/

namespace A091191.P7557856490892293956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P7557856490892293956

/-! ## A091191.P13070469855099176467

`filter[A305904(n+1), A294930(#)]`
-/

namespace A091191.P13070469855099176467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P13070469855099176467

/-! ## A091191.P14054539860599707770

`filter[A305976(n+1), A294930(#)]`
-/

namespace A091191.P14054539860599707770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P14054539860599707770

/-! ## A091191.P12817655993793704169

`filter[A305979(n+1), A294930(#)]`
-/

namespace A091191.P12817655993793704169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P12817655993793704169

/-! ## A091191.P5478995480963775348

`filter[A319351(n+1), A294930(#)]`
-/

namespace A091191.P5478995480963775348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319351 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P5478995480963775348

/-! ## A091191.P4917614043397942631

`filter[A319704(n+1), A294930(#)]`
-/

namespace A091191.P4917614043397942631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P4917614043397942631

/-! ## A091191.P17214549387089395270

`filter[A319707(n+1), A294930(#)]`
-/

namespace A091191.P17214549387089395270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P17214549387089395270

/-! ## A091191.P9198186462467286068

`filter[A331304(n+1), A294930(#)]`
-/

namespace A091191.P9198186462467286068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P9198186462467286068

/-! ## A091191.P14115655573815148116

`filter[A379000(n+1), A294930(#)]`
-/

namespace A091191.P14115655573815148116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P14115655573815148116

/-! ## A091191.P5196589082670433899

`filter[A379051(n+1), A294930(#)]`
-/

namespace A091191.P5196589082670433899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P5196589082670433899

/-! ## A091191.P16441552737331396871

`filter[A379053(n+1), A294930(#)]`
-/

namespace A091191.P16441552737331396871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379053 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P16441552737331396871

/-! ## A091191.P17452652278627128973

`filter[A326133(n+1), A294930(#)]`
-/

namespace A091191.P17452652278627128973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326133 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P17452652278627128973

/-! ## A091191.P1419268332517275772

`filter[A332900(n+1), A294930(#)]`
-/

namespace A091191.P1419268332517275772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P1419268332517275772

/-! ## A091191.P5481742488801090512

`filter[A181487(n+1), A294930(#)]`
-/

namespace A091191.P5481742488801090512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181487 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P5481742488801090512

/-! ## A091191.P912988314198405360

`filter[A344180(n), A294930(#)]`
-/

namespace A091191.P912988314198405360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294930 (f1 j).toNat = 1) n)

end

end A091191.P912988314198405360

/-!
# A091192: Abundant numbers having at least one abundant proper divisor.

The programs for A091192, the canonical program `A091192.P718814886778094083` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091192 has offset 1).

The definition of A091192 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091192.P718814886778094083

`eq[A294930(n+1), A294935(n+1)]+1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A091192

/-- `eq[A294930(n+1), A294935(n+1)]+1` -/
def P718814886778094083.Spec : Prop :=
  ∀ n, (P718814886778094083.a n : ℤ) = A091192 (n + 1)

theorem P718814886778094083.correct : P718814886778094083.Spec := by
  intro n
  simp only [A091192, Nat.add_sub_cancel]

end A091192

/-! ## A091192.P12125801027953513315

`lt[0, A294889(n+1)]+1`
-/

namespace A091192.P12125801027953513315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294889 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091192.P12125801027953513315

namespace A091192

/-- `lt[0, A294889(n+1)]+1` -/
def P12125801027953513315.Spec : Prop :=
  ∀ n, (P12125801027953513315.a n : ℤ) = A091192 (n + 1)

end A091192

/-! ## A091192.P8042892690834061966

`lt[1, A080224(n+1)]+1`
-/

namespace A091192.P8042892690834061966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080224 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A091192.P8042892690834061966

namespace A091192

/-- `lt[1, A080224(n+1)]+1` -/
def P8042892690834061966.Spec : Prop :=
  ∀ n, (P8042892690834061966.a n : ℤ) = A091192 (n + 1)

end A091192

/-! ## A091192.P13808216534877708110

`lt[0, A294889(A028310(n))]`
-/

namespace A091192.P13808216534877708110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294889 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091192.P13808216534877708110

namespace A091192

/-- `lt[0, A294889(A028310(n))]` -/
def P13808216534877708110.Spec : Prop :=
  ∀ n, (P13808216534877708110.a n : ℤ) = A091192 (n + 1)

end A091192

/-! ## A091192.P15608997825723825587

`lt[n, A187795(A004277(n)-n)]`
-/

namespace A091192.P15608997825723825587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187795 (A004277 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A091192.P15608997825723825587

namespace A091192

/-- `lt[n, A187795(A004277(n)-n)]` -/
def P15608997825723825587.Spec : Prop :=
  ∀ n, (P15608997825723825587.a n : ℤ) = A091192 (n + 1)

end A091192

/-! ## A091192.P17702098088101979818

`eq[1, A036262(a(A080224(n)))]` with `a(0)=2, a(1)=2`
-/

namespace A091192.P17702098088101979818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f2 =>
  A036262 (f2 (A080224 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091192.P17702098088101979818

namespace A091192

/-- `eq[1, A036262(a(A080224(n)))]` -/
def P17702098088101979818.Spec : Prop :=
  ∀ n, (P17702098088101979818.a n : ℤ) = A091192 (n + 1)

end A091192

/-! ## A091192.P16156661503139547438

`eq[1, A036987(a(A080224(n)))]` with `a(0)=2, a(1)=2`
-/

namespace A091192.P16156661503139547438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f2 =>
  A036987 (f2 (A080224 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091192.P16156661503139547438

namespace A091192

/-- `eq[1, A036987(a(A080224(n)))]` -/
def P16156661503139547438.Spec : Prop :=
  ∀ n, (P16156661503139547438.a n : ℤ) = A091192 (n + 1)

end A091192

/-! ## A091192.P2287531519874382444

`eq[1, A003114(a(A080224(n)))]` with `a(0)=4, a(1)=4`
-/

namespace A091192.P2287531519874382444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 4] fun n f2 =>
  A003114 (f2 (A080224 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091192.P2287531519874382444

namespace A091192

/-- `eq[1, A003114(a(A080224(n)))]` -/
def P2287531519874382444.Spec : Prop :=
  ∀ n, (P2287531519874382444.a n : ℤ) = A091192 (n + 1)

end A091192

/-! ## A091192.P1276631817002007626

`A020725(lt[n+1, A187795(n+1)])`
-/

namespace A091192.P1276631817002007626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187795 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A091192.P1276631817002007626

namespace A091192

/-- `A020725(lt[n+1, A187795(n+1)])` -/
def P1276631817002007626.Spec : Prop :=
  ∀ n, P1276631817002007626.a n = A091192 (n + 1)

end A091192

/-! ## A091192.P3834019242568497603

`A065475(lt[n+1, A187795(n+1)])`
-/

namespace A091192.P3834019242568497603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187795 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A091192.P3834019242568497603

namespace A091192

/-- `A065475(lt[n+1, A187795(n+1)])` -/
def P3834019242568497603.Spec : Prop :=
  ∀ n, P3834019242568497603.a n = A091192 (n + 1)

end A091192

/-! ## A091192.P1911407549544560166

`eq[1, A000010(a(A080224(n)))]` with `a(0)=3, a(1)=3, a(2)=2, a(3)=2`
-/

namespace A091192.P1911407549544560166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 3, 2, 2] fun n f2 =>
  A000010 (f2 (A080224 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A091192.P1911407549544560166

namespace A091192

/-- `eq[1, A000010(a(A080224(n)))]` -/
def P1911407549544560166.Spec : Prop :=
  ∀ n, (P1911407549544560166.a n : ℤ) = A091192 (n + 1)

end A091192

/-! ## A091192.P14375228081061545369

`lt[A294888(n+1), A001065(n+1)]+1`
-/

namespace A091192.P14375228081061545369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294888 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A091192.P14375228081061545369

namespace A091192

/-- `lt[A294888(n+1), A001065(n+1)]+1` -/
def P14375228081061545369.Spec : Prop :=
  ∀ n, (P14375228081061545369.a n : ℤ) = A091192 (n + 1)

end A091192

/-! ## A091192.P16894510021431087056

`A153152(eq[A294930(n+1), A294935(n+1)])`
-/

namespace A091192.P16894510021431087056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294930 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294935 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A091192.P16894510021431087056

namespace A091192

/-- `A153152(eq[A294930(n+1), A294935(n+1)])` -/
def P16894510021431087056.Spec : Prop :=
  ∀ n, P16894510021431087056.a n = A091192 (n + 1)

end A091192

/-! ## A091192.P17631790210519468831

`lt[A028310(n+1), A187795(A028310(n))]`
-/

namespace A091192.P17631790210519468831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187795 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A091192.P17631790210519468831

namespace A091192

/-- `lt[A028310(n+1), A187795(A028310(n))]` -/
def P17631790210519468831.Spec : Prop :=
  ∀ n, (P17631790210519468831.a n : ℤ) = A091192 (n + 1)

end A091192

/-!
# A091193: Smallest number having n abundant divisors.

The programs for A091193, there is no canonical definition to state claims against.
-/

/-! ## A091193.P4929586032155216451

`fo[A080224(n+1)]+1`
-/

namespace A091193.P4929586032155216451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080224 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A091193.P4929586032155216451

/-! ## A091193.P18044759266133730570

`∩[A140470(n+1), A169799(n+1)]`
-/

namespace A091193.P18044759266133730570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140470 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169799 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091193.P18044759266133730570

/-! ## A091193.P5213233057113456741

`∩[A140972(n+1), A169799(n+1)]`
-/

namespace A091193.P5213233057113456741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169799 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A091193.P5213233057113456741

/-!
# A091194: Number of abundant numbers <= n.

The programs for A091194, the canonical program `A091194.P8566147046527148789` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091194 has offset 1).

The definition of A091194 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091194.P13104174834129236963

`∑[1-round(1/∑{d}[1+n, 1/#])]`
-/

namespace A091194.P13104174834129236963
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - SequenceMachineLib.roundAway (1 / (∑ d ∈ Nat.divisors (f2 n), 1 / (d : ℚ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P13104174834129236963

namespace A091194

/-- `∑[1-round(1/∑{d}[1+n, 1/#])]` -/
def P13104174834129236963.Spec : Prop :=
  ∀ n, P13104174834129236963.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P13591881792912262652

`∑[xor(1, round(1/∑{d}[1+n, 1/#]))]`
-/

namespace A091194.P13591881792912262652
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (SequenceMachineLib.roundAway (1 / (∑ d ∈ Nat.divisors (f2 n), 1 / (d : ℚ))))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P13591881792912262652

namespace A091194

/-- `∑[xor(1, round(1/∑{d}[1+n, 1/#]))]` -/
def P13591881792912262652.Spec : Prop :=
  ∀ n, P13591881792912262652.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P971326074455499932

`∑[floor(∑{d}[n+1, #]/(2*(n+2)))]`
-/

namespace A091194.P971326074455499932
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℚ) / (2 * (n + 2) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P971326074455499932

namespace A091194

/-- `∑[floor(∑{d}[n+1, #]/(2*(n+2)))]` -/
def P971326074455499932.Spec : Prop :=
  ∀ n, P971326074455499932.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P11637636601145144924

`∑[round(∑{d}[n+1, #/(4*(n+2))])]`
-/

namespace A091194.P11637636601145144924
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ d ∈ Nat.divisors (f2 n), (d : ℚ) / (4 * (n + 2) : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P11637636601145144924

namespace A091194

/-- `∑[round(∑{d}[n+1, #/(4*(n+2))])]` -/
def P11637636601145144924.Spec : Prop :=
  ∀ n, P11637636601145144924.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P16706754544554911129

`∑[round(∑{d}[n+1, #/4]/(n+2))]`
-/

namespace A091194.P16706754544554911129
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((∑ d ∈ Nat.divisors (f2 n), (d : ℚ) / 4) / (n + 2 : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P16706754544554911129

namespace A091194

/-- `∑[round(∑{d}[n+1, #/4]/(n+2))]` -/
def P16706754544554911129.Spec : Prop :=
  ∀ n, P16706754544554911129.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P1491694634452541079

`∑[char[lt[2*n+3, ∑{d}[n+1, #]]]]`
-/

namespace A091194.P1491694634452541079
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f5 n), d

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j < f4 j) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P1491694634452541079

namespace A091194

/-- `∑[char[lt[2*n+3, ∑{d}[n+1, #]]]]` -/
def P1491694634452541079.Spec : Prop :=
  ∀ n, (P1491694634452541079.a n : ℤ) = A091194 (n + 1)

end A091194

/-! ## A091194.P7052326292543804829

`a(n-1)+1-round(1/∑{d}[n+1, 1/#])` with `a(0)=0`
-/

namespace A091194.P7052326292543804829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (1 - SequenceMachineLib.roundAway (1 / (∑ d ∈ Nat.divisors (f1 n), 1 / (d : ℚ))))

end

end A091194.P7052326292543804829

namespace A091194

/-- `a(n-1)+1-round(1/∑{d}[n+1, 1/#])` -/
def P7052326292543804829.Spec : Prop :=
  ∀ n, P7052326292543804829.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P11055205180044097562

`∑[A294937(1+n)]`
-/

namespace A091194.P11055205180044097562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294937 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P11055205180044097562

namespace A091194

/-- `∑[A294937(1+n)]` -/
def P11055205180044097562.Spec : Prop :=
  ∀ n, P11055205180044097562.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P9410083603094079613

`∑[1-A294935(n+1)]`
-/

namespace A091194.P9410083603094079613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A294935 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P9410083603094079613

namespace A091194

/-- `∑[1-A294935(n+1)]` -/
def P9410083603094079613.Spec : Prop :=
  ∀ n, P9410083603094079613.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P12498898114513627563

`∑[A060862(n+1)%2]`
-/

namespace A091194.P12498898114513627563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060862 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P12498898114513627563

namespace A091194

/-- `∑[A060862(n+1)%2]` -/
def P12498898114513627563.Spec : Prop :=
  ∀ n, P12498898114513627563.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P14676795651361685167

`fp[A005101(n+1)-1]`
-/

namespace A091194.P14676795651361685167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005101 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A091194.P14676795651361685167

namespace A091194

/-- `fp[A005101(n+1)-1]` -/
def P14676795651361685167.Spec : Prop :=
  ∀ n, (P14676795651361685167.a n : ℤ) = A091194 (n + 1)

end A091194

/-! ## A091194.P572636340015894510

`∑[ceil(sin(A082551(n+1)))]`
-/

namespace A091194.P572636340015894510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin (A082551 (n + 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P572636340015894510

namespace A091194

/-- `∑[ceil(sin(A082551(n+1)))]` -/
def P572636340015894510.Spec : Prop :=
  ∀ n, P572636340015894510.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P3114317032624137577

`∑[1-round((n+1)/A000203(n+1))]`
-/

namespace A091194.P3114317032624137577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A000203 (n + 1) : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P3114317032624137577

namespace A091194

/-- `∑[1-round((n+1)/A000203(n+1))]` -/
def P3114317032624137577.Spec : Prop :=
  ∀ n, P3114317032624137577.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P8566147046527148789

`∑[round(A001065(n+1)/(2*n+3))]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A091194

/-- `∑[round(A001065(n+1)/(2*n+3))]` -/
def P8566147046527148789.Spec : Prop :=
  ∀ n, P8566147046527148789.a n = A091194 (n + 1)

theorem P8566147046527148789.correct : P8566147046527148789.Spec := by
  intro n
  simp only [A091194, Nat.add_sub_cancel]

end A091194

/-! ## A091194.P18359999162752618373

`∑[floor(A245092(2*n+1)/(2*n+3))]`
-/

namespace A091194.P18359999162752618373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A245092 (2 * n + 1) : ℚ) / (2 * n + 3 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P18359999162752618373

namespace A091194

/-- `∑[floor(A245092(2*n+1)/(2*n+3))]` -/
def P18359999162752618373.Spec : Prop :=
  ∀ n, P18359999162752618373.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P16296895731314314647

`A256562(n+1)-A392332(n+1)`
-/

namespace A091194.P16296895731314314647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256562 (n + 1) - A392332 (n + 1)

end

end A091194.P16296895731314314647

namespace A091194

/-- `A256562(n+1)-A392332(n+1)` -/
def P16296895731314314647.Spec : Prop :=
  ∀ n, P16296895731314314647.a n = A091194 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16296895731314314647.correct : P16296895731314314647.Spec := by
  intro n
  simp only [A091194, Nat.add_sub_cancel, A091194.P16296895731314314647.a, A091194.P8566147046527148789.f1, A091194.P8566147046527148789.a, A001065, A001065.P4097147489331274860.a, A256562, A256562.P5087705656296377979.f2, A256562.P5087705656296377979.f3, A256562.P5087705656296377979.f1, A256562.P5087705656296377979.a, A392332, A392332.P10626276045092877156.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A091194

/-! ## A091194.P14795192412479590028

`∑[A294936(A082551(n+1)²+n)]`
-/

namespace A091194.P14795192412479590028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294936 (A082551 (n + 1) ^ 2 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P14795192412479590028

namespace A091194

/-- `∑[A294936(A082551(n+1)²+n)]` -/
def P14795192412479590028.Spec : Prop :=
  ∀ n, P14795192412479590028.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P17561993836204586994

`∑[A294934(n+1)+A082551(n+1)]`
-/

namespace A091194.P17561993836204586994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294934 (n + 1) + A082551 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P17561993836204586994

namespace A091194

/-- `∑[A294934(n+1)+A082551(n+1)]` -/
def P17561993836204586994.Spec : Prop :=
  ∀ n, P17561993836204586994.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P10361369428262259022

`∑[A082551(n+1)*A294936(n+1)]`
-/

namespace A091194.P10361369428262259022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082551 (n + 1) * A294936 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091194.P10361369428262259022

namespace A091194

/-- `∑[A082551(n+1)*A294936(n+1)]` -/
def P10361369428262259022.Spec : Prop :=
  ∀ n, P10361369428262259022.a n = A091194 (n + 1)

end A091194

/-! ## A091194.P9162319147583279807

`A001222(floor(A000203(n+1)/(n+2)))+a(n-1)` with `a(0)=0`
-/

namespace A091194.P9162319147583279807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A001222 ⌊(A000203 (n + 1) : ℚ) / (n + 2 : ℚ)⌋.toNat + a (n - 1)

end

end A091194.P9162319147583279807

namespace A091194

/-- `A001222(floor(A000203(n+1)/(n+2)))+a(n-1)` -/
def P9162319147583279807.Spec : Prop :=
  ∀ n, P9162319147583279807.a n = A091194 (n + 1)

end A091194

/-!
# A091195: Number of numbers <= n having only one abundant divisor (A091191).

The programs for A091195, the canonical program `A091195.P16655646601784351201` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A091195 has offset 1).

The definition of A091195 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A091195.P1181706877243546190

`∑[A294930(1+n)]`
-/

namespace A091195.P1181706877243546190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294930 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091195.P1181706877243546190

namespace A091195

/-- `∑[A294930(1+n)]` -/
def P1181706877243546190.Spec : Prop :=
  ∀ n, P1181706877243546190.a n = A091195 (n + 1)

end A091195

/-! ## A091195.P5679127279384799079

`fp[A091191(n+1)-1]`
-/

namespace A091195.P5679127279384799079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091191 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A091195.P5679127279384799079

namespace A091195

/-- `fp[A091191(n+1)-1]` -/
def P5679127279384799079.Spec : Prop :=
  ∀ n, (P5679127279384799079.a n : ℤ) = A091195 (n + 1)

end A091195

/-! ## A091195.P15292495336405125065

`∑[char[A091191(1+n)-1]]`
-/

namespace A091195.P15292495336405125065
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091191 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091195.P15292495336405125065

namespace A091195

/-- `∑[char[A091191(1+n)-1]]` -/
def P15292495336405125065.Spec : Prop :=
  ∀ n, (P15292495336405125065.a n : ℤ) = A091195 (n + 1)

end A091195

/-! ## A091195.P2848743342924182690

`∑[char[A091196(n+1)-1]]`
-/

namespace A091195.P2848743342924182690
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091196 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091195.P2848743342924182690

namespace A091195

/-- `∑[char[A091196(n+1)-1]]` -/
def P2848743342924182690.Spec : Prop :=
  ∀ n, (P2848743342924182690.a n : ℤ) = A091195 (n + 1)

end A091195

/-! ## A091195.P1879995755793650925

`∑[col(C(2, A080224(n+1)))]`
-/

namespace A091195.P1879995755793650925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Nat.choose 2 (A080224 (n + 1)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091195.P1879995755793650925

namespace A091195

/-- `∑[col(C(2, A080224(n+1)))]` -/
def P1879995755793650925.Spec : Prop :=
  ∀ n, (P1879995755793650925.a n : ℤ) = A091195 (n + 1)

end A091195

/-! ## A091195.P16655646601784351201

`∑[A245552(A080224(n+1)²)]`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A091195

/-- `∑[A245552(A080224(n+1)²)]` -/
def P16655646601784351201.Spec : Prop :=
  ∀ n, P16655646601784351201.a n = A091195 (n + 1)

theorem P16655646601784351201.correct : P16655646601784351201.Spec := by
  intro n
  simp only [A091195, Nat.add_sub_cancel]

end A091195

/-! ## A091195.P1735246148568694651

`∑[∑{d}[A080224(n+1), A008683(#)]]`
-/

namespace A091195.P1735246148568694651
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080224 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, A008683 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091195.P1735246148568694651

namespace A091195

/-- `∑[∑{d}[A080224(n+1), A008683(#)]]` -/
def P1735246148568694651.Spec : Prop :=
  ∀ n, P1735246148568694651.a n = A091195 (n + 1)

end A091195

/-! ## A091195.P13905293646490077362

`∑[char[eq[1, A080224(n+1)]]]`
-/

namespace A091195.P13905293646490077362
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080224 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091195.P13905293646490077362

namespace A091195

/-- `∑[char[eq[1, A080224(n+1)]]]` -/
def P13905293646490077362.Spec : Prop :=
  ∀ n, (P13905293646490077362.a n : ℤ) = A091195 (n + 1)

end A091195

/-! ## A091195.P8185751460915130257

`∑[A128834(A001248(A080224(n+1)+1)-1)]`
-/

namespace A091195.P8185751460915130257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128834 (A001248 (A080224 (n + 1) + 1).toNat - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A091195.P8185751460915130257

namespace A091195

/-- `∑[A128834(A001248(A080224(n+1)+1)-1)]` -/
def P8185751460915130257.Spec : Prop :=
  ∀ n, P8185751460915130257.a n = A091195 (n + 1)

end A091195

/-!
# A091196: Smallest abundant divisor of n-th abundant number.

The programs for A091196, there is no canonical definition to state claims against.
-/

/-! ## A091196.P6376703891073741391

`A005101(n+1)/A055642(A136230(2*n))`
-/

namespace A091196.P6376703891073741391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005101 (n + 1) : ℚ) / (A055642 (A136230 (2 * n)).toNat : ℚ)

end

end A091196.P6376703891073741391

/-!
# A091197: Denominators of Taylor series expansion of 3*sin(2*x)/(2*(2+cos(2*x))) (with 0's omitted).

The programs for A091197, there is no canonical definition to state claims against.
-/

/-! ## A091197.P14847208535196590730

`A115184(n+1)/A011782(A005187(n))`
-/

namespace A091197.P14847208535196590730
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115184 (n + 1) : ℚ) / (A011782 (A005187 n).toNat : ℚ)

end

end A091197.P14847208535196590730

/-! ## A091197.P14518365669851155506

`gcd(∏[A141759(n)], A115184(n+1))`
-/

namespace A091197.P14518365669851155506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141759 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∏ j ∈ Finset.range (n + 1), f1 j) (A115184 (n + 1))

end

end A091197.P14518365669851155506

/-!
# A091199: Numbers k such that (6k-3)^2 + 2 is prime.

The programs for A091199, there is no canonical definition to state claims against.
-/

/-! ## A091199.P14662094507643666146

`A056900(n)+1`
-/

namespace A091199.P14662094507643666146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056900 n + 1

end

end A091199.P14662094507643666146

/-! ## A091199.P3517727590613198068

`ceil(A232011(1+n)/2)`
-/

namespace A091199.P3517727590613198068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A232011 (1 + n) : ℚ) / 2⌉

end

end A091199.P3517727590613198068

/-! ## A091199.P12151269300543651780

`(A232011(n+1)+1)/2`
-/

namespace A091199.P12151269300543651780
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A232011 (n + 1) + 1 : ℚ) / 2

end

end A091199.P12151269300543651780

/-! ## A091199.P17711693089419288453

`A002522(n)-(n²-A056900(n))`
-/

namespace A091199.P17711693089419288453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n - ((n ^ 2 : ℤ) - A056900 n)

end

end A091199.P17711693089419288453

/-! ## A091199.P580933165101149213

`ceil(A067201(n+3)/6)`
-/

namespace A091199.P580933165101149213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A067201 (n + 3) : ℚ) / 6⌉

end

end A091199.P580933165101149213

/-! ## A091199.P17317006945670143758

`A000463(A232011(n+1))`
-/

namespace A091199.P17317006945670143758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A232011 (n + 1)).toNat

end

end A091199.P17317006945670143758

/-! ## A091199.P11831539034686376207

`A008619(2*A056900(n))`
-/

namespace A091199.P11831539034686376207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A056900 n).toNat

end

end A091199.P11831539034686376207

/-! ## A091199.P14973702745294359779

`A004525(A232011(n+1)+1)`
-/

namespace A091199.P14973702745294359779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A232011 (n + 1) + 1).toNat

end

end A091199.P14973702745294359779

/-! ## A091199.P6925826409841324646

`A026741(A232011(n+1)+1)`
-/

namespace A091199.P6925826409841324646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A232011 (n + 1) + 1).toNat

end

end A091199.P6925826409841324646

/-! ## A091199.P2953180743740320653

`A060681(A232011(n+1)+1)`
-/

namespace A091199.P2953180743740320653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060681 (A232011 (n + 1) + 1).toNat

end

end A091199.P2953180743740320653

/-! ## A091199.P10006113934918505037

`A160413(A232011(n+1)+1)`
-/

namespace A091199.P10006113934918505037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160413 (A232011 (n + 1) + 1).toNat

end

end A091199.P10006113934918505037

/-! ## A091199.P9507694766879042478

`A242112(A232011(n+1)-1)`
-/

namespace A091199.P9507694766879042478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242112 (A232011 (n + 1) - 1).toNat

end

end A091199.P9507694766879042478

/-! ## A091199.P13631117860273463077

`A001281(A232011(n+1)-1)+1`
-/

namespace A091199.P13631117860273463077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A232011 (n + 1) - 1).toNat + 1

end

end A091199.P13631117860273463077

/-! ## A091199.P2761554388317360063

`A001281(A232011(n+1)+1)`
-/

namespace A091199.P2761554388317360063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A232011 (n + 1) + 1).toNat

end

end A091199.P2761554388317360063

/-! ## A091199.P5990280485685112327

`ceil(A129389(n+1)/6)`
-/

namespace A091199.P5990280485685112327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A129389 (n + 1) : ℚ) / 6⌉

end

end A091199.P5990280485685112327

/-! ## A091199.P13805245124613098017

`A008620((A129389(n+1)+1)/2)`
-/

namespace A091199.P13805245124613098017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (SequenceMachineLib.roundAway ((A129389 (n + 1) + 1 : ℚ) / 2)).toNat

end

end A091199.P13805245124613098017

/-! ## A091199.P5778179426303421742

`A002265(2*(A232011(n+1)+1))`
-/

namespace A091199.P5778179426303421742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * (A232011 (n + 1) + 1)).toNat

end

end A091199.P5778179426303421742

/-! ## A091199.P6617875900491385190

`A026806(A129389(n+1))`
-/

namespace A091199.P6617875900491385190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026806 (A129389 (n + 1)).toNat

end

end A091199.P6617875900491385190

