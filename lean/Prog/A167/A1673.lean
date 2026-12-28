import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.offset_window_closers_references
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.unfold_ring
import Tactics.Generated.window7_closers_references
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A167300: Totally multiplicative sequence with a(p) = 8*(p-2) for prime p.

The programs for A167300, the canonical program `A167300.P9508345572658895137` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167300 has offset 1).

The definition of A167300 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166586, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167300.P9508345572658895137

`A165829(n+1)*A166586(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167300

/-- `A165829(n+1)*A166586(n+1)` -/
def P9508345572658895137.Spec : Prop :=
  ∀ n, P9508345572658895137.a n = A167300 (n + 1)

theorem P9508345572658895137.correct : P9508345572658895137.Spec := by
  intro n
  simp only [A167300, Nat.add_sub_cancel]

end A167300

/-! ## A167300.P4244962030764092236

`8^A001222(n+1)*A166586(n+1)`
-/

namespace A167300.P4244962030764092236
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166586 (n + 1) : ℚ)

end

end A167300.P4244962030764092236

namespace A167300

/-- `8^A001222(n+1)*A166586(n+1)` -/
def P4244962030764092236.Spec : Prop :=
  ∀ n, P4244962030764092236.a n = (A167300 (n + 1) : ℚ)

end A167300

/-! ## A167300.P12113031917127159312

`A061142(n+1)*A167296(n+1)`
-/

namespace A167300.P12113031917127159312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A167296 (n + 1)

end

end A167300.P12113031917127159312

namespace A167300

/-- `A061142(n+1)*A167296(n+1)` -/
def P12113031917127159312.Spec : Prop :=
  ∀ n, P12113031917127159312.a n = A167300 (n + 1)

end A167300

/-! ## A167300.P687004095366564420

`A165825(n+1)*A167294(n+1)`
-/

namespace A167300.P687004095366564420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165825 (n + 1) * A167294 (n + 1)

end

end A167300.P687004095366564420

namespace A167300

/-- `A165825(n+1)*A167294(n+1)` -/
def P687004095366564420.Spec : Prop :=
  ∀ n, P687004095366564420.a n = A167300 (n + 1)

end A167300

/-! ## A167300.P12254031621266546831

`A061142(n+1)²*A167294(n+1)`
-/

namespace A167300.P12254031621266546831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) ^ 2 * A167294 (n + 1)

end

end A167300.P12254031621266546831

namespace A167300

/-- `A061142(n+1)²*A167294(n+1)` -/
def P12254031621266546831.Spec : Prop :=
  ∀ n, P12254031621266546831.a n = A167300 (n + 1)

end A167300

/-! ## A167300.P2377731168363013493

`A167294(A079065(n+1))²*A167294(n+1)`
-/

namespace A167300.P2377731168363013493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167294 (A079065 (n + 1)).toNat ^ 2 * A167294 (n + 1)

end

end A167300.P2377731168363013493

namespace A167300

/-- `A167294(A079065(n+1))²*A167294(n+1)` -/
def P2377731168363013493.Spec : Prop :=
  ∀ n, P2377731168363013493.a n = A167300 (n + 1)

end A167300

/-! ## A167300.P8845720428740286297

`A061142(n+1)*A165825(n+1)*A166586(n+1)`
-/

namespace A167300.P8845720428740286297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A165825 (n + 1) * A166586 (n + 1)

end

end A167300.P8845720428740286297

namespace A167300

/-- `A061142(n+1)*A165825(n+1)*A166586(n+1)` -/
def P8845720428740286297.Spec : Prop :=
  ∀ n, P8845720428740286297.a n = A167300 (n + 1)

end A167300

/-! ## A167300.P17005955198290829478

`A166586(n+1)/A003959(n+1)*A166648(n+1)`
-/

namespace A167300.P17005955198290829478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166586 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166648 (n + 1) : ℚ)

end

end A167300.P17005955198290829478

namespace A167300

/-- `A166586(n+1)/A003959(n+1)*A166648(n+1)` -/
def P17005955198290829478.Spec : Prop :=
  ∀ n, P17005955198290829478.a n = (A167300 (n + 1) : ℚ)

end A167300

/-! ## A167300.P13582135136673188706

`A167294(A165824(n+1))²*A167294(n+1)`
-/

namespace A167300.P13582135136673188706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167294 (A165824 (n + 1)).toNat ^ 2 * A167294 (n + 1)

end

end A167300.P13582135136673188706

namespace A167300

/-- `A167294(A165824(n+1))²*A167294(n+1)` -/
def P13582135136673188706.Spec : Prop :=
  ∀ n, P13582135136673188706.a n = A167300 (n + 1)

end A167300

/-! ## A167300.P3140024663382098711

`A167294(n+1)*A248692(A165824(n+1))`
-/

namespace A167300.P3140024663382098711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167294 (n + 1) * A248692 (A165824 (n + 1)).toNat

end

end A167300.P3140024663382098711

namespace A167300

/-- `A167294(n+1)*A248692(A165824(n+1))` -/
def P3140024663382098711.Spec : Prop :=
  ∀ n, P3140024663382098711.a n = A167300 (n + 1)

end A167300

/-! ## A167300.P15012842855250138135

`A061142((n+1)²)*A167294(n+1)`
-/

namespace A167300.P15012842855250138135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 ((n + 1) ^ 2) * A167294 (n + 1)

end

end A167300.P15012842855250138135

namespace A167300

/-- `A061142((n+1)²)*A167294(n+1)` -/
def P15012842855250138135.Spec : Prop :=
  ∀ n, P15012842855250138135.a n = A167300 (n + 1)

end A167300

/-!
# A167301: Totally multiplicative sequence with a(p) = 9*(p-2) for prime p.

The programs for A167301, the canonical program `A167301.P17273096670180522839` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167301 has offset 1).

The definition of A167301 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166586, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167301.P17273096670180522839

`A165830(n+1)*A166586(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167301

/-- `A165830(n+1)*A166586(n+1)` -/
def P17273096670180522839.Spec : Prop :=
  ∀ n, P17273096670180522839.a n = A167301 (n + 1)

theorem P17273096670180522839.correct : P17273096670180522839.Spec := by
  intro n
  simp only [A167301, Nat.add_sub_cancel]

end A167301

/-! ## A167301.P12375737032650140161

`9^A001222(n+1)*A166586(n+1)`
-/

namespace A167301.P12375737032650140161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166586 (n + 1) : ℚ)

end

end A167301.P12375737032650140161

namespace A167301

/-- `9^A001222(n+1)*A166586(n+1)` -/
def P12375737032650140161.Spec : Prop :=
  ∀ n, P12375737032650140161.a n = (A167301 (n + 1) : ℚ)

end A167301

/-! ## A167301.P11363802363191176806

`A079065(n+1)*A167295(n+1)`
-/

namespace A167301.P11363802363191176806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079065 (n + 1) * A167295 (n + 1)

end

end A167301.P11363802363191176806

namespace A167301

/-- `A079065(n+1)*A167295(n+1)` -/
def P11363802363191176806.Spec : Prop :=
  ∀ n, P11363802363191176806.a n = A167301 (n + 1)

end A167301

/-! ## A167301.P2360026334412361710

`A165824(n+1)*A167295(n+1)`
-/

namespace A167301.P2360026334412361710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (n + 1) * A167295 (n + 1)

end

end A167301.P2360026334412361710

namespace A167301

/-- `A165824(n+1)*A167295(n+1)` -/
def P2360026334412361710.Spec : Prop :=
  ∀ n, P2360026334412361710.a n = A167301 (n + 1)

end A167301

/-! ## A167301.P11465448952789172393

`A079065(n+1)²*A166586(n+1)`
-/

namespace A167301.P11465448952789172393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079065 (n + 1) ^ 2 * A166586 (n + 1)

end

end A167301.P11465448952789172393

namespace A167301

/-- `A079065(n+1)²*A166586(n+1)` -/
def P11465448952789172393.Spec : Prop :=
  ∀ n, P11465448952789172393.a n = A167301 (n + 1)

end A167301

/-! ## A167301.P9860284727709293341

`A165824(n+1)²*A166586(n+1)`
-/

namespace A167301.P9860284727709293341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (n + 1) ^ 2 * A166586 (n + 1)

end

end A167301.P9860284727709293341

namespace A167301

/-- `A165824(n+1)²*A166586(n+1)` -/
def P9860284727709293341.Spec : Prop :=
  ∀ n, P9860284727709293341.a n = A167301 (n + 1)

end A167301

/-! ## A167301.P4233092069198914588

`A003959(A061142(n+1))*A167295(n+1)`
-/

namespace A167301.P4233092069198914588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A061142 (n + 1)).toNat * A167295 (n + 1)

end

end A167301.P4233092069198914588

namespace A167301

/-- `A003959(A061142(n+1))*A167295(n+1)` -/
def P4233092069198914588.Spec : Prop :=
  ∀ n, P4233092069198914588.a n = A167301 (n + 1)

end A167301

/-! ## A167301.P2736077653923270428

`A003959(A061142(n+1))²*A166586(n+1)`
-/

namespace A167301.P2736077653923270428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A061142 (n + 1)).toNat ^ 2 * A166586 (n + 1)

end

end A167301.P2736077653923270428

namespace A167301

/-- `A003959(A061142(n+1))²*A166586(n+1)` -/
def P2736077653923270428.Spec : Prop :=
  ∀ n, P2736077653923270428.a n = A167301 (n + 1)

end A167301

/-! ## A167301.P1736261711196083274

`A166643(n+1)/A003959(n+1)*A167295(n+1)`
-/

namespace A167301.P1736261711196083274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166643 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167295 (n + 1) : ℚ)

end

end A167301.P1736261711196083274

namespace A167301

/-- `A166643(n+1)/A003959(n+1)*A167295(n+1)` -/
def P1736261711196083274.Spec : Prop :=
  ∀ n, P1736261711196083274.a n = (A167301 (n + 1) : ℚ)

end A167301

/-! ## A167301.P214215838132908726

`(A165824(n+1)/A061142(n+1))²*A167296(n+1)`
-/

namespace A167301.P214215838132908726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A165824 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)) ^ 2 * (A167296 (n + 1) : ℚ)

end

end A167301.P214215838132908726

namespace A167301

/-- `(A165824(n+1)/A061142(n+1))²*A167296(n+1)` -/
def P214215838132908726.Spec : Prop :=
  ∀ n, P214215838132908726.a n = (A167301 (n + 1) : ℚ)

end A167301

/-! ## A167301.P16226331920831226019

`A165824(n+1)²/A165825(n+1)*A167296(n+1)`
-/

namespace A167301.P16226331920831226019
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) ^ 2 : ℚ) / (A165825 (n + 1) : ℚ) * (A167296 (n + 1) : ℚ)

end

end A167301.P16226331920831226019

namespace A167301

/-- `A165824(n+1)²/A165825(n+1)*A167296(n+1)` -/
def P16226331920831226019.Spec : Prop :=
  ∀ n, P16226331920831226019.a n = (A167301 (n + 1) : ℚ)

end A167301

/-! ## A167301.P7327918834123329223

`A003959(A165825(n+1))*A166586(n+1)`
-/

namespace A167301.P7327918834123329223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A165825 (n + 1)).toNat * A166586 (n + 1)

end

end A167301.P7327918834123329223

namespace A167301

/-- `A003959(A165825(n+1))*A166586(n+1)` -/
def P7327918834123329223.Spec : Prop :=
  ∀ n, P7327918834123329223.a n = A167301 (n + 1)

end A167301

/-! ## A167301.P6764899369153887730

`A165824(A003961(n+1))*A165824(n+1)*A166586(n+1)`
-/

namespace A167301.P6764899369153887730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (A003961 (n + 1)).toNat * A165824 (n + 1) * A166586 (n + 1)

end

end A167301.P6764899369153887730

namespace A167301

/-- `A165824(A003961(n+1))*A165824(n+1)*A166586(n+1)` -/
def P6764899369153887730.Spec : Prop :=
  ∀ n, P6764899369153887730.a n = A167301 (n + 1)

end A167301

/-! ## A167301.P9097179497875238903

`A079065((n+1)²)*A166586(n+1)`
-/

namespace A167301.P9097179497875238903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079065 ((n + 1) ^ 2) * A166586 (n + 1)

end

end A167301.P9097179497875238903

namespace A167301

/-- `A079065((n+1)²)*A166586(n+1)` -/
def P9097179497875238903.Spec : Prop :=
  ∀ n, P9097179497875238903.a n = A167301 (n + 1)

end A167301

/-! ## A167301.P1968003076273409664

`A165824((n+1)²)*A166586(n+1)`
-/

namespace A167301.P1968003076273409664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 ((n + 1) ^ 2) * A166586 (n + 1)

end

end A167301.P1968003076273409664

namespace A167301

/-- `A165824((n+1)²)*A166586(n+1)` -/
def P1968003076273409664.Spec : Prop :=
  ∀ n, P1968003076273409664.a n = A167301 (n + 1)

end A167301

/-! ## A167301.P15916964888060492699

`A165824((n+1)²)/A165825(n+1)*A167296(n+1)`
-/

namespace A167301.P15916964888060492699
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 ((n + 1) ^ 2) : ℚ) / (A165825 (n + 1) : ℚ) * (A167296 (n + 1) : ℚ)

end

end A167301.P15916964888060492699

namespace A167301

/-- `A165824((n+1)²)/A165825(n+1)*A167296(n+1)` -/
def P15916964888060492699.Spec : Prop :=
  ∀ n, P15916964888060492699.a n = (A167301 (n + 1) : ℚ)

end A167301

/-!
# A167302: Totally multiplicative sequence with a(p) = 10*(p-2) for prime p.

The programs for A167302, the canonical program `A167302.P478153043190130814` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167302 has offset 1).

The definition of A167302 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166586, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167302.P478153043190130814

`A165831(n+1)*A166586(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167302

/-- `A165831(n+1)*A166586(n+1)` -/
def P478153043190130814.Spec : Prop :=
  ∀ n, P478153043190130814.a n = A167302 (n + 1)

theorem P478153043190130814.correct : P478153043190130814.Spec := by
  intro n
  simp only [A167302, Nat.add_sub_cancel]

end A167302

/-! ## A167302.P8163527713654400594

`10^A001222(n+1)*A166586(n+1)`
-/

namespace A167302.P8163527713654400594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166586 (n + 1) : ℚ)

end

end A167302.P8163527713654400594

namespace A167302

/-- `10^A001222(n+1)*A166586(n+1)` -/
def P8163527713654400594.Spec : Prop :=
  ∀ n, P8163527713654400594.a n = (A167302 (n + 1) : ℚ)

end A167302

/-! ## A167302.P8817422685566507299

`A061142(1+n)*A167297(n+1)`
-/

namespace A167302.P8817422685566507299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (1 + n) * A167297 (n + 1)

end

end A167302.P8817422685566507299

namespace A167302

/-- `A061142(1+n)*A167297(n+1)` -/
def P8817422685566507299.Spec : Prop :=
  ∀ n, P8817422685566507299.a n = A167302 (n + 1)

end A167302

/-! ## A167302.P18378452894070446921

`A165826(n+1)*A167294(n+1)`
-/

namespace A167302.P18378452894070446921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165826 (n + 1) * A167294 (n + 1)

end

end A167302.P18378452894070446921

namespace A167302

/-- `A165826(n+1)*A167294(n+1)` -/
def P18378452894070446921.Spec : Prop :=
  ∀ n, P18378452894070446921.a n = A167302 (n + 1)

end A167302

/-! ## A167302.P5425663853812590958

`lcm(A061142(n+1), A167297(n+1))`
-/

namespace A167302.P5425663853812590958
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A061142 (n + 1)) (A167297 (n + 1))

end

end A167302.P5425663853812590958

namespace A167302

/-- `lcm(A061142(n+1), A167297(n+1))` -/
def P5425663853812590958.Spec : Prop :=
  ∀ n, (P5425663853812590958.a n : ℤ) = A167302 (n + 1)

end A167302

/-! ## A167302.P10808653878548436154

`2^A001222(n+1)*A167297(n+1)`
-/

namespace A167302.P10808653878548436154
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A167297 (n + 1) : ℚ)

end

end A167302.P10808653878548436154

namespace A167302

/-- `2^A001222(n+1)*A167297(n+1)` -/
def P10808653878548436154.Spec : Prop :=
  ∀ n, P10808653878548436154.a n = (A167302 (n + 1) : ℚ)

end A167302

/-! ## A167302.P17898559961881701786

`A166652(A061142(n+1))*A167294(n+1)`
-/

namespace A167302.P17898559961881701786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166652 (A061142 (n + 1)).toNat * A167294 (n + 1)

end

end A167302.P17898559961881701786

namespace A167302

/-- `A166652(A061142(n+1))*A167294(n+1)` -/
def P17898559961881701786.Spec : Prop :=
  ∀ n, P17898559961881701786.a n = A167302 (n + 1)

end A167302

/-! ## A167302.P7313883648404709529

`A166586(n+1)/A003959(n+1)*A166650(n+1)`
-/

namespace A167302.P7313883648404709529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166586 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166650 (n + 1) : ℚ)

end

end A167302.P7313883648404709529

namespace A167302

/-- `A166586(n+1)/A003959(n+1)*A166650(n+1)` -/
def P7313883648404709529.Spec : Prop :=
  ∀ n, P7313883648404709529.a n = (A167302 (n + 1) : ℚ)

end A167302

/-! ## A167302.P2803148571346684324

`A166589(A165826(n+1))*A167297(n+1)`
-/

namespace A167302.P2803148571346684324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166589 (A165826 (n + 1)).toNat * A167297 (n + 1)

end

end A167302.P2803148571346684324

namespace A167302

/-- `A166589(A165826(n+1))*A167297(n+1)` -/
def P2803148571346684324.Spec : Prop :=
  ∀ n, P2803148571346684324.a n = A167302 (n + 1)

end A167302

/-! ## A167302.P12932980540156702729

`A166586(n+1)*A167315(A165826(n+1))`
-/

namespace A167302.P12932980540156702729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166586 (n + 1) * A167315 (A165826 (n + 1)).toNat

end

end A167302.P12932980540156702729

namespace A167302

/-- `A166586(n+1)*A167315(A165826(n+1))` -/
def P12932980540156702729.Spec : Prop :=
  ∀ n, P12932980540156702729.a n = A167302 (n + 1)

end A167302

/-!
# A167303: Totally multiplicative sequence with a(p) = 2*(p+2) for prime p.

The programs for A167303, the canonical program `A167303.P11363284462893750900` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167303 has offset 1).

The definition of A167303 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166590, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167303.P11363284462893750900

`A061142(n+1)*A166590(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167303

/-- `A061142(n+1)*A166590(n+1)` -/
def P11363284462893750900.Spec : Prop :=
  ∀ n, P11363284462893750900.a n = A167303 (n + 1)

theorem P11363284462893750900.correct : P11363284462893750900.Spec := by
  intro n
  simp only [A167303, Nat.add_sub_cancel]

end A167303

/-! ## A167303.P13707650689252203152

`2^A001222(n+1)*A166590(n+1)`
-/

namespace A167303.P13707650689252203152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166590 (n + 1) : ℚ)

end

end A167303.P13707650689252203152

namespace A167303

/-- `2^A001222(n+1)*A166590(n+1)` -/
def P13707650689252203152.Spec : Prop :=
  ∀ n, P13707650689252203152.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P6708523008777176963

`2^∑{e}[n+1, #]*A166590(n+1)`
-/

namespace A167303.P6708523008777176963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℤ) * A166590 (n + 1)

end

end A167303.P6708523008777176963

namespace A167303

/-- `2^∑{e}[n+1, #]*A166590(n+1)` -/
def P6708523008777176963.Spec : Prop :=
  ∀ n, P6708523008777176963.a n = A167303 (n + 1)

end A167303

/-! ## A167303.P14065941670159764639

`A167305(n+1)/A061142(n+1)`
-/

namespace A167303.P14065941670159764639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167305 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167303.P14065941670159764639

namespace A167303

/-- `A167305(n+1)/A061142(n+1)` -/
def P14065941670159764639.Spec : Prop :=
  ∀ n, P14065941670159764639.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P3210108908588151000

`A167307(n+1)/A165824(n+1)`
-/

namespace A167303.P3210108908588151000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167307 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ)

end

end A167303.P3210108908588151000

namespace A167303

/-- `A167307(n+1)/A165824(n+1)` -/
def P3210108908588151000.Spec : Prop :=
  ∀ n, P3210108908588151000.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P460342714673871964

`A167309(n+1)/A165825(n+1)`
-/

namespace A167303.P460342714673871964
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167309 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ)

end

end A167303.P460342714673871964

namespace A167303

/-- `A167309(n+1)/A165825(n+1)` -/
def P460342714673871964.Spec : Prop :=
  ∀ n, P460342714673871964.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P10239058373687101947

`A167311(n+1)/A165826(n+1)`
-/

namespace A167303.P10239058373687101947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167311 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ)

end

end A167303.P10239058373687101947

namespace A167303

/-- `A167311(n+1)/A165826(n+1)` -/
def P10239058373687101947.Spec : Prop :=
  ∀ n, P10239058373687101947.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P11839519598036490767

`gcd(A167305(n+1), A167307(n+1))`
-/

namespace A167303.P11839519598036490767
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A167305 (n + 1)) (A167307 (n + 1))

end

end A167303.P11839519598036490767

namespace A167303

/-- `gcd(A167305(n+1), A167307(n+1))` -/
def P11839519598036490767.Spec : Prop :=
  ∀ n, (P11839519598036490767.a n : ℤ) = A167303 (n + 1)

end A167303

/-! ## A167303.P7939308529442860787

`gcd(A167309(n+1), A167311(n+1))`
-/

namespace A167303.P7939308529442860787
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A167309 (n + 1)) (A167311 (n + 1))

end

end A167303.P7939308529442860787

namespace A167303

/-- `gcd(A167309(n+1), A167311(n+1))` -/
def P7939308529442860787.Spec : Prop :=
  ∀ n, (P7939308529442860787.a n : ℤ) = A167303 (n + 1)

end A167303

/-! ## A167303.P13019998083107857894

`A167309(n+1)/A061142(n+1)²`
-/

namespace A167303.P13019998083107857894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167309 (n + 1) : ℚ) / (A061142 (n + 1) ^ 2 : ℚ)

end

end A167303.P13019998083107857894

namespace A167303

/-- `A167309(n+1)/A061142(n+1)²` -/
def P13019998083107857894.Spec : Prop :=
  ∀ n, P13019998083107857894.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P12761569212101503238

`A167305(n+1)²/A167309(n+1)`
-/

namespace A167303.P12761569212101503238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167305 (n + 1) ^ 2 : ℚ) / (A167309 (n + 1) : ℚ)

end

end A167303.P12761569212101503238

namespace A167303

/-- `A167305(n+1)²/A167309(n+1)` -/
def P12761569212101503238.Spec : Prop :=
  ∀ n, P12761569212101503238.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P15819932866087672973

`A061142(n+1)/A003958(n+1)*A167346(n+1)`
-/

namespace A167303.P15819932866087672973
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A167346 (n + 1) : ℚ)

end

end A167303.P15819932866087672973

namespace A167303

/-- `A061142(n+1)/A003958(n+1)*A167346(n+1)` -/
def P15819932866087672973.Spec : Prop :=
  ∀ n, P15819932866087672973.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P3068148809591028020

`A061142(n+1)/A003959(n+1)*A167351(n+1)`
-/

namespace A167303.P3068148809591028020
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167351 (n + 1) : ℚ)

end

end A167303.P3068148809591028020

namespace A167303

/-- `A061142(n+1)/A003959(n+1)*A167351(n+1)` -/
def P3068148809591028020.Spec : Prop :=
  ∀ n, P3068148809591028020.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P12302482689242184191

`A166590(n+1)/A003959(n+1)*A166642(n+1)`
-/

namespace A167303.P12302482689242184191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166642 (n + 1) : ℚ)

end

end A167303.P12302482689242184191

namespace A167303

/-- `A166590(n+1)/A003959(n+1)*A166642(n+1)` -/
def P12302482689242184191.Spec : Prop :=
  ∀ n, P12302482689242184191.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P15288590757085047760

`A061142(n+1)/A165824(n+1)*A167304(n+1)`
-/

namespace A167303.P15288590757085047760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167304 (n + 1) : ℚ)

end

end A167303.P15288590757085047760

namespace A167303

/-- `A061142(n+1)/A165824(n+1)*A167304(n+1)` -/
def P15288590757085047760.Spec : Prop :=
  ∀ n, P15288590757085047760.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P18235924182322353727

`A061142(n+1)/A165826(n+1)*A167306(n+1)`
-/

namespace A167303.P18235924182322353727
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167306 (n + 1) : ℚ)

end

end A167303.P18235924182322353727

namespace A167303

/-- `A061142(n+1)/A165826(n+1)*A167306(n+1)` -/
def P18235924182322353727.Spec : Prop :=
  ∀ n, P18235924182322353727.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P11657180379913217628

`A166590(n+1)/A167304(n+1)*A167307(n+1)`
-/

namespace A167303.P11657180379913217628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A167304 (n + 1) : ℚ) * (A167307 (n + 1) : ℚ)

end

end A167303.P11657180379913217628

namespace A167303

/-- `A166590(n+1)/A167304(n+1)*A167307(n+1)` -/
def P11657180379913217628.Spec : Prop :=
  ∀ n, P11657180379913217628.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P15447925756910089241

`A166590(n+1)/A167305(n+1)*A167309(n+1)`
-/

namespace A167303.P15447925756910089241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A167305 (n + 1) : ℚ) * (A167309 (n + 1) : ℚ)

end

end A167303.P15447925756910089241

namespace A167303

/-- `A166590(n+1)/A167305(n+1)*A167309(n+1)` -/
def P15447925756910089241.Spec : Prop :=
  ∀ n, P15447925756910089241.a n = (A167303 (n + 1) : ℚ)

end A167303

/-! ## A167303.P10629140530771724334

`A003958(A165824(n+1))*A166590(n+1)`
-/

namespace A167303.P10629140530771724334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A165824 (n + 1)).toNat * A166590 (n + 1)

end

end A167303.P10629140530771724334

namespace A167303

/-- `A003958(A165824(n+1))*A166590(n+1)` -/
def P10629140530771724334.Spec : Prop :=
  ∀ n, P10629140530771724334.a n = A167303 (n + 1)

end A167303

/-! ## A167303.P1666626916480390994

`A003958(A165827(n+1))/A165827(n+1)*A167307(n+1)`
-/

namespace A167303.P1666626916480390994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (A165827 (n + 1)).toNat : ℚ) / (A165827 (n + 1) : ℚ) * (A167307 (n + 1) : ℚ)

end

end A167303.P1666626916480390994

namespace A167303

/-- `A003958(A165827(n+1))/A165827(n+1)*A167307(n+1)` -/
def P1666626916480390994.Spec : Prop :=
  ∀ n, P1666626916480390994.a n = (A167303 (n + 1) : ℚ)

end A167303

/-!
# A167304: Totally multiplicative sequence with a(p) = 3*(p+2) for prime p.

The programs for A167304, the canonical program `A167304.P2031203534849749010` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167304 has offset 1).

The definition of A167304 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166590, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167304.P2031203534849749010

`A165824(n+1)*A166590(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167304

/-- `A165824(n+1)*A166590(n+1)` -/
def P2031203534849749010.Spec : Prop :=
  ∀ n, P2031203534849749010.a n = A167304 (n + 1)

theorem P2031203534849749010.correct : P2031203534849749010.Spec := by
  intro n
  simp only [A167304, Nat.add_sub_cancel]

end A167304

/-! ## A167304.P10338442527711108065

`3^A001222(n+1)*A166590(n+1)`
-/

namespace A167304.P10338442527711108065
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166590 (n + 1) : ℚ)

end

end A167304.P10338442527711108065

namespace A167304

/-- `3^A001222(n+1)*A166590(n+1)` -/
def P10338442527711108065.Spec : Prop :=
  ∀ n, P10338442527711108065.a n = (A167304 (n + 1) : ℚ)

end A167304

/-! ## A167304.P1277291849356331236

`3^∑{e}[a(n-1)+1, #]*A166590(n+1)` with `a(0)=1`
-/

namespace A167304.P1277291849356331236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℤ) * A166590 (n + 1)

end

end A167304.P1277291849356331236

namespace A167304

/-- `3^∑{e}[a(n-1)+1, #]*A166590(n+1)` -/
def P1277291849356331236.Spec : Prop :=
  ∀ n, P1277291849356331236.a n = A167304 (n + 1)

end A167304

/-! ## A167304.P4600624696655409731

`A167307(n+1)/A061142(n+1)`
-/

namespace A167304.P4600624696655409731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167307 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167304.P4600624696655409731

namespace A167304

/-- `A167307(n+1)/A061142(n+1)` -/
def P4600624696655409731.Spec : Prop :=
  ∀ n, P4600624696655409731.a n = (A167304 (n + 1) : ℚ)

end A167304

/-! ## A167304.P4235991140613281961

`A167310(n+1)/A165824(n+1)`
-/

namespace A167304.P4235991140613281961
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167310 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ)

end

end A167304.P4235991140613281961

namespace A167304

/-- `A167310(n+1)/A165824(n+1)` -/
def P4235991140613281961.Spec : Prop :=
  ∀ n, P4235991140613281961.a n = (A167304 (n + 1) : ℚ)

end A167304

/-! ## A167304.P4888113027447895753

`gcd(A167307(n+1), A167310(n+1))`
-/

namespace A167304.P4888113027447895753
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A167307 (n + 1)) (A167310 (n + 1))

end

end A167304.P4888113027447895753

namespace A167304

/-- `gcd(A167307(n+1), A167310(n+1))` -/
def P4888113027447895753.Spec : Prop :=
  ∀ n, (P4888113027447895753.a n : ℤ) = A167304 (n + 1)

end A167304

/-! ## A167304.P10258759500756743805

`sqrt(A166590(n+1)*A167310(n+1))`
-/

namespace A167304.P10258759500756743805
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A166590 (n + 1) * A167310 (n + 1) : ℝ)

end

end A167304.P10258759500756743805

namespace A167304

/-- `sqrt(A166590(n+1)*A167310(n+1))` -/
def P10258759500756743805.Spec : Prop :=
  ∀ n, P10258759500756743805.a n = (A167304 (n + 1) : ℝ)

end A167304

/-! ## A167304.P11120052633458626177

`A167310(n+1)/sqrt(A165830(n+1))`
-/

namespace A167304.P11120052633458626177
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A167310 (n + 1) : ℝ) / Real.sqrt (A165830 (n + 1) : ℝ)

end

end A167304.P11120052633458626177

namespace A167304

/-- `A167310(n+1)/sqrt(A165830(n+1))` -/
def P11120052633458626177.Spec : Prop :=
  ∀ n, P11120052633458626177.a n = (A167304 (n + 1) : ℝ)

end A167304

/-! ## A167304.P11221010604368549890

`A003959(A061142(n+1))*A166590(n+1)`
-/

namespace A167304.P11221010604368549890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A061142 (n + 1)).toNat * A166590 (n + 1)

end

end A167304.P11221010604368549890

namespace A167304

/-- `A003959(A061142(n+1))*A166590(n+1)` -/
def P11221010604368549890.Spec : Prop :=
  ∀ n, P11221010604368549890.a n = A167304 (n + 1)

end A167304

/-! ## A167304.P6429558247235076788

`A167310(n+1)/A003959(A061142(n+1))`
-/

namespace A167304.P6429558247235076788
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167310 (n + 1) : ℚ) / (A003959 (A061142 (n + 1)).toNat : ℚ)

end

end A167304.P6429558247235076788

namespace A167304

/-- `A167310(n+1)/A003959(A061142(n+1))` -/
def P6429558247235076788.Spec : Prop :=
  ∀ n, P6429558247235076788.a n = (A167304 (n + 1) : ℚ)

end A167304

/-! ## A167304.P13750759236910651240

`A166590(n+1)/A003959(n+1)*A166643(n+1)`
-/

namespace A167304.P13750759236910651240
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166643 (n + 1) : ℚ)

end

end A167304.P13750759236910651240

namespace A167304

/-- `A166590(n+1)/A003959(n+1)*A166643(n+1)` -/
def P13750759236910651240.Spec : Prop :=
  ∀ n, P13750759236910651240.a n = (A167304 (n + 1) : ℚ)

end A167304

/-! ## A167304.P8685858305740798578

`A165824(n+1)/A165825(n+1)*A167305(n+1)`
-/

namespace A167304.P8685858305740798578
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167304.P8685858305740798578

namespace A167304

/-- `A165824(n+1)/A165825(n+1)*A167305(n+1)` -/
def P8685858305740798578.Spec : Prop :=
  ∀ n, P8685858305740798578.a n = (A167304 (n + 1) : ℚ)

end A167304

/-! ## A167304.P4686277697028031309

`A165824(n+1)/A165826(n+1)*A167306(n+1)`
-/

namespace A167304.P4686277697028031309
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167306 (n + 1) : ℚ)

end

end A167304.P4686277697028031309

namespace A167304

/-- `A165824(n+1)/A165826(n+1)*A167306(n+1)` -/
def P4686277697028031309.Spec : Prop :=
  ∀ n, P4686277697028031309.a n = (A167304 (n + 1) : ℚ)

end A167304

/-! ## A167304.P13225816994723492266

`A166633(n+1)/A166634(n+1)*A167305(n+1)`
-/

namespace A167304.P13225816994723492266
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166633 (n + 1) : ℚ) / (A166634 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167304.P13225816994723492266

namespace A167304

/-- `A166633(n+1)/A166634(n+1)*A167305(n+1)` -/
def P13225816994723492266.Spec : Prop :=
  ∀ n, P13225816994723492266.a n = (A167304 (n + 1) : ℚ)

end A167304

/-! ## A167304.P8128560625860451494

`A166633(n+1)/A166635(n+1)*A167306(n+1)`
-/

namespace A167304.P8128560625860451494
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166633 (n + 1) : ℚ) / (A166635 (n + 1) : ℚ) * (A167306 (n + 1) : ℚ)

end

end A167304.P8128560625860451494

namespace A167304

/-- `A166633(n+1)/A166635(n+1)*A167306(n+1)` -/
def P8128560625860451494.Spec : Prop :=
  ∀ n, P8128560625860451494.a n = (A167304 (n + 1) : ℚ)

end A167304

/-! ## A167304.P974043989090588099

`A166590(n+1)/A167303(n+1)*A167307(n+1)`
-/

namespace A167304.P974043989090588099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A167303 (n + 1) : ℚ) * (A167307 (n + 1) : ℚ)

end

end A167304.P974043989090588099

namespace A167304

/-- `A166590(n+1)/A167303(n+1)*A167307(n+1)` -/
def P974043989090588099.Spec : Prop :=
  ∀ n, P974043989090588099.a n = (A167304 (n + 1) : ℚ)

end A167304

/-! ## A167304.P1835498067972174942

`A165824(n+1)/A061142(n+1)²*A167305(n+1)`
-/

namespace A167304.P1835498067972174942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A061142 (n + 1) ^ 2 : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167304.P1835498067972174942

namespace A167304

/-- `A165824(n+1)/A061142(n+1)²*A167305(n+1)` -/
def P1835498067972174942.Spec : Prop :=
  ∀ n, P1835498067972174942.a n = (A167304 (n + 1) : ℚ)

end A167304

/-! ## A167304.P11931323379893882665

`A003959(A061142(n+1))/A003959(n+1)*A167351(n+1)`
-/

namespace A167304.P11931323379893882665
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (A061142 (n + 1)).toNat : ℚ) / (A003959 (n + 1) : ℚ) * (A167351 (n + 1) : ℚ)

end

end A167304.P11931323379893882665

namespace A167304

/-- `A003959(A061142(n+1))/A003959(n+1)*A167351(n+1)` -/
def P11931323379893882665.Spec : Prop :=
  ∀ n, P11931323379893882665.a n = (A167304 (n + 1) : ℚ)

end A167304

/-! ## A167304.P12094935644987708793

`A003959(A167303(n+1)/A166590(n+1))*A166590(n+1)`
-/

namespace A167304.P12094935644987708793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (SequenceMachineLib.roundAway ((A167303 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ))).toNat * A166590 (n + 1)

end

end A167304.P12094935644987708793

namespace A167304

/-- `A003959(A167303(n+1)/A166590(n+1))*A166590(n+1)` -/
def P12094935644987708793.Spec : Prop :=
  ∀ n, P12094935644987708793.a n = A167304 (n + 1)

end A167304

/-! ## A167304.P3339478050287771838

`A167307(n+1)/A003958(A165827(n+1))`
-/

namespace A167304.P3339478050287771838
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167307 (n + 1) : ℚ) / (A003958 (A165827 (n + 1)).toNat : ℚ)

end

end A167304.P3339478050287771838

namespace A167304

/-- `A167307(n+1)/A003958(A165827(n+1))` -/
def P3339478050287771838.Spec : Prop :=
  ∀ n, P3339478050287771838.a n = (A167304 (n + 1) : ℚ)

end A167304

/-!
# A167305: Totally multiplicative sequence with a(p) = 4*(p+2) for prime p.

The programs for A167305, the canonical program `A167305.P2194561417994562381` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167305 has offset 1).

The definition of A167305 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166590, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167305.P2194561417994562381

`A165825(n+1)*A166590(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167305

/-- `A165825(n+1)*A166590(n+1)` -/
def P2194561417994562381.Spec : Prop :=
  ∀ n, P2194561417994562381.a n = A167305 (n + 1)

theorem P2194561417994562381.correct : P2194561417994562381.Spec := by
  intro n
  simp only [A167305, Nat.add_sub_cancel]

end A167305

/-! ## A167305.P16365676631201147439

`4^A001222(n+1)*A166590(n+1)`
-/

namespace A167305.P16365676631201147439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166590 (n + 1) : ℚ)

end

end A167305.P16365676631201147439

namespace A167305

/-- `4^A001222(n+1)*A166590(n+1)` -/
def P16365676631201147439.Spec : Prop :=
  ∀ n, P16365676631201147439.a n = (A167305 (n + 1) : ℚ)

end A167305

/-! ## A167305.P16500894924389983708

`A061142(n+1)*A167303(n+1)`
-/

namespace A167305.P16500894924389983708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A167303 (n + 1)

end

end A167305.P16500894924389983708

namespace A167305

/-- `A061142(n+1)*A167303(n+1)` -/
def P16500894924389983708.Spec : Prop :=
  ∀ n, P16500894924389983708.a n = A167305 (n + 1)

end A167305

/-! ## A167305.P15934516504337789639

`A167309(n+1)/A061142(n+1)`
-/

namespace A167305.P15934516504337789639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167309 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167305.P15934516504337789639

namespace A167305

/-- `A167309(n+1)/A061142(n+1)` -/
def P15934516504337789639.Spec : Prop :=
  ∀ n, P15934516504337789639.a n = (A167305 (n + 1) : ℚ)

end A167305

/-! ## A167305.P4405036730883672704

`A061142(n+1)²*A166590(n+1)`
-/

namespace A167305.P4405036730883672704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) ^ 2 * A166590 (n + 1)

end

end A167305.P4405036730883672704

namespace A167305

/-- `A061142(n+1)²*A166590(n+1)` -/
def P4405036730883672704.Spec : Prop :=
  ∀ n, P4405036730883672704.a n = A167305 (n + 1)

end A167305

/-! ## A167305.P10112209395444709022

`A167303(n+1)²/A166590(n+1)`
-/

namespace A167305.P10112209395444709022
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167303 (n + 1) ^ 2 : ℚ) / (A166590 (n + 1) : ℚ)

end

end A167305.P10112209395444709022

namespace A167305

/-- `A167303(n+1)²/A166590(n+1)` -/
def P10112209395444709022.Spec : Prop :=
  ∀ n, P10112209395444709022.a n = (A167305 (n + 1) : ℚ)

end A167305

/-! ## A167305.P10396243635183821649

`A167307(n+1)²/A167310(n+1)`
-/

namespace A167305.P10396243635183821649
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167307 (n + 1) ^ 2 : ℚ) / (A167310 (n + 1) : ℚ)

end

end A167305.P10396243635183821649

namespace A167305

/-- `A167307(n+1)²/A167310(n+1)` -/
def P10396243635183821649.Spec : Prop :=
  ∀ n, P10396243635183821649.a n = (A167305 (n + 1) : ℚ)

end A167305

/-! ## A167305.P10910336602514865944

`A166590(n+1)/A003959(n+1)*A166644(n+1)`
-/

namespace A167305.P10910336602514865944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166644 (n + 1) : ℚ)

end

end A167305.P10910336602514865944

namespace A167305

/-- `A166590(n+1)/A003959(n+1)*A166644(n+1)` -/
def P10910336602514865944.Spec : Prop :=
  ∀ n, P10910336602514865944.a n = (A167305 (n + 1) : ℚ)

end A167305

/-! ## A167305.P675687111931473454

`A165825(n+1)/A165826(n+1)*A167306(n+1)`
-/

namespace A167305.P675687111931473454
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165825 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167306 (n + 1) : ℚ)

end

end A167305.P675687111931473454

namespace A167305

/-- `A165825(n+1)/A165826(n+1)*A167306(n+1)` -/
def P675687111931473454.Spec : Prop :=
  ∀ n, P675687111931473454.a n = (A167305 (n + 1) : ℚ)

end A167305

/-! ## A167305.P11704938136267984048

`A166634(n+1)/A166635(n+1)*A167306(n+1)`
-/

namespace A167305.P11704938136267984048
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166634 (n + 1) : ℚ) / (A166635 (n + 1) : ℚ) * (A167306 (n + 1) : ℚ)

end

end A167305.P11704938136267984048

namespace A167305

/-- `A166634(n+1)/A166635(n+1)*A167306(n+1)` -/
def P11704938136267984048.Spec : Prop :=
  ∀ n, P11704938136267984048.a n = (A167305 (n + 1) : ℚ)

end A167305

/-! ## A167305.P15723829560998719428

`A166590(n+1)/A167303(n+1)*A167309(n+1)`
-/

namespace A167305.P15723829560998719428
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A167303 (n + 1) : ℚ) * (A167309 (n + 1) : ℚ)

end

end A167305.P15723829560998719428

namespace A167305

/-- `A166590(n+1)/A167303(n+1)*A167309(n+1)` -/
def P15723829560998719428.Spec : Prop :=
  ∀ n, P15723829560998719428.a n = (A167305 (n + 1) : ℚ)

end A167305

/-! ## A167305.P14566687699609592534

`A167304(n+1)/A167307(n+1)*A167309(n+1)`
-/

namespace A167305.P14566687699609592534
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167304 (n + 1) : ℚ) / (A167307 (n + 1) : ℚ) * (A167309 (n + 1) : ℚ)

end

end A167305.P14566687699609592534

namespace A167305

/-- `A167304(n+1)/A167307(n+1)*A167309(n+1)` -/
def P14566687699609592534.Spec : Prop :=
  ∀ n, P14566687699609592534.a n = (A167305 (n + 1) : ℚ)

end A167305

/-! ## A167305.P15836831227962712996

`A061142(n+1)²/A003959(n+1)*A167351(n+1)`
-/

namespace A167305.P15836831227962712996
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) ^ 2 : ℚ) / (A003959 (n + 1) : ℚ) * (A167351 (n + 1) : ℚ)

end

end A167305.P15836831227962712996

namespace A167305

/-- `A061142(n+1)²/A003959(n+1)*A167351(n+1)` -/
def P15836831227962712996.Spec : Prop :=
  ∀ n, P15836831227962712996.a n = (A167305 (n + 1) : ℚ)

end A167305

/-! ## A167305.P12915328220439401481

`A061142(n+1)²/A165824(n+1)*A167304(n+1)`
-/

namespace A167305.P12915328220439401481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) ^ 2 : ℚ) / (A165824 (n + 1) : ℚ) * (A167304 (n + 1) : ℚ)

end

end A167305.P12915328220439401481

namespace A167305

/-- `A061142(n+1)²/A165824(n+1)*A167304(n+1)` -/
def P12915328220439401481.Spec : Prop :=
  ∀ n, P12915328220439401481.a n = (A167305 (n + 1) : ℚ)

end A167305

/-! ## A167305.P1113617996209021068

`A167303(n+1)²/gcd(A167303(n+1), A167304(n+1))`
-/

namespace A167305.P1113617996209021068
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167303 (n + 1) ^ 2 : ℚ) / (Int.gcd (A167303 (n + 1)) (A167304 (n + 1)) : ℚ)

end

end A167305.P1113617996209021068

namespace A167305

/-- `A167303(n+1)²/gcd(A167303(n+1), A167304(n+1))` -/
def P1113617996209021068.Spec : Prop :=
  ∀ n, P1113617996209021068.a n = (A167305 (n + 1) : ℚ)

end A167305

/-! ## A167305.P4091450582929806766

`A166590(n+1)*A166590(A167303(n+1)/A166590(n+1))`
-/

namespace A167305.P4091450582929806766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (n + 1) * A166590 (SequenceMachineLib.roundAway ((A167303 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ))).toNat

end

end A167305.P4091450582929806766

namespace A167305

/-- `A166590(n+1)*A166590(A167303(n+1)/A166590(n+1))` -/
def P4091450582929806766.Spec : Prop :=
  ∀ n, P4091450582929806766.a n = A167305 (n + 1)

end A167305

/-! ## A167305.P9232874537269034880

`A003959(A165824(n+1))*A166590(n+1)`
-/

namespace A167305.P9232874537269034880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A165824 (n + 1)).toNat * A166590 (n + 1)

end

end A167305.P9232874537269034880

namespace A167305

/-- `A003959(A165824(n+1))*A166590(n+1)` -/
def P9232874537269034880.Spec : Prop :=
  ∀ n, P9232874537269034880.a n = A167305 (n + 1)

end A167305

/-! ## A167305.P5477848249532514683

`A003959(A167304(n+1)/A166590(n+1))*A166590(n+1)`
-/

namespace A167305.P5477848249532514683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (SequenceMachineLib.roundAway ((A167304 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ))).toNat * A166590 (n + 1)

end

end A167305.P5477848249532514683

namespace A167305

/-- `A003959(A167304(n+1)/A166590(n+1))*A166590(n+1)` -/
def P5477848249532514683.Spec : Prop :=
  ∀ n, P5477848249532514683.a n = A167305 (n + 1)

end A167305

/-! ## A167305.P16718797632360733148

`A003958(A165826(n+1))*A166590(n+1)`
-/

namespace A167305.P16718797632360733148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A165826 (n + 1)).toNat * A166590 (n + 1)

end

end A167305.P16718797632360733148

namespace A167305

/-- `A003958(A165826(n+1))*A166590(n+1)` -/
def P16718797632360733148.Spec : Prop :=
  ∀ n, P16718797632360733148.a n = A167305 (n + 1)

end A167305

/-! ## A167305.P13349538249640007146

`A166590(A123667(n+1))`
-/

namespace A167305.P13349538249640007146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (A123667 (n + 1)).toNat

end

end A167305.P13349538249640007146

namespace A167305

/-- `A166590(A123667(n+1))` -/
def P13349538249640007146.Spec : Prop :=
  ∀ n, P13349538249640007146.a n = A167305 (n + 1)

end A167305

/-!
# A167306: Totally multiplicative sequence with a(p) = 5*(p+2) for prime p.

The programs for A167306, the canonical program `A167306.P910132846413458269` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167306 has offset 1).

The definition of A167306 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166590, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167306.P910132846413458269

`A165826(n+1)*A166590(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167306

/-- `A165826(n+1)*A166590(n+1)` -/
def P910132846413458269.Spec : Prop :=
  ∀ n, P910132846413458269.a n = A167306 (n + 1)

theorem P910132846413458269.correct : P910132846413458269.Spec := by
  intro n
  simp only [A167306, Nat.add_sub_cancel]

end A167306

/-! ## A167306.P5083858068205446592

`5^A001222(n+1)*A166590(n+1)`
-/

namespace A167306.P5083858068205446592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166590 (n + 1) : ℚ)

end

end A167306.P5083858068205446592

namespace A167306

/-- `5^A001222(n+1)*A166590(n+1)` -/
def P5083858068205446592.Spec : Prop :=
  ∀ n, P5083858068205446592.a n = (A167306 (n + 1) : ℚ)

end A167306

/-! ## A167306.P4279280556459345091

`A167311(n+1)/A061142(n+1)`
-/

namespace A167306.P4279280556459345091
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167311 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167306.P4279280556459345091

namespace A167306

/-- `A167311(n+1)/A061142(n+1)` -/
def P4279280556459345091.Spec : Prop :=
  ∀ n, P4279280556459345091.a n = (A167306 (n + 1) : ℚ)

end A167306

/-! ## A167306.P6854484387753396082

`A167340(n+1)/(n+1)*A165826(n+1)`
-/

namespace A167306.P6854484387753396082
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167340 (n + 1) : ℚ) / (n + 1 : ℚ) * (A165826 (n + 1) : ℚ)

end

end A167306.P6854484387753396082

namespace A167306

/-- `A167340(n+1)/(n+1)*A165826(n+1)` -/
def P6854484387753396082.Spec : Prop :=
  ∀ n, P6854484387753396082.a n = (A167306 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6854484387753396082.correct : P6854484387753396082.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A167306] [A167306.P6854484387753396082.a, A167306.P910132846413458269.a] [A165826, A165826.P17731145702728149685.a, A166590, A166590.P9721562619516484489.a, A167340, A167340.P3802847850510465819.a, A000351, A000351.P3157381177678935815.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167306

/-! ## A167306.P7723498186081926049

`A166590(n+1)*A166591(A061142(n+1))`
-/

namespace A167306.P7723498186081926049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (n + 1) * A166591 (A061142 (n + 1)).toNat

end

end A167306.P7723498186081926049

namespace A167306

/-- `A166590(n+1)*A166591(A061142(n+1))` -/
def P7723498186081926049.Spec : Prop :=
  ∀ n, P7723498186081926049.a n = A167306 (n + 1)

end A167306

/-! ## A167306.P16213670153899822995

`A167303(n+1)/A061142(n+1)*A165826(n+1)`
-/

namespace A167306.P16213670153899822995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167303 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A165826 (n + 1) : ℚ)

end

end A167306.P16213670153899822995

namespace A167306

/-- `A167303(n+1)/A061142(n+1)*A165826(n+1)` -/
def P16213670153899822995.Spec : Prop :=
  ∀ n, P16213670153899822995.a n = (A167306 (n + 1) : ℚ)

end A167306

/-! ## A167306.P17112875379387389604

`A165826(n+1)/A165825(n+1)*A167305(n+1)`
-/

namespace A167306.P17112875379387389604
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165826 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167306.P17112875379387389604

namespace A167306

/-- `A165826(n+1)/A165825(n+1)*A167305(n+1)` -/
def P17112875379387389604.Spec : Prop :=
  ∀ n, P17112875379387389604.a n = (A167306 (n + 1) : ℚ)

end A167306

/-! ## A167306.P10929583820245932618

`A166590(n+1)/A166642(n+1)*A166650(n+1)`
-/

namespace A167306.P10929583820245932618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A166642 (n + 1) : ℚ) * (A166650 (n + 1) : ℚ)

end

end A167306.P10929583820245932618

namespace A167306

/-- `A166590(n+1)/A166642(n+1)*A166650(n+1)` -/
def P10929583820245932618.Spec : Prop :=
  ∀ n, P10929583820245932618.a n = (A167306 (n + 1) : ℚ)

end A167306

/-! ## A167306.P9503201135276137985

`A166635(n+1)/A166634(n+1)*A167305(n+1)`
-/

namespace A167306.P9503201135276137985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166635 (n + 1) : ℚ) / (A166634 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167306.P9503201135276137985

namespace A167306

/-- `A166635(n+1)/A166634(n+1)*A167305(n+1)` -/
def P9503201135276137985.Spec : Prop :=
  ∀ n, P9503201135276137985.a n = (A167306 (n + 1) : ℚ)

end A167306

/-! ## A167306.P10858955028957234520

`A166590(n+1)/A167303(n+1)*A167311(n+1)`
-/

namespace A167306.P10858955028957234520
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A167303 (n + 1) : ℚ) * (A167311 (n + 1) : ℚ)

end

end A167306.P10858955028957234520

namespace A167306

/-- `A166590(n+1)/A167303(n+1)*A167311(n+1)` -/
def P10858955028957234520.Spec : Prop :=
  ∀ n, P10858955028957234520.a n = (A167306 (n + 1) : ℚ)

end A167306

/-! ## A167306.P4275601001686821089

`A166590(A165824(n+1))*A166590(n+1)`
-/

namespace A167306.P4275601001686821089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (A165824 (n + 1)).toNat * A166590 (n + 1)

end

end A167306.P4275601001686821089

namespace A167306

/-- `A166590(A165824(n+1))*A166590(n+1)` -/
def P4275601001686821089.Spec : Prop :=
  ∀ n, P4275601001686821089.a n = A167306 (n + 1)

end A167306

/-! ## A167306.P14311559087907979807

`A166590(n+1)*A166590(A167304(n+1)/A166590(n+1))`
-/

namespace A167306.P14311559087907979807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (n + 1) * A166590 (SequenceMachineLib.roundAway ((A167304 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ))).toNat

end

end A167306.P14311559087907979807

namespace A167306

/-- `A166590(n+1)*A166590(A167304(n+1)/A166590(n+1))` -/
def P14311559087907979807.Spec : Prop :=
  ∀ n, P14311559087907979807.a n = A167306 (n + 1)

end A167306

/-!
# A167307: Totally multiplicative sequence with a(p) = 6*(p+2) for prime p.

The programs for A167307, the canonical program `A167307.P16545490870235879032` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167307 has offset 1).

The definition of A167307 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166590, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167307.P16545490870235879032

`A165827(n+1)*A166590(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167307

/-- `A165827(n+1)*A166590(n+1)` -/
def P16545490870235879032.Spec : Prop :=
  ∀ n, P16545490870235879032.a n = A167307 (n + 1)

theorem P16545490870235879032.correct : P16545490870235879032.Spec := by
  intro n
  simp only [A167307, Nat.add_sub_cancel]

end A167307

/-! ## A167307.P8480777508062430472

`6^A001222(n+1)*A166590(n+1)`
-/

namespace A167307.P8480777508062430472
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166590 (n + 1) : ℚ)

end

end A167307.P8480777508062430472

namespace A167307

/-- `6^A001222(n+1)*A166590(n+1)` -/
def P8480777508062430472.Spec : Prop :=
  ∀ n, P8480777508062430472.a n = (A167307 (n + 1) : ℚ)

end A167307

/-! ## A167307.P2707742890882278047

`A061142(n+1)*A167304(n+1)`
-/

namespace A167307.P2707742890882278047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A167304 (n + 1)

end

end A167307.P2707742890882278047

namespace A167307

/-- `A061142(n+1)*A167304(n+1)` -/
def P2707742890882278047.Spec : Prop :=
  ∀ n, P2707742890882278047.a n = A167307 (n + 1)

end A167307

/-! ## A167307.P5998670868112839274

`A165824(n+1)*A167303(n+1)`
-/

namespace A167307.P5998670868112839274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (n + 1) * A167303 (n + 1)

end

end A167307.P5998670868112839274

namespace A167307

/-- `A165824(n+1)*A167303(n+1)` -/
def P5998670868112839274.Spec : Prop :=
  ∀ n, P5998670868112839274.a n = A167307 (n + 1)

end A167307

/-! ## A167307.P10590268073640072334

`lcm(A167303(n+1), A167304(n+1))`
-/

namespace A167307.P10590268073640072334
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A167303 (n + 1)) (A167304 (n + 1))

end

end A167307.P10590268073640072334

namespace A167307

/-- `lcm(A167303(n+1), A167304(n+1))` -/
def P10590268073640072334.Spec : Prop :=
  ∀ n, (P10590268073640072334.a n : ℤ) = A167307 (n + 1)

end A167307

/-! ## A167307.P5499067049589600259

`A003959(A061142(n+1))*A167303(n+1)`
-/

namespace A167307.P5499067049589600259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A061142 (n + 1)).toNat * A167303 (n + 1)

end

end A167307.P5499067049589600259

namespace A167307

/-- `A003959(A061142(n+1))*A167303(n+1)` -/
def P5499067049589600259.Spec : Prop :=
  ∀ n, P5499067049589600259.a n = A167307 (n + 1)

end A167307

/-! ## A167307.P8180345238541882961

`A061142(n+1)*A165824(n+1)*A166590(n+1)`
-/

namespace A167307.P8180345238541882961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A165824 (n + 1) * A166590 (n + 1)

end

end A167307.P8180345238541882961

namespace A167307

/-- `A061142(n+1)*A165824(n+1)*A166590(n+1)` -/
def P8180345238541882961.Spec : Prop :=
  ∀ n, P8180345238541882961.a n = A167307 (n + 1)

end A167307

/-! ## A167307.P4753301645457196144

`A165824(n+1)/A061142(n+1)*A167305(n+1)`
-/

namespace A167307.P4753301645457196144
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167307.P4753301645457196144

namespace A167307

/-- `A165824(n+1)/A061142(n+1)*A167305(n+1)` -/
def P4753301645457196144.Spec : Prop :=
  ∀ n, P4753301645457196144.a n = (A167307 (n + 1) : ℚ)

end A167307

/-! ## A167307.P14352342529169369053

`A167303(n+1)/A166590(n+1)*A167304(n+1)`
-/

namespace A167307.P14352342529169369053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167303 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167304 (n + 1) : ℚ)

end

end A167307.P14352342529169369053

namespace A167307

/-- `A167303(n+1)/A166590(n+1)*A167304(n+1)` -/
def P14352342529169369053.Spec : Prop :=
  ∀ n, P14352342529169369053.a n = (A167307 (n + 1) : ℚ)

end A167307

/-! ## A167307.P10739948819972892592

`A167304(n+1)/A167303(n+1)*A167305(n+1)`
-/

namespace A167307.P10739948819972892592
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167304 (n + 1) : ℚ) / (A167303 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167307.P10739948819972892592

namespace A167307

/-- `A167304(n+1)/A167303(n+1)*A167305(n+1)` -/
def P10739948819972892592.Spec : Prop :=
  ∀ n, P10739948819972892592.a n = (A167307 (n + 1) : ℚ)

end A167307

/-! ## A167307.P17797624866838581111

`A003959(A167303(n+1)/A166590(n+1))*A167303(n+1)`
-/

namespace A167307.P17797624866838581111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (SequenceMachineLib.roundAway ((A167303 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ))).toNat * A167303 (n + 1)

end

end A167307.P17797624866838581111

namespace A167307

/-- `A003959(A167303(n+1)/A166590(n+1))*A167303(n+1)` -/
def P17797624866838581111.Spec : Prop :=
  ∀ n, P17797624866838581111.a n = A167307 (n + 1)

end A167307

/-! ## A167307.P13167686053557105777

`A003959(A167305(n+1)/A167303(n+1))*A167303(n+1)`
-/

namespace A167307.P13167686053557105777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (SequenceMachineLib.roundAway ((A167305 (n + 1) : ℚ) / (A167303 (n + 1) : ℚ))).toNat * A167303 (n + 1)

end

end A167307.P13167686053557105777

namespace A167307

/-- `A003959(A167305(n+1)/A167303(n+1))*A167303(n+1)` -/
def P13167686053557105777.Spec : Prop :=
  ∀ n, P13167686053557105777.a n = A167307 (n + 1)

end A167307

/-! ## A167307.P7443702532321997585

`A003959(A165826(n+1))*A166590(n+1)`
-/

namespace A167307.P7443702532321997585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A165826 (n + 1)).toNat * A166590 (n + 1)

end

end A167307.P7443702532321997585

namespace A167307

/-- `A003959(A165826(n+1))*A166590(n+1)` -/
def P7443702532321997585.Spec : Prop :=
  ∀ n, P7443702532321997585.a n = A167307 (n + 1)

end A167307

/-! ## A167307.P15812553238146211267

`A003959(A165826(n+1))/A165826(n+1)*A167306(n+1)`
-/

namespace A167307.P15812553238146211267
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (A165826 (n + 1)).toNat : ℚ) / (A165826 (n + 1) : ℚ) * (A167306 (n + 1) : ℚ)

end

end A167307.P15812553238146211267

namespace A167307

/-- `A003959(A165826(n+1))/A165826(n+1)*A167306(n+1)` -/
def P15812553238146211267.Spec : Prop :=
  ∀ n, P15812553238146211267.a n = (A167307 (n + 1) : ℚ)

end A167307

/-!
# A167308: Totally multiplicative sequence with a(p) = 7*(p+2) for prime p.

The programs for A167308, the canonical program `A167308.P11709965440896012958` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167308 has offset 1).

The definition of A167308 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166590, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167308.P11709965440896012958

`A165828(n+1)*A166590(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167308

/-- `A165828(n+1)*A166590(n+1)` -/
def P11709965440896012958.Spec : Prop :=
  ∀ n, P11709965440896012958.a n = A167308 (n + 1)

theorem P11709965440896012958.correct : P11709965440896012958.Spec := by
  intro n
  simp only [A167308, Nat.add_sub_cancel]

end A167308

/-! ## A167308.P9234455142161598242

`7^A001222(n+1)*A166590(n+1)`
-/

namespace A167308.P9234455142161598242
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166590 (n + 1) : ℚ)

end

end A167308.P9234455142161598242

namespace A167308

/-- `7^A001222(n+1)*A166590(n+1)` -/
def P9234455142161598242.Spec : Prop :=
  ∀ n, P9234455142161598242.a n = (A167308 (n + 1) : ℚ)

end A167308

/-! ## A167308.P16459814950758873598

`sqrt(A165870(n+1))*A166590(n+1)`
-/

namespace A167308.P16459814950758873598
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165870 (n + 1) : ℝ) * (A166590 (n + 1) : ℝ)

end

end A167308.P16459814950758873598

namespace A167308

/-- `sqrt(A165870(n+1))*A166590(n+1)` -/
def P16459814950758873598.Spec : Prop :=
  ∀ n, P16459814950758873598.a n = (A167308 (n + 1) : ℝ)

end A167308

/-! ## A167308.P5869681687968263539

`sqrt(A167358(n+1))*A165828(n+1)`
-/

namespace A167308.P5869681687968263539
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167358 (n + 1) : ℝ) * (A165828 (n + 1) : ℝ)

end

end A167308.P5869681687968263539

namespace A167308

/-- `sqrt(A167358(n+1))*A165828(n+1)` -/
def P5869681687968263539.Spec : Prop :=
  ∀ n, P5869681687968263539.a n = (A167308 (n + 1) : ℝ)

end A167308

/-! ## A167308.P14287320066433828329

`A166590(n+1)*A297002(A165824(n+1))`
-/

namespace A167308.P14287320066433828329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (n + 1) * A297002 (A165824 (n + 1)).toNat

end

end A167308.P14287320066433828329

namespace A167308

/-- `A166590(n+1)*A297002(A165824(n+1))` -/
def P14287320066433828329.Spec : Prop :=
  ∀ n, P14287320066433828329.a n = A167308 (n + 1)

end A167308

/-! ## A167308.P4421785631831072561

`A003961(A165826(n+1))*A166590(n+1)`
-/

namespace A167308.P4421785631831072561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A165826 (n + 1)).toNat * A166590 (n + 1)

end

end A167308.P4421785631831072561

namespace A167308

/-- `A003961(A165826(n+1))*A166590(n+1)` -/
def P4421785631831072561.Spec : Prop :=
  ∀ n, P4421785631831072561.a n = A167308 (n + 1)

end A167308

/-! ## A167308.P6886574641487662584

`A166590(n+1)*A166590(A167306(n+1)/A166590(n+1))`
-/

namespace A167308.P6886574641487662584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (n + 1) * A166590 (SequenceMachineLib.roundAway ((A167306 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ))).toNat

end

end A167308.P6886574641487662584

namespace A167308

/-- `A166590(n+1)*A166590(A167306(n+1)/A166590(n+1))` -/
def P6886574641487662584.Spec : Prop :=
  ∀ n, P6886574641487662584.a n = A167308 (n + 1)

end A167308

/-!
# A167309: Totally multiplicative sequence with a(p) = 8*(p+2) for prime p.

The programs for A167309, the canonical program `A167309.P13045580764982160414` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167309 has offset 1).

The definition of A167309 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166590, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167309.P13045580764982160414

`A165829(n+1)*A166590(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167309

/-- `A165829(n+1)*A166590(n+1)` -/
def P13045580764982160414.Spec : Prop :=
  ∀ n, P13045580764982160414.a n = A167309 (n + 1)

theorem P13045580764982160414.correct : P13045580764982160414.Spec := by
  intro n
  simp only [A167309, Nat.add_sub_cancel]

end A167309

/-! ## A167309.P17941643048620563285

`8^A001222(n+1)*A166590(n+1)`
-/

namespace A167309.P17941643048620563285
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166590 (n + 1) : ℚ)

end

end A167309.P17941643048620563285

namespace A167309

/-- `8^A001222(n+1)*A166590(n+1)` -/
def P17941643048620563285.Spec : Prop :=
  ∀ n, P17941643048620563285.a n = (A167309 (n + 1) : ℚ)

end A167309

/-! ## A167309.P15866211957154741291

`8^∑{e}[n+1, #]*A166590(n+1)`
-/

namespace A167309.P15866211957154741291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℤ) * A166590 (n + 1)

end

end A167309.P15866211957154741291

namespace A167309

/-- `8^∑{e}[n+1, #]*A166590(n+1)` -/
def P15866211957154741291.Spec : Prop :=
  ∀ n, P15866211957154741291.a n = A167309 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15866211957154741291.correct : P15866211957154741291.Spec := by
  sequence_tactic Tactics.offset_window_closers [A167309] [A167309.P15866211957154741291.f1, A167309.P15866211957154741291.a, A167309.P13045580764982160414.a] []

end A167309

/-! ## A167309.P1237792578615861984

`A061142(1+n)*A167305(n+1)`
-/

namespace A167309.P1237792578615861984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (1 + n) * A167305 (n + 1)

end

end A167309.P1237792578615861984

namespace A167309

/-- `A061142(1+n)*A167305(n+1)` -/
def P1237792578615861984.Spec : Prop :=
  ∀ n, P1237792578615861984.a n = A167309 (n + 1)

end A167309

/-! ## A167309.P9226283451611029581

`A165825(n+1)*A167303(n+1)`
-/

namespace A167309.P9226283451611029581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165825 (n + 1) * A167303 (n + 1)

end

end A167309.P9226283451611029581

namespace A167309

/-- `A165825(n+1)*A167303(n+1)` -/
def P9226283451611029581.Spec : Prop :=
  ∀ n, P9226283451611029581.a n = A167309 (n + 1)

end A167309

/-! ## A167309.P8227564828809457333

`A061142(n+1)²*A167303(n+1)`
-/

namespace A167309.P8227564828809457333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) ^ 2 * A167303 (n + 1)

end

end A167309.P8227564828809457333

namespace A167309

/-- `A061142(n+1)²*A167303(n+1)` -/
def P8227564828809457333.Spec : Prop :=
  ∀ n, P8227564828809457333.a n = A167309 (n + 1)

end A167309

/-! ## A167309.P7104505383435002802

`A167305(n+1)²/A167303(n+1)`
-/

namespace A167309.P7104505383435002802
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167305 (n + 1) ^ 2 : ℚ) / (A167303 (n + 1) : ℚ)

end

end A167309.P7104505383435002802

namespace A167309

/-- `A167305(n+1)²/A167303(n+1)` -/
def P7104505383435002802.Spec : Prop :=
  ∀ n, P7104505383435002802.a n = (A167309 (n + 1) : ℚ)

end A167309

/-! ## A167309.P290813227866095390

`A166590(n+1)*A167303(A061142(n+1))`
-/

namespace A167309.P290813227866095390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (n + 1) * A167303 (A061142 (n + 1)).toNat

end

end A167309.P290813227866095390

namespace A167309

/-- `A166590(n+1)*A167303(A061142(n+1))` -/
def P290813227866095390.Spec : Prop :=
  ∀ n, P290813227866095390.a n = A167309 (n + 1)

end A167309

/-! ## A167309.P15032644487561859313

`A061142(n+1)*A165825(n+1)*A166590(n+1)`
-/

namespace A167309.P15032644487561859313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A165825 (n + 1) * A166590 (n + 1)

end

end A167309.P15032644487561859313

namespace A167309

/-- `A061142(n+1)*A165825(n+1)*A166590(n+1)` -/
def P15032644487561859313.Spec : Prop :=
  ∀ n, P15032644487561859313.a n = A167309 (n + 1)

end A167309

/-! ## A167309.P13340212012786889486

`A166590(n+1)/A003959(n+1)*A166648(n+1)`
-/

namespace A167309.P13340212012786889486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166648 (n + 1) : ℚ)

end

end A167309.P13340212012786889486

namespace A167309

/-- `A166590(n+1)/A003959(n+1)*A166648(n+1)` -/
def P13340212012786889486.Spec : Prop :=
  ∀ n, P13340212012786889486.a n = (A167309 (n + 1) : ℚ)

end A167309

/-! ## A167309.P11108513151862555735

`A167303(n+1)/A166590(n+1)*A167305(n+1)`
-/

namespace A167309.P11108513151862555735
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167303 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167309.P11108513151862555735

namespace A167309

/-- `A167303(n+1)/A166590(n+1)*A167305(n+1)` -/
def P11108513151862555735.Spec : Prop :=
  ∀ n, P11108513151862555735.a n = (A167309 (n + 1) : ℚ)

end A167309

/-! ## A167309.P3355589159574496861

`A167305(n+1)²/gcd(A167305(n+1), A167307(n+1))`
-/

namespace A167309.P3355589159574496861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167305 (n + 1) ^ 2 : ℚ) / (Int.gcd (A167305 (n + 1)) (A167307 (n + 1)) : ℚ)

end

end A167309.P3355589159574496861

namespace A167309

/-- `A167305(n+1)²/gcd(A167305(n+1), A167307(n+1))` -/
def P3355589159574496861.Spec : Prop :=
  ∀ n, P3355589159574496861.a n = (A167309 (n + 1) : ℚ)

end A167309

/-! ## A167309.P2407254058403593678

`A166590(n+1)*A167303(A167303(n+1)/A166590(n+1))`
-/

namespace A167309.P2407254058403593678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (n + 1) * A167303 (SequenceMachineLib.roundAway ((A167303 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ))).toNat

end

end A167309.P2407254058403593678

namespace A167309

/-- `A166590(n+1)*A167303(A167303(n+1)/A166590(n+1))` -/
def P2407254058403593678.Spec : Prop :=
  ∀ n, P2407254058403593678.a n = A167309 (n + 1)

end A167309

/-! ## A167309.P531713154270994764

`A167303(A123667(n+1))/A061142(n+1)`
-/

namespace A167309.P531713154270994764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167303 (A123667 (n + 1)).toNat : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167309.P531713154270994764

namespace A167309

/-- `A167303(A123667(n+1))/A061142(n+1)` -/
def P531713154270994764.Spec : Prop :=
  ∀ n, P531713154270994764.a n = (A167309 (n + 1) : ℚ)

end A167309

/-! ## A167309.P11695107538965223908

`A061142((n+1)²)*A167303(n+1)`
-/

namespace A167309.P11695107538965223908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 ((n + 1) ^ 2) * A167303 (n + 1)

end

end A167309.P11695107538965223908

namespace A167309

/-- `A061142((n+1)²)*A167303(n+1)` -/
def P11695107538965223908.Spec : Prop :=
  ∀ n, P11695107538965223908.a n = A167309 (n + 1)

end A167309

/-! ## A167309.P55668164092627456

`A167305((n+1)²)/A167303(n+1)`
-/

namespace A167309.P55668164092627456
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167305 ((n + 1) ^ 2) : ℚ) / (A167303 (n + 1) : ℚ)

end

end A167309.P55668164092627456

namespace A167309

/-- `A167305((n+1)²)/A167303(n+1)` -/
def P55668164092627456.Spec : Prop :=
  ∀ n, P55668164092627456.a n = (A167309 (n + 1) : ℚ)

end A167309

/-! ## A167309.P17752267523940770476

`A167305((n+1)²)/gcd(A167305(n+1), A167307(n+1))`
-/

namespace A167309.P17752267523940770476
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167305 ((n + 1) ^ 2) : ℚ) / (Int.gcd (A167305 (n + 1)) (A167307 (n + 1)) : ℚ)

end

end A167309.P17752267523940770476

namespace A167309

/-- `A167305((n+1)²)/gcd(A167305(n+1), A167307(n+1))` -/
def P17752267523940770476.Spec : Prop :=
  ∀ n, P17752267523940770476.a n = (A167309 (n + 1) : ℚ)

end A167309

/-!
# A167310: Totally multiplicative sequence with a(p) = 9*(p+2) for prime p.

The programs for A167310, the canonical program `A167310.P14212856181125560351` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167310 has offset 1).

The definition of A167310 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166590, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167310.P14212856181125560351

`A165830(n+1)*A166590(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167310

/-- `A165830(n+1)*A166590(n+1)` -/
def P14212856181125560351.Spec : Prop :=
  ∀ n, P14212856181125560351.a n = A167310 (n + 1)

theorem P14212856181125560351.correct : P14212856181125560351.Spec := by
  intro n
  simp only [A167310, Nat.add_sub_cancel]

end A167310

/-! ## A167310.P1235928800289577181

`9^A001222(n+1)*A166590(n+1)`
-/

namespace A167310.P1235928800289577181
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166590 (n + 1) : ℚ)

end

end A167310.P1235928800289577181

namespace A167310

/-- `9^A001222(n+1)*A166590(n+1)` -/
def P1235928800289577181.Spec : Prop :=
  ∀ n, P1235928800289577181.a n = (A167310 (n + 1) : ℚ)

end A167310

/-! ## A167310.P12642975391132026210

`A165824(1+n)*A167304(n+1)`
-/

namespace A167310.P12642975391132026210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (1 + n) * A167304 (n + 1)

end

end A167310.P12642975391132026210

namespace A167310

/-- `A165824(1+n)*A167304(n+1)` -/
def P12642975391132026210.Spec : Prop :=
  ∀ n, P12642975391132026210.a n = A167310 (n + 1)

end A167310

/-! ## A167310.P16696388898578515160

`A165824(n+1)²*A166590(n+1)`
-/

namespace A167310.P16696388898578515160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (n + 1) ^ 2 * A166590 (n + 1)

end

end A167310.P16696388898578515160

namespace A167310

/-- `A165824(n+1)²*A166590(n+1)` -/
def P16696388898578515160.Spec : Prop :=
  ∀ n, P16696388898578515160.a n = A167310 (n + 1)

end A167310

/-! ## A167310.P3461602105294921417

`A167304(n+1)²/A166590(n+1)`
-/

namespace A167310.P3461602105294921417
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167304 (n + 1) ^ 2 : ℚ) / (A166590 (n + 1) : ℚ)

end

end A167310.P3461602105294921417

namespace A167310

/-- `A167304(n+1)²/A166590(n+1)` -/
def P3461602105294921417.Spec : Prop :=
  ∀ n, P3461602105294921417.a n = (A167310 (n + 1) : ℚ)

end A167310

/-! ## A167310.P8045317486281034673

`A167307(n+1)²/A167305(n+1)`
-/

namespace A167310.P8045317486281034673
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167307 (n + 1) ^ 2 : ℚ) / (A167305 (n + 1) : ℚ)

end

end A167310.P8045317486281034673

namespace A167310

/-- `A167307(n+1)²/A167305(n+1)` -/
def P8045317486281034673.Spec : Prop :=
  ∀ n, P8045317486281034673.a n = (A167310 (n + 1) : ℚ)

end A167310

/-! ## A167310.P5363922571383249522

`A166633(A061142(n+1))*A167304(n+1)`
-/

namespace A167310.P5363922571383249522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166633 (A061142 (n + 1)).toNat * A167304 (n + 1)

end

end A167310.P5363922571383249522

namespace A167310

/-- `A166633(A061142(n+1))*A167304(n+1)` -/
def P5363922571383249522.Spec : Prop :=
  ∀ n, P5363922571383249522.a n = A167310 (n + 1)

end A167310

/-! ## A167310.P13983446310800028397

`A003959(A061142(n+1))²*A166590(n+1)`
-/

namespace A167310.P13983446310800028397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A061142 (n + 1)).toNat ^ 2 * A166590 (n + 1)

end

end A167310.P13983446310800028397

namespace A167310

/-- `A003959(A061142(n+1))²*A166590(n+1)` -/
def P13983446310800028397.Spec : Prop :=
  ∀ n, P13983446310800028397.a n = A167310 (n + 1)

end A167310

/-! ## A167310.P14660140712435281880

`(A165824(n+1)/A061142(n+1))²*A167305(n+1)`
-/

namespace A167310.P14660140712435281880
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A165824 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)) ^ 2 * (A167305 (n + 1) : ℚ)

end

end A167310.P14660140712435281880

namespace A167310

/-- `(A165824(n+1)/A061142(n+1))²*A167305(n+1)` -/
def P14660140712435281880.Spec : Prop :=
  ∀ n, P14660140712435281880.a n = (A167310 (n + 1) : ℚ)

end A167310

/-! ## A167310.P2691200882435132933

`A165824(n+1)²/A165825(n+1)*A167305(n+1)`
-/

namespace A167310.P2691200882435132933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) ^ 2 : ℚ) / (A165825 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167310.P2691200882435132933

namespace A167310

/-- `A165824(n+1)²/A165825(n+1)*A167305(n+1)` -/
def P2691200882435132933.Spec : Prop :=
  ∀ n, P2691200882435132933.a n = (A167310 (n + 1) : ℚ)

end A167310

/-! ## A167310.P3041207846015896466

`(A167304(n+1)/A167303(n+1))²*A167305(n+1)`
-/

namespace A167310.P3041207846015896466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167304 (n + 1) : ℚ) / (A167303 (n + 1) : ℚ)) ^ 2 * (A167305 (n + 1) : ℚ)

end

end A167310.P3041207846015896466

namespace A167310

/-- `(A167304(n+1)/A167303(n+1))²*A167305(n+1)` -/
def P3041207846015896466.Spec : Prop :=
  ∀ n, P3041207846015896466.a n = (A167310 (n + 1) : ℚ)

end A167310

/-! ## A167310.P13175460365925395328

`A003959(A165825(n+1))*A166590(n+1)`
-/

namespace A167310.P13175460365925395328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A165825 (n + 1)).toNat * A166590 (n + 1)

end

end A167310.P13175460365925395328

namespace A167310

/-- `A003959(A165825(n+1))*A166590(n+1)` -/
def P13175460365925395328.Spec : Prop :=
  ∀ n, P13175460365925395328.a n = A167310 (n + 1)

end A167310

/-! ## A167310.P16151325289972223234

`A165824(n+1)*A166590(n+1)*A165824(A297002(n+1))`
-/

namespace A167310.P16151325289972223234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (n + 1) * A166590 (n + 1) * A165824 (A297002 (n + 1)).toNat

end

end A167310.P16151325289972223234

namespace A167310

/-- `A165824(n+1)*A166590(n+1)*A165824(A297002(n+1))` -/
def P16151325289972223234.Spec : Prop :=
  ∀ n, P16151325289972223234.a n = A167310 (n + 1)

end A167310

/-! ## A167310.P18166573523098683806

`A165824((n+1)²)*A166590(n+1)`
-/

namespace A167310.P18166573523098683806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 ((n + 1) ^ 2) * A166590 (n + 1)

end

end A167310.P18166573523098683806

namespace A167310

/-- `A165824((n+1)²)*A166590(n+1)` -/
def P18166573523098683806.Spec : Prop :=
  ∀ n, P18166573523098683806.a n = A167310 (n + 1)

end A167310

/-! ## A167310.P16786203203622207792

`A167304((n+1)²)/A166590(n+1)`
-/

namespace A167310.P16786203203622207792
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167304 ((n + 1) ^ 2) : ℚ) / (A166590 (n + 1) : ℚ)

end

end A167310.P16786203203622207792

namespace A167310

/-- `A167304((n+1)²)/A166590(n+1)` -/
def P16786203203622207792.Spec : Prop :=
  ∀ n, P16786203203622207792.a n = (A167310 (n + 1) : ℚ)

end A167310

/-! ## A167310.P17518678832371913135

`A167307((n+1)²)/A167305(n+1)`
-/

namespace A167310.P17518678832371913135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167307 ((n + 1) ^ 2) : ℚ) / (A167305 (n + 1) : ℚ)

end

end A167310.P17518678832371913135

namespace A167310

/-- `A167307((n+1)²)/A167305(n+1)` -/
def P17518678832371913135.Spec : Prop :=
  ∀ n, P17518678832371913135.a n = (A167310 (n + 1) : ℚ)

end A167310

/-! ## A167310.P18390177759101324910

`A165824((n+1)²)/A165825(n+1)*A167305(n+1)`
-/

namespace A167310.P18390177759101324910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 ((n + 1) ^ 2) : ℚ) / (A165825 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167310.P18390177759101324910

namespace A167310

/-- `A165824((n+1)²)/A165825(n+1)*A167305(n+1)` -/
def P18390177759101324910.Spec : Prop :=
  ∀ n, P18390177759101324910.a n = (A167310 (n + 1) : ℚ)

end A167310

/-!
# A167311: Totally multiplicative sequence with a(p) = 10*(p+2) for prime p.

The programs for A167311, the canonical program `A167311.P16369773176810613857` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167311 has offset 1).

The definition of A167311 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166590, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167311.P16369773176810613857

`A165831(n+1)*A166590(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167311

/-- `A165831(n+1)*A166590(n+1)` -/
def P16369773176810613857.Spec : Prop :=
  ∀ n, P16369773176810613857.a n = A167311 (n + 1)

theorem P16369773176810613857.correct : P16369773176810613857.Spec := by
  intro n
  simp only [A167311, Nat.add_sub_cancel]

end A167311

/-! ## A167311.P2071968448437985215

`10^A001222(n+1)*A166590(n+1)`
-/

namespace A167311.P2071968448437985215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166590 (n + 1) : ℚ)

end

end A167311.P2071968448437985215

namespace A167311

/-- `10^A001222(n+1)*A166590(n+1)` -/
def P2071968448437985215.Spec : Prop :=
  ∀ n, P2071968448437985215.a n = (A167311 (n + 1) : ℚ)

end A167311

/-! ## A167311.P11343780482828985561

`∏{e}[n+1, 10^#]*A166590(n+1)`
-/

namespace A167311.P11343780482828985561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), 10 ^ Nat.factorization (f1 n) p : ℕ) : ℤ) * A166590 (n + 1)

end

end A167311.P11343780482828985561

namespace A167311

/-- `∏{e}[n+1, 10^#]*A166590(n+1)` -/
def P11343780482828985561.Spec : Prop :=
  ∀ n, P11343780482828985561.a n = A167311 (n + 1)

end A167311

/-! ## A167311.P17036254582799017933

`A061142(n+1)*A167306(n+1)`
-/

namespace A167311.P17036254582799017933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A167306 (n + 1)

end

end A167311.P17036254582799017933

namespace A167311

/-- `A061142(n+1)*A167306(n+1)` -/
def P17036254582799017933.Spec : Prop :=
  ∀ n, P17036254582799017933.a n = A167311 (n + 1)

end A167311

/-! ## A167311.P17678493957157655408

`A165826(n+1)*A167303(n+1)`
-/

namespace A167311.P17678493957157655408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165826 (n + 1) * A167303 (n + 1)

end

end A167311.P17678493957157655408

namespace A167311

/-- `A165826(n+1)*A167303(n+1)` -/
def P17678493957157655408.Spec : Prop :=
  ∀ n, P17678493957157655408.a n = A167311 (n + 1)

end A167311

/-! ## A167311.P4289046447758701850

`lcm(A167303(n+1), A167306(n+1))`
-/

namespace A167311.P4289046447758701850
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A167303 (n + 1)) (A167306 (n + 1))

end

end A167311.P4289046447758701850

namespace A167311

/-- `lcm(A167303(n+1), A167306(n+1))` -/
def P4289046447758701850.Spec : Prop :=
  ∀ n, (P4289046447758701850.a n : ℤ) = A167311 (n + 1)

end A167311

/-! ## A167311.P13964179481801810190

`A166590(n+1)*A167321(A061142(n+1))`
-/

namespace A167311.P13964179481801810190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (n + 1) * A167321 (A061142 (n + 1)).toNat

end

end A167311.P13964179481801810190

namespace A167311

/-- `A166590(n+1)*A167321(A061142(n+1))` -/
def P13964179481801810190.Spec : Prop :=
  ∀ n, P13964179481801810190.a n = A167311 (n + 1)

end A167311

/-! ## A167311.P13526518839478139475

`A166590(n+1)/A003959(n+1)*A166650(n+1)`
-/

namespace A167311.P13526518839478139475
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166650 (n + 1) : ℚ)

end

end A167311.P13526518839478139475

namespace A167311

/-- `A166590(n+1)/A003959(n+1)*A166650(n+1)` -/
def P13526518839478139475.Spec : Prop :=
  ∀ n, P13526518839478139475.a n = (A167311 (n + 1) : ℚ)

end A167311

/-! ## A167311.P11691128743526374918

`A167303(n+1)/A166590(n+1)*A167306(n+1)`
-/

namespace A167311.P11691128743526374918
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167303 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167306 (n + 1) : ℚ)

end

end A167311.P11691128743526374918

namespace A167311

/-- `A167303(n+1)/A166590(n+1)*A167306(n+1)` -/
def P11691128743526374918.Spec : Prop :=
  ∀ n, P11691128743526374918.a n = (A167311 (n + 1) : ℚ)

end A167311

/-! ## A167311.P15045551888446056428

`A167305(n+1)/A167303(n+1)*A167306(n+1)`
-/

namespace A167311.P15045551888446056428
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167305 (n + 1) : ℚ) / (A167303 (n + 1) : ℚ) * (A167306 (n + 1) : ℚ)

end

end A167311.P15045551888446056428

namespace A167311

/-- `A167305(n+1)/A167303(n+1)*A167306(n+1)` -/
def P15045551888446056428.Spec : Prop :=
  ∀ n, P15045551888446056428.a n = (A167311 (n + 1) : ℚ)

end A167311

/-! ## A167311.P2435107662833884547

`A167306(n+1)/A167305(n+1)*A167309(n+1)`
-/

namespace A167311.P2435107662833884547
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167306 (n + 1) : ℚ) / (A167305 (n + 1) : ℚ) * (A167309 (n + 1) : ℚ)

end

end A167311.P2435107662833884547

namespace A167311

/-- `A167306(n+1)/A167305(n+1)*A167309(n+1)` -/
def P2435107662833884547.Spec : Prop :=
  ∀ n, P2435107662833884547.a n = (A167311 (n + 1) : ℚ)

end A167311

/-! ## A167311.P2524820265201675299

`A166590(n+1)*A167346(A165824(n+1))`
-/

namespace A167311.P2524820265201675299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (n + 1) * A167346 (A165824 (n + 1)).toNat

end

end A167311.P2524820265201675299

namespace A167311

/-- `A166590(n+1)*A167346(A165824(n+1))` -/
def P2524820265201675299.Spec : Prop :=
  ∀ n, P2524820265201675299.a n = A167311 (n + 1)

end A167311

/-! ## A167311.P11031333379891155386

`A061142(n+1)*A166590(A165824(n+1))*A166590(n+1)`
-/

namespace A167311.P11031333379891155386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A166590 (A165824 (n + 1)).toNat * A166590 (n + 1)

end

end A167311.P11031333379891155386

namespace A167311

/-- `A061142(n+1)*A166590(A165824(n+1))*A166590(n+1)` -/
def P11031333379891155386.Spec : Prop :=
  ∀ n, P11031333379891155386.a n = A167311 (n + 1)

end A167311

/-! ## A167311.P2147757927088893144

`A166590(n+1)*A167303(A167304(n+1)/A166590(n+1))`
-/

namespace A167311.P2147757927088893144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (n + 1) * A167303 (SequenceMachineLib.roundAway ((A167304 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ))).toNat

end

end A167311.P2147757927088893144

namespace A167311

/-- `A166590(n+1)*A167303(A167304(n+1)/A166590(n+1))` -/
def P2147757927088893144.Spec : Prop :=
  ∀ n, P2147757927088893144.a n = A167311 (n + 1)

end A167311

/-!
# A167312: Totally multiplicative sequence with a(p) = 2*(p-3) for prime p.

The programs for A167312, the canonical program `A167312.P10911823798209180809` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167312 has offset 1).

The definition of A167312 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166589, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167312.P10911823798209180809

`A061142(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167312

/-- `A061142(n+1)*A166589(n+1)` -/
def P10911823798209180809.Spec : Prop :=
  ∀ n, P10911823798209180809.a n = A167312 (n + 1)

theorem P10911823798209180809.correct : P10911823798209180809.Spec := by
  intro n
  simp only [A167312, Nat.add_sub_cancel]

end A167312

/-! ## A167312.P13499202812731863347

`2^A001222(n+1)*A166589(n+1)`
-/

namespace A167312.P13499202812731863347
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166589 (n + 1) : ℚ)

end

end A167312.P13499202812731863347

namespace A167312

/-- `2^A001222(n+1)*A166589(n+1)` -/
def P13499202812731863347.Spec : Prop :=
  ∀ n, P13499202812731863347.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P9797347192570779361

`2^∑{e}[1+n, #]*A166589(n+1)`
-/

namespace A167312.P9797347192570779361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℤ) * A166589 (n + 1)

end

end A167312.P9797347192570779361

namespace A167312

/-- `2^∑{e}[1+n, #]*A166589(n+1)` -/
def P9797347192570779361.Spec : Prop :=
  ∀ n, P9797347192570779361.a n = A167312 (n + 1)

end A167312

/-! ## A167312.P12492674990330172475

`A167314(1+n)/A061142(n+1)`
-/

namespace A167312.P12492674990330172475
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167314 (1 + n) : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167312.P12492674990330172475

namespace A167312

/-- `A167314(1+n)/A061142(n+1)` -/
def P12492674990330172475.Spec : Prop :=
  ∀ n, P12492674990330172475.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P11523283174279782747

`A167316(n+1)/A165824(n+1)`
-/

namespace A167312.P11523283174279782747
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167316 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ)

end

end A167312.P11523283174279782747

namespace A167312

/-- `A167316(n+1)/A165824(n+1)` -/
def P11523283174279782747.Spec : Prop :=
  ∀ n, P11523283174279782747.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P8542803320089545895

`A167318(n+1)/A165825(n+1)`
-/

namespace A167312.P8542803320089545895
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167318 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ)

end

end A167312.P8542803320089545895

namespace A167312

/-- `A167318(n+1)/A165825(n+1)` -/
def P8542803320089545895.Spec : Prop :=
  ∀ n, P8542803320089545895.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P15985272041085262119

`A167320(n+1)/A165826(n+1)`
-/

namespace A167312.P15985272041085262119
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167320 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ)

end

end A167312.P15985272041085262119

namespace A167312

/-- `A167320(n+1)/A165826(n+1)` -/
def P15985272041085262119.Spec : Prop :=
  ∀ n, P15985272041085262119.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P10763597527754994215

`A167318(n+1)/A061142(n+1)²`
-/

namespace A167312.P10763597527754994215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167318 (n + 1) : ℚ) / (A061142 (n + 1) ^ 2 : ℚ)

end

end A167312.P10763597527754994215

namespace A167312

/-- `A167318(n+1)/A061142(n+1)²` -/
def P10763597527754994215.Spec : Prop :=
  ∀ n, P10763597527754994215.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P2274373284604367091

`A167314(n+1)/sqrt(A165825(n+1))`
-/

namespace A167312.P2274373284604367091
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A167314 (n + 1) : ℝ) / Real.sqrt (A165825 (n + 1) : ℝ)

end

end A167312.P2274373284604367091

namespace A167312

/-- `A167314(n+1)/sqrt(A165825(n+1))` -/
def P2274373284604367091.Spec : Prop :=
  ∀ n, P2274373284604367091.a n = (A167312 (n + 1) : ℝ)

end A167312

/-! ## A167312.P16709697745992519720

`A166589(n+1)/A003959(n+1)*A166642(n+1)`
-/

namespace A167312.P16709697745992519720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166642 (n + 1) : ℚ)

end

end A167312.P16709697745992519720

namespace A167312

/-- `A166589(n+1)/A003959(n+1)*A166642(n+1)` -/
def P16709697745992519720.Spec : Prop :=
  ∀ n, P16709697745992519720.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P3555541245668286660

`A061142(n+1)/A165824(n+1)*A167313(n+1)`
-/

namespace A167312.P3555541245668286660
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167312.P3555541245668286660

namespace A167312

/-- `A061142(n+1)/A165824(n+1)*A167313(n+1)` -/
def P3555541245668286660.Spec : Prop :=
  ∀ n, P3555541245668286660.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P7473556295636789263

`A061142(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167312.P7473556295636789263
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167312.P7473556295636789263

namespace A167312

/-- `A061142(n+1)/A166590(n+1)*A167359(n+1)` -/
def P7473556295636789263.Spec : Prop :=
  ∀ n, P7473556295636789263.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P10829222720785623799

`A165829(n+1)/A167305(n+1)*A167359(n+1)`
-/

namespace A167312.P10829222720785623799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165829 (n + 1) : ℚ) / (A167305 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167312.P10829222720785623799

namespace A167312

/-- `A165829(n+1)/A167305(n+1)*A167359(n+1)` -/
def P10829222720785623799.Spec : Prop :=
  ∀ n, P10829222720785623799.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P10689695386115080745

`A061142(n+1)²/A165827(n+1)*A167313(n+1)`
-/

namespace A167312.P10689695386115080745
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) ^ 2 : ℚ) / (A165827 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167312.P10689695386115080745

namespace A167312

/-- `A061142(n+1)²/A165827(n+1)*A167313(n+1)` -/
def P10689695386115080745.Spec : Prop :=
  ∀ n, P10689695386115080745.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P16894586921047419666

`A003958(A165827(n+1))/A165827(n+1)*A167316(n+1)`
-/

namespace A167312.P16894586921047419666
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (A165827 (n + 1)).toNat : ℚ) / (A165827 (n + 1) : ℚ) * (A167316 (n + 1) : ℚ)

end

end A167312.P16894586921047419666

namespace A167312

/-- `A003958(A165827(n+1))/A165827(n+1)*A167316(n+1)` -/
def P16894586921047419666.Spec : Prop :=
  ∀ n, P16894586921047419666.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P2883119472151029866

`A167318(n+1)/A061142((n+1)²)`
-/

namespace A167312.P2883119472151029866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167318 (n + 1) : ℚ) / (A061142 ((n + 1) ^ 2) : ℚ)

end

end A167312.P2883119472151029866

namespace A167312

/-- `A167318(n+1)/A061142((n+1)²)` -/
def P2883119472151029866.Spec : Prop :=
  ∀ n, P2883119472151029866.a n = (A167312 (n + 1) : ℚ)

end A167312

/-! ## A167312.P17180396897341648857

`A061142((n+1)²)/A165827(n+1)*A167313(n+1)`
-/

namespace A167312.P17180396897341648857
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 ((n + 1) ^ 2) : ℚ) / (A165827 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167312.P17180396897341648857

namespace A167312

/-- `A061142((n+1)²)/A165827(n+1)*A167313(n+1)` -/
def P17180396897341648857.Spec : Prop :=
  ∀ n, P17180396897341648857.a n = (A167312 (n + 1) : ℚ)

end A167312

/-!
# A167313: Totally multiplicative sequence with a(p) = 3*(p-3) for prime p.

The programs for A167313, the canonical program `A167313.P15207471418219056829` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167313 has offset 1).

The definition of A167313 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166589, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167313.P15207471418219056829

`A165824(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167313

/-- `A165824(n+1)*A166589(n+1)` -/
def P15207471418219056829.Spec : Prop :=
  ∀ n, P15207471418219056829.a n = A167313 (n + 1)

theorem P15207471418219056829.correct : P15207471418219056829.Spec := by
  intro n
  simp only [A167313, Nat.add_sub_cancel]

end A167313

/-! ## A167313.P17629487171749519839

`3^A001222(n+1)*A166589(n+1)`
-/

namespace A167313.P17629487171749519839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166589 (n + 1) : ℚ)

end

end A167313.P17629487171749519839

namespace A167313

/-- `3^A001222(n+1)*A166589(n+1)` -/
def P17629487171749519839.Spec : Prop :=
  ∀ n, P17629487171749519839.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P4520732602300911144

`A167316(n+1)/A061142(n+1)`
-/

namespace A167313.P4520732602300911144
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167316 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167313.P4520732602300911144

namespace A167313

/-- `A167316(n+1)/A061142(n+1)` -/
def P4520732602300911144.Spec : Prop :=
  ∀ n, P4520732602300911144.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P10490117293968485943

`A167319(n+1)/A165824(n+1)`
-/

namespace A167313.P10490117293968485943
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167319 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ)

end

end A167313.P10490117293968485943

namespace A167313

/-- `A167319(n+1)/A165824(n+1)` -/
def P10490117293968485943.Spec : Prop :=
  ∀ n, P10490117293968485943.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P5967787903837740052

`A167316(n+1)/2^A001222(n+1)`
-/

namespace A167313.P5967787903837740052
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167316 (n + 1) : ℚ) / (2 : ℚ) ^ (A001222 (n + 1) : ℤ)

end

end A167313.P5967787903837740052

namespace A167313

/-- `A167316(n+1)/2^A001222(n+1)` -/
def P5967787903837740052.Spec : Prop :=
  ∀ n, P5967787903837740052.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P17375819570437470650

`A167319(n+1)/3^A001222(n+1)`
-/

namespace A167313.P17375819570437470650
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167319 (n + 1) : ℚ) / (3 : ℚ) ^ (A001222 (n + 1) : ℤ)

end

end A167313.P17375819570437470650

namespace A167313

/-- `A167319(n+1)/3^A001222(n+1)` -/
def P17375819570437470650.Spec : Prop :=
  ∀ n, P17375819570437470650.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P8233116323786774273

`A165824(n+1)/A003959(n+1)*A167352(n+1)`
-/

namespace A167313.P8233116323786774273
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167313.P8233116323786774273

namespace A167313

/-- `A165824(n+1)/A003959(n+1)*A167352(n+1)` -/
def P8233116323786774273.Spec : Prop :=
  ∀ n, P8233116323786774273.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P9817432998094758371

`A166589(n+1)/A003959(n+1)*A166643(n+1)`
-/

namespace A167313.P9817432998094758371
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166643 (n + 1) : ℚ)

end

end A167313.P9817432998094758371

namespace A167313

/-- `A166589(n+1)/A003959(n+1)*A166643(n+1)` -/
def P9817432998094758371.Spec : Prop :=
  ∀ n, P9817432998094758371.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P16467037971882644911

`A165824(n+1)/A165825(n+1)*A167314(n+1)`
-/

namespace A167313.P16467037971882644911
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167313.P16467037971882644911

namespace A167313

/-- `A165824(n+1)/A165825(n+1)*A167314(n+1)` -/
def P16467037971882644911.Spec : Prop :=
  ∀ n, P16467037971882644911.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P15868003671393262332

`A165824(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167313.P15868003671393262332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167313.P15868003671393262332

namespace A167313

/-- `A165824(n+1)/A166590(n+1)*A167359(n+1)` -/
def P15868003671393262332.Spec : Prop :=
  ∀ n, P15868003671393262332.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P7795698214058745953

`A166633(n+1)/A166634(n+1)*A167314(n+1)`
-/

namespace A167313.P7795698214058745953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166633 (n + 1) : ℚ) / (A166634 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167313.P7795698214058745953

namespace A167313

/-- `A166633(n+1)/A166634(n+1)*A167314(n+1)` -/
def P7795698214058745953.Spec : Prop :=
  ∀ n, P7795698214058745953.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P13781873784539915723

`A165824(n+1)/A061142(n+1)²*A167314(n+1)`
-/

namespace A167313.P13781873784539915723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A061142 (n + 1) ^ 2 : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167313.P13781873784539915723

namespace A167313

/-- `A165824(n+1)/A061142(n+1)²*A167314(n+1)` -/
def P13781873784539915723.Spec : Prop :=
  ∀ n, P13781873784539915723.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P2413588610911970423

`A165827(n+1)/A061142(n+1)²*A167312(n+1)`
-/

namespace A167313.P2413588610911970423
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165827 (n + 1) : ℚ) / (A061142 (n + 1) ^ 2 : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167313.P2413588610911970423

namespace A167313

/-- `A165827(n+1)/A061142(n+1)²*A167312(n+1)` -/
def P2413588610911970423.Spec : Prop :=
  ∀ n, P2413588610911970423.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P7806186520669952738

`A167316(n+1)/A003958(A165827(n+1))`
-/

namespace A167313.P7806186520669952738
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167316 (n + 1) : ℚ) / (A003958 (A165827 (n + 1)).toNat : ℚ)

end

end A167313.P7806186520669952738

namespace A167313

/-- `A167316(n+1)/A003958(A165827(n+1))` -/
def P7806186520669952738.Spec : Prop :=
  ∀ n, P7806186520669952738.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P7224801375425568993

`A165824(n+1)/A061142((n+1)²)*A167314(n+1)`
-/

namespace A167313.P7224801375425568993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A061142 ((n + 1) ^ 2) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167313.P7224801375425568993

namespace A167313

/-- `A165824(n+1)/A061142((n+1)²)*A167314(n+1)` -/
def P7224801375425568993.Spec : Prop :=
  ∀ n, P7224801375425568993.a n = (A167313 (n + 1) : ℚ)

end A167313

/-! ## A167313.P16106909935803907582

`A165827(n+1)/A061142((n+1)²)*A167312(n+1)`
-/

namespace A167313.P16106909935803907582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165827 (n + 1) : ℚ) / (A061142 ((n + 1) ^ 2) : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167313.P16106909935803907582

namespace A167313

/-- `A165827(n+1)/A061142((n+1)²)*A167312(n+1)` -/
def P16106909935803907582.Spec : Prop :=
  ∀ n, P16106909935803907582.a n = (A167313 (n + 1) : ℚ)

end A167313

/-!
# A167314: Totally multiplicative sequence with a(p) = 4*(p-3) for prime p.

The programs for A167314, the canonical program `A167314.P3635504864313680750` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167314 has offset 1).

The definition of A167314 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166589, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167314.P3635504864313680750

`A165825(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167314

/-- `A165825(n+1)*A166589(n+1)` -/
def P3635504864313680750.Spec : Prop :=
  ∀ n, P3635504864313680750.a n = A167314 (n + 1)

theorem P3635504864313680750.correct : P3635504864313680750.Spec := by
  intro n
  simp only [A167314, Nat.add_sub_cancel]

end A167314

/-! ## A167314.P16375371667123722733

`4^A001222(n+1)*A166589(n+1)`
-/

namespace A167314.P16375371667123722733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166589 (n + 1) : ℚ)

end

end A167314.P16375371667123722733

namespace A167314

/-- `4^A001222(n+1)*A166589(n+1)` -/
def P16375371667123722733.Spec : Prop :=
  ∀ n, P16375371667123722733.a n = (A167314 (n + 1) : ℚ)

end A167314

/-! ## A167314.P15410705677508665469

`(2^∑{e}[1+n, #])²*A166589(n+1)`
-/

namespace A167314.P15410705677508665469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) ^ 2 : ℤ) * A166589 (n + 1)

end

end A167314.P15410705677508665469

namespace A167314

/-- `(2^∑{e}[1+n, #])²*A166589(n+1)` -/
def P15410705677508665469.Spec : Prop :=
  ∀ n, P15410705677508665469.a n = A167314 (n + 1)

end A167314

/-! ## A167314.P11835256300113952913

`A061142(n+1)*A167312(n+1)`
-/

namespace A167314.P11835256300113952913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A167312 (n + 1)

end

end A167314.P11835256300113952913

namespace A167314

/-- `A061142(n+1)*A167312(n+1)` -/
def P11835256300113952913.Spec : Prop :=
  ∀ n, P11835256300113952913.a n = A167314 (n + 1)

end A167314

/-! ## A167314.P15385054439227295000

`A167318(n+1)/A061142(n+1)`
-/

namespace A167314.P15385054439227295000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167318 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167314.P15385054439227295000

namespace A167314

/-- `A167318(n+1)/A061142(n+1)` -/
def P15385054439227295000.Spec : Prop :=
  ∀ n, P15385054439227295000.a n = (A167314 (n + 1) : ℚ)

end A167314

/-! ## A167314.P16695099177149504553

`A061142(n+1)²*A166589(n+1)`
-/

namespace A167314.P16695099177149504553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) ^ 2 * A166589 (n + 1)

end

end A167314.P16695099177149504553

namespace A167314

/-- `A061142(n+1)²*A166589(n+1)` -/
def P16695099177149504553.Spec : Prop :=
  ∀ n, P16695099177149504553.a n = A167314 (n + 1)

end A167314

/-! ## A167314.P7784100348319610404

`sqrt(A165825(n+1))*A167312(n+1)`
-/

namespace A167314.P7784100348319610404
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A167312 (n + 1) : ℝ)

end

end A167314.P7784100348319610404

namespace A167314

/-- `sqrt(A165825(n+1))*A167312(n+1)` -/
def P7784100348319610404.Spec : Prop :=
  ∀ n, P7784100348319610404.a n = (A167314 (n + 1) : ℝ)

end A167314

/-! ## A167314.P12224838769428472031

`A000079(A001222(n+1))*A167312(n+1)`
-/

namespace A167314.P12224838769428472031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A001222 (n + 1)).toNat * A167312 (n + 1)

end

end A167314.P12224838769428472031

namespace A167314

/-- `A000079(A001222(n+1))*A167312(n+1)` -/
def P12224838769428472031.Spec : Prop :=
  ∀ n, P12224838769428472031.a n = A167314 (n + 1)

end A167314

/-! ## A167314.P17204487927939087210

`A165825(n+1)/A003959(n+1)*A167352(n+1)`
-/

namespace A167314.P17204487927939087210
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165825 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167314.P17204487927939087210

namespace A167314

/-- `A165825(n+1)/A003959(n+1)*A167352(n+1)` -/
def P17204487927939087210.Spec : Prop :=
  ∀ n, P17204487927939087210.a n = (A167314 (n + 1) : ℚ)

end A167314

/-! ## A167314.P6765507673795943518

`A166589(n+1)/A003959(n+1)*A166644(n+1)`
-/

namespace A167314.P6765507673795943518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166644 (n + 1) : ℚ)

end

end A167314.P6765507673795943518

namespace A167314

/-- `A166589(n+1)/A003959(n+1)*A166644(n+1)` -/
def P6765507673795943518.Spec : Prop :=
  ∀ n, P6765507673795943518.a n = (A167314 (n + 1) : ℚ)

end A167314

/-! ## A167314.P4034766738734156717

`A165825(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167314.P4034766738734156717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165825 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167314.P4034766738734156717

namespace A167314

/-- `A165825(n+1)/A166590(n+1)*A167359(n+1)` -/
def P4034766738734156717.Spec : Prop :=
  ∀ n, P4034766738734156717.a n = (A167314 (n + 1) : ℚ)

end A167314

/-! ## A167314.P11853294756343406044

`A061142(n+1)²/A165824(n+1)*A167313(n+1)`
-/

namespace A167314.P11853294756343406044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) ^ 2 : ℚ) / (A165824 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167314.P11853294756343406044

namespace A167314

/-- `A061142(n+1)²/A165824(n+1)*A167313(n+1)` -/
def P11853294756343406044.Spec : Prop :=
  ∀ n, P11853294756343406044.a n = (A167314 (n + 1) : ℚ)

end A167314

/-! ## A167314.P10358507494466918414

`A003959(A165824(n+1))/A003959(n+1)*A167352(n+1)`
-/

namespace A167314.P10358507494466918414
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (A165824 (n + 1)).toNat : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167314.P10358507494466918414

namespace A167314

/-- `A003959(A165824(n+1))/A003959(n+1)*A167352(n+1)` -/
def P10358507494466918414.Spec : Prop :=
  ∀ n, P10358507494466918414.a n = (A167314 (n + 1) : ℚ)

end A167314

/-! ## A167314.P9641546474867140210

`A167294(A165824(n+1))*A167312(n+1)`
-/

namespace A167314.P9641546474867140210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167294 (A165824 (n + 1)).toNat * A167312 (n + 1)

end

end A167314.P9641546474867140210

namespace A167314

/-- `A167294(A165824(n+1))*A167312(n+1)` -/
def P9641546474867140210.Spec : Prop :=
  ∀ n, P9641546474867140210.a n = A167314 (n + 1)

end A167314

/-! ## A167314.P1645983259682431220

`A003958(A165826(n+1))/A165826(n+1)*A167315(n+1)`
-/

namespace A167314.P1645983259682431220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (A165826 (n + 1)).toNat : ℚ) / (A165826 (n + 1) : ℚ) * (A167315 (n + 1) : ℚ)

end

end A167314.P1645983259682431220

namespace A167314

/-- `A003958(A165826(n+1))/A165826(n+1)*A167315(n+1)` -/
def P1645983259682431220.Spec : Prop :=
  ∀ n, P1645983259682431220.a n = (A167314 (n + 1) : ℚ)

end A167314

/-! ## A167314.P5179192189050017540

`A061142((n+1)²)*A166589(n+1)`
-/

namespace A167314.P5179192189050017540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 ((n + 1) ^ 2) * A166589 (n + 1)

end

end A167314.P5179192189050017540

namespace A167314

/-- `A061142((n+1)²)*A166589(n+1)` -/
def P5179192189050017540.Spec : Prop :=
  ∀ n, P5179192189050017540.a n = A167314 (n + 1)

end A167314

/-! ## A167314.P2852832186845243469

`A061142((n+1)²)/A165824(n+1)*A167313(n+1)`
-/

namespace A167314.P2852832186845243469
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 ((n + 1) ^ 2) : ℚ) / (A165824 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167314.P2852832186845243469

namespace A167314

/-- `A061142((n+1)²)/A165824(n+1)*A167313(n+1)` -/
def P2852832186845243469.Spec : Prop :=
  ∀ n, P2852832186845243469.a n = (A167314 (n + 1) : ℚ)

end A167314

/-!
# A167315: Totally multiplicative sequence with a(p) = 5*(p-3) for prime p.

The programs for A167315, the canonical program `A167315.P14894891535969345852` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167315 has offset 1).

The definition of A167315 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166589, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167315.P14894891535969345852

`A165826(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167315

/-- `A165826(n+1)*A166589(n+1)` -/
def P14894891535969345852.Spec : Prop :=
  ∀ n, P14894891535969345852.a n = A167315 (n + 1)

theorem P14894891535969345852.correct : P14894891535969345852.Spec := by
  intro n
  simp only [A167315, Nat.add_sub_cancel]

end A167315

/-! ## A167315.P378376471276964875

`5^A001222(n+1)*A166589(n+1)`
-/

namespace A167315.P378376471276964875
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166589 (n + 1) : ℚ)

end

end A167315.P378376471276964875

namespace A167315

/-- `5^A001222(n+1)*A166589(n+1)` -/
def P378376471276964875.Spec : Prop :=
  ∀ n, P378376471276964875.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P17841943213013973374

`A167320(n+1)/A061142(n+1)`
-/

namespace A167315.P17841943213013973374
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167320 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167315.P17841943213013973374

namespace A167315

/-- `A167320(n+1)/A061142(n+1)` -/
def P17841943213013973374.Spec : Prop :=
  ∀ n, P17841943213013973374.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P13360037417095484570

`A167320(n+1)/sqrt(A165825(n+1))`
-/

namespace A167315.P13360037417095484570
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A167320 (n + 1) : ℝ) / Real.sqrt (A165825 (n + 1) : ℝ)

end

end A167315.P13360037417095484570

namespace A167315

/-- `A167320(n+1)/sqrt(A165825(n+1))` -/
def P13360037417095484570.Spec : Prop :=
  ∀ n, P13360037417095484570.a n = (A167315 (n + 1) : ℝ)

end A167315

/-! ## A167315.P13880104631261644797

`A166589(n+1)*A166591(A061142(n+1))`
-/

namespace A167315.P13880104631261644797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166589 (n + 1) * A166591 (A061142 (n + 1)).toNat

end

end A167315.P13880104631261644797

namespace A167315

/-- `A166589(n+1)*A166591(A061142(n+1))` -/
def P13880104631261644797.Spec : Prop :=
  ∀ n, P13880104631261644797.a n = A167315 (n + 1)

end A167315

/-! ## A167315.P9579955421038518176

`A167320(n+1)/A000079(A001222(n+1))`
-/

namespace A167315.P9579955421038518176
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167320 (n + 1) : ℚ) / (A000079 (A001222 (n + 1)).toNat : ℚ)

end

end A167315.P9579955421038518176

namespace A167315

/-- `A167320(n+1)/A000079(A001222(n+1))` -/
def P9579955421038518176.Spec : Prop :=
  ∀ n, P9579955421038518176.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P4493755295937528442

`∏{d}[1+n, A007432(A014963(#))]*A165826(n+1)`
-/

namespace A167315.P4493755295937528442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ d ∈ Nat.divisors (f1 n), A007432 (A014963 d).toNat) * A165826 (n + 1)

end

end A167315.P4493755295937528442

namespace A167315

/-- `∏{d}[1+n, A007432(A014963(#))]*A165826(n+1)` -/
def P4493755295937528442.Spec : Prop :=
  ∀ n, P4493755295937528442.a n = A167315 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4493755295937528442.correct : P4493755295937528442.Spec := by
  sequence_tactic Tactics.unfold_references [A167315] [A167315.P4493755295937528442.f1, A167315.P4493755295937528442.a, A167315.P14894891535969345852.a] [A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A165826, A165826.P17731145702728149685.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A000351, A000351.P3157381177678935815.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a, A007427, A007427.P16363569186413612215.f1, A007427.P16363569186413612215.a, A055615, A055615.P8993130195977213181.a] {features := []}

end A167315

/-! ## A167315.P3705730211505125966

`A165826(n+1)/A003959(n+1)*A167352(n+1)`
-/

namespace A167315.P3705730211505125966
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165826 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167315.P3705730211505125966

namespace A167315

/-- `A165826(n+1)/A003959(n+1)*A167352(n+1)` -/
def P3705730211505125966.Spec : Prop :=
  ∀ n, P3705730211505125966.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P5809188538693120572

`A165826(n+1)/A061142(n+1)*A167312(n+1)`
-/

namespace A167315.P5809188538693120572
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165826 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167315.P5809188538693120572

namespace A167315

/-- `A165826(n+1)/A061142(n+1)*A167312(n+1)` -/
def P5809188538693120572.Spec : Prop :=
  ∀ n, P5809188538693120572.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P9612862766913911053

`A165826(n+1)/A165824(n+1)*A167313(n+1)`
-/

namespace A167315.P9612862766913911053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165826 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167315.P9612862766913911053

namespace A167315

/-- `A165826(n+1)/A165824(n+1)*A167313(n+1)` -/
def P9612862766913911053.Spec : Prop :=
  ∀ n, P9612862766913911053.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P2182262856485611048

`A165826(n+1)/A165825(n+1)*A167314(n+1)`
-/

namespace A167315.P2182262856485611048
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165826 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167315.P2182262856485611048

namespace A167315

/-- `A165826(n+1)/A165825(n+1)*A167314(n+1)` -/
def P2182262856485611048.Spec : Prop :=
  ∀ n, P2182262856485611048.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P6240692589231209705

`A165831(n+1)/A165827(n+1)*A167313(n+1)`
-/

namespace A167315.P6240692589231209705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165831 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167315.P6240692589231209705

namespace A167315

/-- `A165831(n+1)/A165827(n+1)*A167313(n+1)` -/
def P6240692589231209705.Spec : Prop :=
  ∀ n, P6240692589231209705.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P12636579234380258003

`A165856(n+1)/A165835(n+1)*A167312(n+1)`
-/

namespace A167315.P12636579234380258003
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165856 (n + 1) : ℚ) / (A165835 (n + 1) : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167315.P12636579234380258003

namespace A167315

/-- `A165856(n+1)/A165835(n+1)*A167312(n+1)` -/
def P12636579234380258003.Spec : Prop :=
  ∀ n, P12636579234380258003.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P3782504730785625310

`A165856(n+1)/A165842(n+1)*A167313(n+1)`
-/

namespace A167315.P3782504730785625310
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165856 (n + 1) : ℚ) / (A165842 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167315.P3782504730785625310

namespace A167315

/-- `A165856(n+1)/A165842(n+1)*A167313(n+1)` -/
def P3782504730785625310.Spec : Prop :=
  ∀ n, P3782504730785625310.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P8951836669530591511

`A165826(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167315.P8951836669530591511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165826 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167315.P8951836669530591511

namespace A167315

/-- `A165826(n+1)/A166590(n+1)*A167359(n+1)` -/
def P8951836669530591511.Spec : Prop :=
  ∀ n, P8951836669530591511.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P3877151428051885372

`A166589(n+1)/A166642(n+1)*A166650(n+1)`
-/

namespace A167315.P3877151428051885372
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A166642 (n + 1) : ℚ) * (A166650 (n + 1) : ℚ)

end

end A167315.P3877151428051885372

namespace A167315

/-- `A166589(n+1)/A166642(n+1)*A166650(n+1)` -/
def P3877151428051885372.Spec : Prop :=
  ∀ n, P3877151428051885372.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P8171839083313474064

`A166635(n+1)/A166634(n+1)*A167314(n+1)`
-/

namespace A167315.P8171839083313474064
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166635 (n + 1) : ℚ) / (A166634 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167315.P8171839083313474064

namespace A167315

/-- `A166635(n+1)/A166634(n+1)*A167314(n+1)` -/
def P8171839083313474064.Spec : Prop :=
  ∀ n, P8171839083313474064.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P2751508160342171107

`A165826(n+1)/A061142(n+1)²*A167314(n+1)`
-/

namespace A167315.P2751508160342171107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165826 (n + 1) : ℚ) / (A061142 (n + 1) ^ 2 : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167315.P2751508160342171107

namespace A167315

/-- `A165826(n+1)/A061142(n+1)²*A167314(n+1)` -/
def P2751508160342171107.Spec : Prop :=
  ∀ n, P2751508160342171107.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P18316673943852428648

`A165831(n+1)/A061142(n+1)²*A167312(n+1)`
-/

namespace A167315.P18316673943852428648
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165831 (n + 1) : ℚ) / (A061142 (n + 1) ^ 2 : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167315.P18316673943852428648

namespace A167315

/-- `A165831(n+1)/A061142(n+1)²*A167312(n+1)` -/
def P18316673943852428648.Spec : Prop :=
  ∀ n, P18316673943852428648.a n = (A167315 (n + 1) : ℚ)

end A167315

/-! ## A167315.P3762330491137868806

`A165826(n+1)/A061142((n+1)²)*A167314(n+1)`
-/

namespace A167315.P3762330491137868806
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165826 (n + 1) : ℚ) / (A061142 ((n + 1) ^ 2) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167315.P3762330491137868806

namespace A167315

/-- `A165826(n+1)/A061142((n+1)²)*A167314(n+1)` -/
def P3762330491137868806.Spec : Prop :=
  ∀ n, P3762330491137868806.a n = (A167315 (n + 1) : ℚ)

end A167315

/-!
# A167316: Totally multiplicative sequence with a(p) = 6*(p-3) for prime p.

The programs for A167316, the canonical program `A167316.P4064799571655654239` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167316 has offset 1).

The definition of A167316 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166589, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167316.P4064799571655654239

`A165827(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167316

/-- `A165827(n+1)*A166589(n+1)` -/
def P4064799571655654239.Spec : Prop :=
  ∀ n, P4064799571655654239.a n = A167316 (n + 1)

theorem P4064799571655654239.correct : P4064799571655654239.Spec := by
  intro n
  simp only [A167316, Nat.add_sub_cancel]

end A167316

/-! ## A167316.P14738853994924681066

`6^A001222(n+1)*A166589(n+1)`
-/

namespace A167316.P14738853994924681066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166589 (n + 1) : ℚ)

end

end A167316.P14738853994924681066

namespace A167316

/-- `6^A001222(n+1)*A166589(n+1)` -/
def P14738853994924681066.Spec : Prop :=
  ∀ n, P14738853994924681066.a n = (A167316 (n + 1) : ℚ)

end A167316

/-! ## A167316.P1731622246561988565

`A061142(n+1)*A167313(n+1)`
-/

namespace A167316.P1731622246561988565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A167313 (n + 1)

end

end A167316.P1731622246561988565

namespace A167316

/-- `A061142(n+1)*A167313(n+1)` -/
def P1731622246561988565.Spec : Prop :=
  ∀ n, P1731622246561988565.a n = A167316 (n + 1)

end A167316

/-! ## A167316.P11560784032293374647

`A165824(n+1)*A167312(n+1)`
-/

namespace A167316.P11560784032293374647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (n + 1) * A167312 (n + 1)

end

end A167316.P11560784032293374647

namespace A167316

/-- `A165824(n+1)*A167312(n+1)` -/
def P11560784032293374647.Spec : Prop :=
  ∀ n, P11560784032293374647.a n = A167316 (n + 1)

end A167316

/-! ## A167316.P1892985435324950810

`abs(A165872(n+1))*A167313(n+1)`
-/

namespace A167316.P1892985435324950810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A165872 (n + 1)| * A167313 (n + 1)

end

end A167316.P1892985435324950810

namespace A167316

/-- `abs(A165872(n+1))*A167313(n+1)` -/
def P1892985435324950810.Spec : Prop :=
  ∀ n, P1892985435324950810.a n = A167316 (n + 1)

end A167316

/-! ## A167316.P16696051798465894503

`sqrt(A165825(n+1))*A167313(n+1)`
-/

namespace A167316.P16696051798465894503
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A167313 (n + 1) : ℝ)

end

end A167316.P16696051798465894503

namespace A167316

/-- `sqrt(A165825(n+1))*A167313(n+1)` -/
def P16696051798465894503.Spec : Prop :=
  ∀ n, P16696051798465894503.a n = (A167316 (n + 1) : ℝ)

end A167316

/-! ## A167316.P13580389362788745538

`A003959(A061142(n+1))*A167312(n+1)`
-/

namespace A167316.P13580389362788745538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A061142 (n + 1)).toNat * A167312 (n + 1)

end

end A167316.P13580389362788745538

namespace A167316

/-- `A003959(A061142(n+1))*A167312(n+1)` -/
def P13580389362788745538.Spec : Prop :=
  ∀ n, P13580389362788745538.a n = A167316 (n + 1)

end A167316

/-! ## A167316.P8438016905024044297

`A003959(sqrt(A165825(n+1)))*A167312(n+1)`
-/

namespace A167316.P8438016905024044297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (SequenceMachineLib.roundAway (Real.sqrt (A165825 (n + 1) : ℝ))).toNat * A167312 (n + 1)

end

end A167316.P8438016905024044297

namespace A167316

/-- `A003959(sqrt(A165825(n+1)))*A167312(n+1)` -/
def P8438016905024044297.Spec : Prop :=
  ∀ n, P8438016905024044297.a n = A167316 (n + 1)

end A167316

/-! ## A167316.P15960861100017673218

`A165827(n+1)/A003959(n+1)*A167352(n+1)`
-/

namespace A167316.P15960861100017673218
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165827 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167316.P15960861100017673218

namespace A167316

/-- `A165827(n+1)/A003959(n+1)*A167352(n+1)` -/
def P15960861100017673218.Spec : Prop :=
  ∀ n, P15960861100017673218.a n = (A167316 (n + 1) : ℚ)

end A167316

/-! ## A167316.P3290882155146423880

`A166643(n+1)/A003959(n+1)*A167312(n+1)`
-/

namespace A167316.P3290882155146423880
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166643 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167316.P3290882155146423880

namespace A167316

/-- `A166643(n+1)/A003959(n+1)*A167312(n+1)` -/
def P3290882155146423880.Spec : Prop :=
  ∀ n, P3290882155146423880.a n = (A167316 (n + 1) : ℚ)

end A167316

/-! ## A167316.P11690530064220539388

`A165824(n+1)/A061142(n+1)*A167314(n+1)`
-/

namespace A167316.P11690530064220539388
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167316.P11690530064220539388

namespace A167316

/-- `A165824(n+1)/A061142(n+1)*A167314(n+1)` -/
def P11690530064220539388.Spec : Prop :=
  ∀ n, P11690530064220539388.a n = (A167316 (n + 1) : ℚ)

end A167316

/-! ## A167316.P10863075943947043220

`A165827(n+1)/A061142(n+1)*A167312(n+1)`
-/

namespace A167316.P10863075943947043220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165827 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167316.P10863075943947043220

namespace A167316

/-- `A165827(n+1)/A061142(n+1)*A167312(n+1)` -/
def P10863075943947043220.Spec : Prop :=
  ∀ n, P10863075943947043220.a n = (A167316 (n + 1) : ℚ)

end A167316

/-! ## A167316.P141407073089680610

`A165827(n+1)/A165825(n+1)*A167314(n+1)`
-/

namespace A167316.P141407073089680610
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165827 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167316.P141407073089680610

namespace A167316

/-- `A165827(n+1)/A165825(n+1)*A167314(n+1)` -/
def P141407073089680610.Spec : Prop :=
  ∀ n, P141407073089680610.a n = (A167316 (n + 1) : ℚ)

end A167316

/-! ## A167316.P12179236751247222979

`A165827(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167316.P12179236751247222979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165827 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167316.P12179236751247222979

namespace A167316

/-- `A165827(n+1)/A166590(n+1)*A167359(n+1)` -/
def P12179236751247222979.Spec : Prop :=
  ∀ n, P12179236751247222979.a n = (A167316 (n + 1) : ℚ)

end A167316

/-! ## A167316.P7675402185565438491

`A003958(A165824(n+1))*A167313(n+1)`
-/

namespace A167316.P7675402185565438491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A165824 (n + 1)).toNat * A167313 (n + 1)

end

end A167316.P7675402185565438491

namespace A167316

/-- `A003958(A165824(n+1))*A167313(n+1)` -/
def P7675402185565438491.Spec : Prop :=
  ∀ n, P7675402185565438491.a n = A167316 (n + 1)

end A167316

/-! ## A167316.P14322559962217384235

`A003959(A165826(n+1))/A003959(n+1)*A167352(n+1)`
-/

namespace A167316.P14322559962217384235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (A165826 (n + 1)).toNat : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167316.P14322559962217384235

namespace A167316

/-- `A003959(A165826(n+1))/A003959(n+1)*A167352(n+1)` -/
def P14322559962217384235.Spec : Prop :=
  ∀ n, P14322559962217384235.a n = (A167316 (n + 1) : ℚ)

end A167316

/-! ## A167316.P14905307973308956956

`A003959(A165826(n+1))/A165826(n+1)*A167315(n+1)`
-/

namespace A167316.P14905307973308956956
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (A165826 (n + 1)).toNat : ℚ) / (A165826 (n + 1) : ℚ) * (A167315 (n + 1) : ℚ)

end

end A167316.P14905307973308956956

namespace A167316

/-- `A003959(A165826(n+1))/A165826(n+1)*A167315(n+1)` -/
def P14905307973308956956.Spec : Prop :=
  ∀ n, P14905307973308956956.a n = (A167316 (n + 1) : ℚ)

end A167316

/-!
# A167317: Totally multiplicative sequence with a(p) = 7*(p-3) for prime p.

The programs for A167317, the canonical program `A167317.P1896838416020808552` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167317 has offset 1).

The definition of A167317 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166589, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167317.P1896838416020808552

`A165828(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167317

/-- `A165828(n+1)*A166589(n+1)` -/
def P1896838416020808552.Spec : Prop :=
  ∀ n, P1896838416020808552.a n = A167317 (n + 1)

theorem P1896838416020808552.correct : P1896838416020808552.Spec := by
  intro n
  simp only [A167317, Nat.add_sub_cancel]

end A167317

/-! ## A167317.P5632814519087511466

`7^A001222(n+1)*A166589(n+1)`
-/

namespace A167317.P5632814519087511466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166589 (n + 1) : ℚ)

end

end A167317.P5632814519087511466

namespace A167317

/-- `7^A001222(n+1)*A166589(n+1)` -/
def P5632814519087511466.Spec : Prop :=
  ∀ n, P5632814519087511466.a n = (A167317 (n + 1) : ℚ)

end A167317

/-! ## A167317.P7210726169805847344

`sqrt(A165870(n+1))*A166589(n+1)`
-/

namespace A167317.P7210726169805847344
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165870 (n + 1) : ℝ) * (A166589 (n + 1) : ℝ)

end

end A167317.P7210726169805847344

namespace A167317

/-- `sqrt(A165870(n+1))*A166589(n+1)` -/
def P7210726169805847344.Spec : Prop :=
  ∀ n, P7210726169805847344.a n = (A167317 (n + 1) : ℝ)

end A167317

/-! ## A167317.P201369353429215874

`A000420(∑{e}[n+1, #])*A166589(n+1)`
-/

namespace A167317.P201369353429215874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) * A166589 (n + 1)

end

end A167317.P201369353429215874

namespace A167317

/-- `A000420(∑{e}[n+1, #])*A166589(n+1)` -/
def P201369353429215874.Spec : Prop :=
  ∀ n, P201369353429215874.a n = A167317 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P201369353429215874.correct : P201369353429215874.Spec := by
  sequence_tactic Tactics.offset_window_closers [A167317] [A167317.P201369353429215874.f1, A167317.P201369353429215874.a, A167317.P1896838416020808552.a] []

end A167317

/-! ## A167317.P10134632464171951779

`A167341(n+1)/(n+1)*A165828(n+1)`
-/

namespace A167317.P10134632464171951779
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167341 (n + 1) : ℚ) / (n + 1 : ℚ) * (A165828 (n + 1) : ℚ)

end

end A167317.P10134632464171951779

namespace A167317

/-- `A167341(n+1)/(n+1)*A165828(n+1)` -/
def P10134632464171951779.Spec : Prop :=
  ∀ n, P10134632464171951779.a n = (A167317 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10134632464171951779.correct : P10134632464171951779.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A167317] [A167317.P10134632464171951779.a, A167317.P1896838416020808552.a] [A165828, A165828.P4152720861513737696.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A167341, A167341.P9615713007832461623.a, A000420, A000420.P3695589171832359676.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167317

/-! ## A167317.P7259794100252422318

`A166589(n+1)*A166637(A061142(n+1))`
-/

namespace A167317.P7259794100252422318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166589 (n + 1) * A166637 (A061142 (n + 1)).toNat

end

end A167317.P7259794100252422318

namespace A167317

/-- `A166589(n+1)*A166637(A061142(n+1))` -/
def P7259794100252422318.Spec : Prop :=
  ∀ n, P7259794100252422318.a n = A167317 (n + 1)

end A167317

/-! ## A167317.P10724570188614470621

`A165828(n+1)/A003959(n+1)*A167352(n+1)`
-/

namespace A167317.P10724570188614470621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165828 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167317.P10724570188614470621

namespace A167317

/-- `A165828(n+1)/A003959(n+1)*A167352(n+1)` -/
def P10724570188614470621.Spec : Prop :=
  ∀ n, P10724570188614470621.a n = (A167317 (n + 1) : ℚ)

end A167317

/-! ## A167317.P4791715786976517172

`A165828(n+1)/A061142(n+1)*A167312(n+1)`
-/

namespace A167317.P4791715786976517172
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165828 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167317.P4791715786976517172

namespace A167317

/-- `A165828(n+1)/A061142(n+1)*A167312(n+1)` -/
def P4791715786976517172.Spec : Prop :=
  ∀ n, P4791715786976517172.a n = (A167317 (n + 1) : ℚ)

end A167317

/-! ## A167317.P5496386383145201458

`A165828(n+1)/A165824(n+1)*A167313(n+1)`
-/

namespace A167317.P5496386383145201458
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165828 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167317.P5496386383145201458

namespace A167317

/-- `A165828(n+1)/A165824(n+1)*A167313(n+1)` -/
def P5496386383145201458.Spec : Prop :=
  ∀ n, P5496386383145201458.a n = (A167317 (n + 1) : ℚ)

end A167317

/-! ## A167317.P9826710279731460997

`A165828(n+1)/A165825(n+1)*A167314(n+1)`
-/

namespace A167317.P9826710279731460997
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165828 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167317.P9826710279731460997

namespace A167317

/-- `A165828(n+1)/A165825(n+1)*A167314(n+1)` -/
def P9826710279731460997.Spec : Prop :=
  ∀ n, P9826710279731460997.a n = (A167317 (n + 1) : ℚ)

end A167317

/-! ## A167317.P386250688126757840

`A165828(n+1)/A165827(n+1)*A167316(n+1)`
-/

namespace A167317.P386250688126757840
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165828 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A167316 (n + 1) : ℚ)

end

end A167317.P386250688126757840

namespace A167317

/-- `A165828(n+1)/A165827(n+1)*A167316(n+1)` -/
def P386250688126757840.Spec : Prop :=
  ∀ n, P386250688126757840.a n = (A167317 (n + 1) : ℚ)

end A167317

/-! ## A167317.P3584937058033287964

`A165828(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167317.P3584937058033287964
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165828 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167317.P3584937058033287964

namespace A167317

/-- `A165828(n+1)/A166590(n+1)*A167359(n+1)` -/
def P3584937058033287964.Spec : Prop :=
  ∀ n, P3584937058033287964.a n = (A167317 (n + 1) : ℚ)

end A167317

/-! ## A167317.P591289932849697969

`A166647(n+1)/A166643(n+1)*A167313(n+1)`
-/

namespace A167317.P591289932849697969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166647 (n + 1) : ℚ) / (A166643 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167317.P591289932849697969

namespace A167317

/-- `A166647(n+1)/A166643(n+1)*A167313(n+1)` -/
def P591289932849697969.Spec : Prop :=
  ∀ n, P591289932849697969.a n = (A167317 (n + 1) : ℚ)

end A167317

/-!
# A167318: Totally multiplicative sequence with a(p) = 8*(p-3) for prime p.

The programs for A167318, the canonical program `A167318.P7293545725422339137` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167318 has offset 1).

The definition of A167318 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166589, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167318.P7293545725422339137

`A165829(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167318

/-- `A165829(n+1)*A166589(n+1)` -/
def P7293545725422339137.Spec : Prop :=
  ∀ n, P7293545725422339137.a n = A167318 (n + 1)

theorem P7293545725422339137.correct : P7293545725422339137.Spec := by
  intro n
  simp only [A167318, Nat.add_sub_cancel]

end A167318

/-! ## A167318.P7310279136139987611

`8^A001222(n+1)*A166589(n+1)`
-/

namespace A167318.P7310279136139987611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166589 (n + 1) : ℚ)

end

end A167318.P7310279136139987611

namespace A167318

/-- `8^A001222(n+1)*A166589(n+1)` -/
def P7310279136139987611.Spec : Prop :=
  ∀ n, P7310279136139987611.a n = (A167318 (n + 1) : ℚ)

end A167318

/-! ## A167318.P6040377967830405613

`A061142(1+n)*A167314(n+1)`
-/

namespace A167318.P6040377967830405613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (1 + n) * A167314 (n + 1)

end

end A167318.P6040377967830405613

namespace A167318

/-- `A061142(1+n)*A167314(n+1)` -/
def P6040377967830405613.Spec : Prop :=
  ∀ n, P6040377967830405613.a n = A167318 (n + 1)

end A167318

/-! ## A167318.P14427871230047235024

`A165825(n+1)*A167312(n+1)`
-/

namespace A167318.P14427871230047235024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165825 (n + 1) * A167312 (n + 1)

end

end A167318.P14427871230047235024

namespace A167318

/-- `A165825(n+1)*A167312(n+1)` -/
def P14427871230047235024.Spec : Prop :=
  ∀ n, P14427871230047235024.a n = A167318 (n + 1)

end A167318

/-! ## A167318.P464912617821792598

`A061142(n+1)²*A167312(n+1)`
-/

namespace A167318.P464912617821792598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) ^ 2 * A167312 (n + 1)

end

end A167318.P464912617821792598

namespace A167318

/-- `A061142(n+1)²*A167312(n+1)` -/
def P464912617821792598.Spec : Prop :=
  ∀ n, P464912617821792598.a n = A167318 (n + 1)

end A167318

/-! ## A167318.P12141098207625499093

`sqrt(A165825(n+1))*A167314(n+1)`
-/

namespace A167318.P12141098207625499093
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A167314 (n + 1) : ℝ)

end

end A167318.P12141098207625499093

namespace A167318

/-- `sqrt(A165825(n+1))*A167314(n+1)` -/
def P12141098207625499093.Spec : Prop :=
  ∀ n, P12141098207625499093.a n = (A167318 (n + 1) : ℝ)

end A167318

/-! ## A167318.P8658167475660743597

`2^A001222(n+1)*A167314(n+1)`
-/

namespace A167318.P8658167475660743597
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A167314 (n + 1) : ℚ)

end

end A167318.P8658167475660743597

namespace A167318

/-- `2^A001222(n+1)*A167314(n+1)` -/
def P8658167475660743597.Spec : Prop :=
  ∀ n, P8658167475660743597.a n = (A167318 (n + 1) : ℚ)

end A167318

/-! ## A167318.P16173272826366246358

`A000079(A001222(n+1))²*A167312(n+1)`
-/

namespace A167318.P16173272826366246358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A001222 (n + 1)).toNat ^ 2 * A167312 (n + 1)

end

end A167318.P16173272826366246358

namespace A167318

/-- `A000079(A001222(n+1))²*A167312(n+1)` -/
def P16173272826366246358.Spec : Prop :=
  ∀ n, P16173272826366246358.a n = A167318 (n + 1)

end A167318

/-! ## A167318.P14965222433735652372

`A000079(2*A001222(n+1))*A167312(n+1)`
-/

namespace A167318.P14965222433735652372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * A001222 (n + 1)).toNat * A167312 (n + 1)

end

end A167318.P14965222433735652372

namespace A167318

/-- `A000079(2*A001222(n+1))*A167312(n+1)` -/
def P14965222433735652372.Spec : Prop :=
  ∀ n, P14965222433735652372.a n = A167318 (n + 1)

end A167318

/-! ## A167318.P2771308399807958950

`A165829(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167318.P2771308399807958950
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165829 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167318.P2771308399807958950

namespace A167318

/-- `A165829(n+1)/A166590(n+1)*A167359(n+1)` -/
def P2771308399807958950.Spec : Prop :=
  ∀ n, P2771308399807958950.a n = (A167318 (n + 1) : ℚ)

end A167318

/-! ## A167318.P2966323090427500325

`A061142(n+1)*A166589(n+1)*A061142(n+1)²`
-/

namespace A167318.P2966323090427500325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A166589 (n + 1) * A061142 (n + 1) ^ 2

end

end A167318.P2966323090427500325

namespace A167318

/-- `A061142(n+1)*A166589(n+1)*A061142(n+1)²` -/
def P2966323090427500325.Spec : Prop :=
  ∀ n, P2966323090427500325.a n = A167318 (n + 1)

end A167318

/-! ## A167318.P15470572099601765937

`A167312(n+1)/A167363(n+1)*A167321(n+1)²`
-/

namespace A167318.P15470572099601765937
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167312 (n + 1) : ℚ) / (A167363 (n + 1) : ℚ) * (A167321 (n + 1) ^ 2 : ℚ)

end

end A167318.P15470572099601765937

namespace A167318

/-- `A167312(n+1)/A167363(n+1)*A167321(n+1)²` -/
def P15470572099601765937.Spec : Prop :=
  ∀ n, P15470572099601765937.a n = (A167318 (n + 1) : ℚ)

end A167318

/-! ## A167318.P17019128715015947720

`A003959(A166643(n+1)/A003959(n+1))*A167312(n+1)`
-/

namespace A167318.P17019128715015947720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (SequenceMachineLib.roundAway ((A166643 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ))).toNat * A167312 (n + 1)

end

end A167318.P17019128715015947720

namespace A167318

/-- `A003959(A166643(n+1)/A003959(n+1))*A167312(n+1)` -/
def P17019128715015947720.Spec : Prop :=
  ∀ n, P17019128715015947720.a n = A167318 (n + 1)

end A167318

/-! ## A167318.P3135583178143793949

`A167312(n+1)*A248692(A165824(n+1))`
-/

namespace A167318.P3135583178143793949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167312 (n + 1) * A248692 (A165824 (n + 1)).toNat

end

end A167318.P3135583178143793949

namespace A167318

/-- `A167312(n+1)*A248692(A165824(n+1))` -/
def P3135583178143793949.Spec : Prop :=
  ∀ n, P3135583178143793949.a n = A167318 (n + 1)

end A167318

/-! ## A167318.P17028317980960318568

`A123667(A123667(n+1))/A123667(n+1)*A167312(n+1)`
-/

namespace A167318.P17028317980960318568
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123667 (A123667 (n + 1)).toNat : ℚ) / (A123667 (n + 1) : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167318.P17028317980960318568

namespace A167318

/-- `A123667(A123667(n+1))/A123667(n+1)*A167312(n+1)` -/
def P17028317980960318568.Spec : Prop :=
  ∀ n, P17028317980960318568.a n = (A167318 (n + 1) : ℚ)

end A167318

/-! ## A167318.P5380964882661266544

`A061142((n+1)²)*A167312(n+1)`
-/

namespace A167318.P5380964882661266544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 ((n + 1) ^ 2) * A167312 (n + 1)

end

end A167318.P5380964882661266544

namespace A167318

/-- `A061142((n+1)²)*A167312(n+1)` -/
def P5380964882661266544.Spec : Prop :=
  ∀ n, P5380964882661266544.a n = A167318 (n + 1)

end A167318

/-! ## A167318.P9955325441630039625

`A061142(n+1)*A166589(n+1)*A061142((n+1)²)`
-/

namespace A167318.P9955325441630039625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A166589 (n + 1) * A061142 ((n + 1) ^ 2)

end

end A167318.P9955325441630039625

namespace A167318

/-- `A061142(n+1)*A166589(n+1)*A061142((n+1)²)` -/
def P9955325441630039625.Spec : Prop :=
  ∀ n, P9955325441630039625.a n = A167318 (n + 1)

end A167318

/-! ## A167318.P9383835987580657940

`A167312(n+1)/A167363(n+1)*A167321((n+1)²)`
-/

namespace A167318.P9383835987580657940
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167312 (n + 1) : ℚ) / (A167363 (n + 1) : ℚ) * (A167321 ((n + 1) ^ 2) : ℚ)

end

end A167318.P9383835987580657940

namespace A167318

/-- `A167312(n+1)/A167363(n+1)*A167321((n+1)²)` -/
def P9383835987580657940.Spec : Prop :=
  ∀ n, P9383835987580657940.a n = (A167318 (n + 1) : ℚ)

end A167318

/-!
# A167319: Totally multiplicative sequence with a(p) = 9*(p-3) for prime p.

The programs for A167319, the canonical program `A167319.P6886657443246084551` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167319 has offset 1).

The definition of A167319 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166589, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167319.P6886657443246084551

`A165830(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167319

/-- `A165830(n+1)*A166589(n+1)` -/
def P6886657443246084551.Spec : Prop :=
  ∀ n, P6886657443246084551.a n = A167319 (n + 1)

theorem P6886657443246084551.correct : P6886657443246084551.Spec := by
  intro n
  simp only [A167319, Nat.add_sub_cancel]

end A167319

/-! ## A167319.P6356411637834506610

`9^A001222(n+1)*A166589(n+1)`
-/

namespace A167319.P6356411637834506610
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166589 (n + 1) : ℚ)

end

end A167319.P6356411637834506610

namespace A167319

/-- `9^A001222(n+1)*A166589(n+1)` -/
def P6356411637834506610.Spec : Prop :=
  ∀ n, P6356411637834506610.a n = (A167319 (n + 1) : ℚ)

end A167319

/-! ## A167319.P7078788818656705448

`A165824(n+1)*A167313(n+1)`
-/

namespace A167319.P7078788818656705448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (n + 1) * A167313 (n + 1)

end

end A167319.P7078788818656705448

namespace A167319

/-- `A165824(n+1)*A167313(n+1)` -/
def P7078788818656705448.Spec : Prop :=
  ∀ n, P7078788818656705448.a n = A167319 (n + 1)

end A167319

/-! ## A167319.P17932394455354183798

`A165824(n+1)²*A166589(n+1)`
-/

namespace A167319.P17932394455354183798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (n + 1) ^ 2 * A166589 (n + 1)

end

end A167319.P17932394455354183798

namespace A167319

/-- `A165824(n+1)²*A166589(n+1)` -/
def P17932394455354183798.Spec : Prop :=
  ∀ n, P17932394455354183798.a n = A167319 (n + 1)

end A167319

/-! ## A167319.P5000711898560787783

`sqrt(A165830(n+1))*A167313(n+1)`
-/

namespace A167319.P5000711898560787783
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165830 (n + 1) : ℝ) * (A167313 (n + 1) : ℝ)

end

end A167319.P5000711898560787783

namespace A167319

/-- `sqrt(A165830(n+1))*A167313(n+1)` -/
def P5000711898560787783.Spec : Prop :=
  ∀ n, P5000711898560787783.a n = (A167319 (n + 1) : ℝ)

end A167319

/-! ## A167319.P8430180471150633732

`A167313(n+1)*A178590(A061142(n+1))`
-/

namespace A167319.P8430180471150633732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167313 (n + 1) * A178590 (A061142 (n + 1)).toNat

end

end A167319.P8430180471150633732

namespace A167319

/-- `A167313(n+1)*A178590(A061142(n+1))` -/
def P8430180471150633732.Spec : Prop :=
  ∀ n, P8430180471150633732.a n = A167319 (n + 1)

end A167319

/-! ## A167319.P8149432224308927085

`A165830(n+1)/A003959(n+1)*A167352(n+1)`
-/

namespace A167319.P8149432224308927085
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165830 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167319.P8149432224308927085

namespace A167319

/-- `A165830(n+1)/A003959(n+1)*A167352(n+1)` -/
def P8149432224308927085.Spec : Prop :=
  ∀ n, P8149432224308927085.a n = (A167319 (n + 1) : ℚ)

end A167319

/-! ## A167319.P11238821617830856120

`A166643(n+1)/A003959(n+1)*A167313(n+1)`
-/

namespace A167319.P11238821617830856120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166643 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167319.P11238821617830856120

namespace A167319

/-- `A166643(n+1)/A003959(n+1)*A167313(n+1)` -/
def P11238821617830856120.Spec : Prop :=
  ∀ n, P11238821617830856120.a n = (A167319 (n + 1) : ℚ)

end A167319

/-! ## A167319.P15915017619286088626

`A165827(n+1)/A061142(n+1)*A167313(n+1)`
-/

namespace A167319.P15915017619286088626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165827 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167319.P15915017619286088626

namespace A167319

/-- `A165827(n+1)/A061142(n+1)*A167313(n+1)` -/
def P15915017619286088626.Spec : Prop :=
  ∀ n, P15915017619286088626.a n = (A167319 (n + 1) : ℚ)

end A167319

/-! ## A167319.P13137416446845801561

`A165830(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167319.P13137416446845801561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165830 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167319.P13137416446845801561

namespace A167319

/-- `A165830(n+1)/A166590(n+1)*A167359(n+1)` -/
def P13137416446845801561.Spec : Prop :=
  ∀ n, P13137416446845801561.a n = (A167319 (n + 1) : ℚ)

end A167319

/-! ## A167319.P5197944006851568055

`A165824(n+1)²/A003959(n+1)*A167352(n+1)`
-/

namespace A167319.P5197944006851568055
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) ^ 2 : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167319.P5197944006851568055

namespace A167319

/-- `A165824(n+1)²/A003959(n+1)*A167352(n+1)` -/
def P5197944006851568055.Spec : Prop :=
  ∀ n, P5197944006851568055.a n = (A167319 (n + 1) : ℚ)

end A167319

/-! ## A167319.P195970611568074621

`(A165824(n+1)/A061142(n+1))²*A167314(n+1)`
-/

namespace A167319.P195970611568074621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A165824 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)) ^ 2 * (A167314 (n + 1) : ℚ)

end

end A167319.P195970611568074621

namespace A167319

/-- `(A165824(n+1)/A061142(n+1))²*A167314(n+1)` -/
def P195970611568074621.Spec : Prop :=
  ∀ n, P195970611568074621.a n = (A167319 (n + 1) : ℚ)

end A167319

/-! ## A167319.P13182740043839472325

`A165824(n+1)²/A165825(n+1)*A167314(n+1)`
-/

namespace A167319.P13182740043839472325
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) ^ 2 : ℚ) / (A165825 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167319.P13182740043839472325

namespace A167319

/-- `A165824(n+1)²/A165825(n+1)*A167314(n+1)` -/
def P13182740043839472325.Spec : Prop :=
  ∀ n, P13182740043839472325.a n = (A167319 (n + 1) : ℚ)

end A167319

/-! ## A167319.P576506684485913974

`(A165827(n+1)/A165825(n+1))²*A167314(n+1)`
-/

namespace A167319.P576506684485913974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A165827 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ)) ^ 2 * (A167314 (n + 1) : ℚ)

end

end A167319.P576506684485913974

namespace A167319

/-- `(A165827(n+1)/A165825(n+1))²*A167314(n+1)` -/
def P576506684485913974.Spec : Prop :=
  ∀ n, P576506684485913974.a n = (A167319 (n + 1) : ℚ)

end A167319

/-! ## A167319.P2561429573371636450

`A003959(A165825(n+1))/A003959(n+1)*A167352(n+1)`
-/

namespace A167319.P2561429573371636450
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (A165825 (n + 1)).toNat : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167319.P2561429573371636450

namespace A167319

/-- `A003959(A165825(n+1))/A003959(n+1)*A167352(n+1)` -/
def P2561429573371636450.Spec : Prop :=
  ∀ n, P2561429573371636450.a n = (A167319 (n + 1) : ℚ)

end A167319

/-! ## A167319.P1716539736599904661

`A166589(n+1)*A167352(A165825(n+1))`
-/

namespace A167319.P1716539736599904661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166589 (n + 1) * A167352 (A165825 (n + 1)).toNat

end

end A167319.P1716539736599904661

namespace A167319

/-- `A166589(n+1)*A167352(A165825(n+1))` -/
def P1716539736599904661.Spec : Prop :=
  ∀ n, P1716539736599904661.a n = A167319 (n + 1)

end A167319

/-! ## A167319.P11257420423749526975

`A165824((n+1)²)*A166589(n+1)`
-/

namespace A167319.P11257420423749526975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 ((n + 1) ^ 2) * A166589 (n + 1)

end

end A167319.P11257420423749526975

namespace A167319

/-- `A165824((n+1)²)*A166589(n+1)` -/
def P11257420423749526975.Spec : Prop :=
  ∀ n, P11257420423749526975.a n = A167319 (n + 1)

end A167319

/-! ## A167319.P17730079389887371775

`A165824((n+1)²)/A003959(n+1)*A167352(n+1)`
-/

namespace A167319.P17730079389887371775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 ((n + 1) ^ 2) : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167319.P17730079389887371775

namespace A167319

/-- `A165824((n+1)²)/A003959(n+1)*A167352(n+1)` -/
def P17730079389887371775.Spec : Prop :=
  ∀ n, P17730079389887371775.a n = (A167319 (n + 1) : ℚ)

end A167319

/-! ## A167319.P15911297502824961688

`A165824((n+1)²)/A165825(n+1)*A167314(n+1)`
-/

namespace A167319.P15911297502824961688
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 ((n + 1) ^ 2) : ℚ) / (A165825 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167319.P15911297502824961688

namespace A167319

/-- `A165824((n+1)²)/A165825(n+1)*A167314(n+1)` -/
def P15911297502824961688.Spec : Prop :=
  ∀ n, P15911297502824961688.a n = (A167319 (n + 1) : ℚ)

end A167319

/-!
# A167320: Totally multiplicative sequence with a(p) = 10*(p-3) for prime p.

The programs for A167320, the canonical program `A167320.P15726980127679535390` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167320 has offset 1).

The definition of A167320 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166589, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167320.P15726980127679535390

`A165831(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167320

/-- `A165831(n+1)*A166589(n+1)` -/
def P15726980127679535390.Spec : Prop :=
  ∀ n, P15726980127679535390.a n = A167320 (n + 1)

theorem P15726980127679535390.correct : P15726980127679535390.Spec := by
  intro n
  simp only [A167320, Nat.add_sub_cancel]

end A167320

/-! ## A167320.P5009069571442452012

`10^A001222(n+1)*A166589(n+1)`
-/

namespace A167320.P5009069571442452012
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166589 (n + 1) : ℚ)

end

end A167320.P5009069571442452012

namespace A167320

/-- `10^A001222(n+1)*A166589(n+1)` -/
def P5009069571442452012.Spec : Prop :=
  ∀ n, P5009069571442452012.a n = (A167320 (n + 1) : ℚ)

end A167320

/-! ## A167320.P1166015064815077337

`A061142(n+1)*A167315(n+1)`
-/

namespace A167320.P1166015064815077337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A167315 (n + 1)

end

end A167320.P1166015064815077337

namespace A167320

/-- `A061142(n+1)*A167315(n+1)` -/
def P1166015064815077337.Spec : Prop :=
  ∀ n, P1166015064815077337.a n = A167320 (n + 1)

end A167320

/-! ## A167320.P2994766232024242975

`A165826(n+1)*A167312(n+1)`
-/

namespace A167320.P2994766232024242975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165826 (n + 1) * A167312 (n + 1)

end

end A167320.P2994766232024242975

namespace A167320

/-- `A165826(n+1)*A167312(n+1)` -/
def P2994766232024242975.Spec : Prop :=
  ∀ n, P2994766232024242975.a n = A167320 (n + 1)

end A167320

/-! ## A167320.P14258014638996598003

`abs(A165872(n+1))*A167315(n+1)`
-/

namespace A167320.P14258014638996598003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A165872 (n + 1)| * A167315 (n + 1)

end

end A167320.P14258014638996598003

namespace A167320

/-- `abs(A165872(n+1))*A167315(n+1)` -/
def P14258014638996598003.Spec : Prop :=
  ∀ n, P14258014638996598003.a n = A167320 (n + 1)

end A167320

/-! ## A167320.P3787509903029080842

`sqrt(A165825(n+1))*A167315(n+1)`
-/

namespace A167320.P3787509903029080842
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A167315 (n + 1) : ℝ)

end

end A167320.P3787509903029080842

namespace A167320

/-- `sqrt(A165825(n+1))*A167315(n+1)` -/
def P3787509903029080842.Spec : Prop :=
  ∀ n, P3787509903029080842.a n = (A167320 (n + 1) : ℝ)

end A167320

/-! ## A167320.P1696477005321951266

`A000079(A001222(n+1))*A167315(n+1)`
-/

namespace A167320.P1696477005321951266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A001222 (n + 1)).toNat * A167315 (n + 1)

end

end A167320.P1696477005321951266

namespace A167320

/-- `A000079(A001222(n+1))*A167315(n+1)` -/
def P1696477005321951266.Spec : Prop :=
  ∀ n, P1696477005321951266.a n = A167320 (n + 1)

end A167320

/-! ## A167320.P535362345170887220

`A165831(n+1)/A003959(n+1)*A167352(n+1)`
-/

namespace A167320.P535362345170887220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165831 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167320.P535362345170887220

namespace A167320

/-- `A165831(n+1)/A003959(n+1)*A167352(n+1)` -/
def P535362345170887220.Spec : Prop :=
  ∀ n, P535362345170887220.a n = (A167320 (n + 1) : ℚ)

end A167320

/-! ## A167320.P3708882149608389181

`A166589(n+1)/A003959(n+1)*A166650(n+1)`
-/

namespace A167320.P3708882149608389181
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166650 (n + 1) : ℚ)

end

end A167320.P3708882149608389181

namespace A167320

/-- `A166589(n+1)/A003959(n+1)*A166650(n+1)` -/
def P3708882149608389181.Spec : Prop :=
  ∀ n, P3708882149608389181.a n = (A167320 (n + 1) : ℚ)

end A167320

/-! ## A167320.P2407118971489797586

`A165826(n+1)/A061142(n+1)*A167314(n+1)`
-/

namespace A167320.P2407118971489797586
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165826 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167320.P2407118971489797586

namespace A167320

/-- `A165826(n+1)/A061142(n+1)*A167314(n+1)` -/
def P2407118971489797586.Spec : Prop :=
  ∀ n, P2407118971489797586.a n = (A167320 (n + 1) : ℚ)

end A167320

/-! ## A167320.P17936227420872847161

`A165831(n+1)/A061142(n+1)*A167312(n+1)`
-/

namespace A167320.P17936227420872847161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165831 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167320.P17936227420872847161

namespace A167320

/-- `A165831(n+1)/A061142(n+1)*A167312(n+1)` -/
def P17936227420872847161.Spec : Prop :=
  ∀ n, P17936227420872847161.a n = (A167320 (n + 1) : ℚ)

end A167320

/-! ## A167320.P10486958086131950134

`A165827(n+1)/A165824(n+1)*A167315(n+1)`
-/

namespace A167320.P10486958086131950134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165827 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167315 (n + 1) : ℚ)

end

end A167320.P10486958086131950134

namespace A167320

/-- `A165827(n+1)/A165824(n+1)*A167315(n+1)` -/
def P10486958086131950134.Spec : Prop :=
  ∀ n, P10486958086131950134.a n = (A167320 (n + 1) : ℚ)

end A167320

/-! ## A167320.P8063006813631823021

`A165831(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167320.P8063006813631823021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165831 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167320.P8063006813631823021

namespace A167320

/-- `A165831(n+1)/A166590(n+1)*A167359(n+1)` -/
def P8063006813631823021.Spec : Prop :=
  ∀ n, P8063006813631823021.a n = (A167320 (n + 1) : ℚ)

end A167320

/-! ## A167320.P14815389715301718448

`A003958(A165824(n+1))*A167315(n+1)`
-/

namespace A167320.P14815389715301718448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A165824 (n + 1)).toNat * A167315 (n + 1)

end

end A167320.P14815389715301718448

namespace A167320

/-- `A003958(A165824(n+1))*A167315(n+1)` -/
def P14815389715301718448.Spec : Prop :=
  ∀ n, P14815389715301718448.a n = A167320 (n + 1)

end A167320

/-! ## A167320.P10827115742123155532

`A000005(A086568(n+1))*A167315(n+1)`
-/

namespace A167320.P10827115742123155532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A086568 (n + 1)).toNat * A167315 (n + 1)

end

end A167320.P10827115742123155532

namespace A167320

/-- `A000005(A086568(n+1))*A167315(n+1)` -/
def P10827115742123155532.Spec : Prop :=
  ∀ n, P10827115742123155532.a n = A167320 (n + 1)

end A167320

/-!
# A167321: Totally multiplicative sequence with a(p) = 2*(p+3) for prime p.

The programs for A167321, there is no canonical definition to state claims against.
-/

/-! ## A167321.P2465349604007328895

`A061142(n+1)*A166591(n+1)`
-/

namespace A167321.P2465349604007328895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A166591 (n + 1)

end

end A167321.P2465349604007328895

/-! ## A167321.P17211311157280880367

`2^A001222(n+1)*A166591(n+1)`
-/

namespace A167321.P17211311157280880367
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166591 (n + 1) : ℚ)

end

end A167321.P17211311157280880367

/-! ## A167321.P10619462008870197277

`2^∑{e}[n+1, #]*A166591(n+1)`
-/

namespace A167321.P10619462008870197277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℤ) * A166591 (n + 1)

end

end A167321.P10619462008870197277

/-! ## A167321.P376487702495305067

`A167323(n+1)/A061142(n+1)`
-/

namespace A167321.P376487702495305067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167323 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167321.P376487702495305067

/-! ## A167321.P1801174374127278669

`A167325(n+1)/A165824(n+1)`
-/

namespace A167321.P1801174374127278669
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167325 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ)

end

end A167321.P1801174374127278669

/-! ## A167321.P662244137955737824

`A167327(n+1)/A165825(n+1)`
-/

namespace A167321.P662244137955737824
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167327 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ)

end

end A167321.P662244137955737824

/-! ## A167321.P14049828640389088546

`A167329(n+1)/A165826(n+1)`
-/

namespace A167321.P14049828640389088546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167329 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ)

end

end A167321.P14049828640389088546

/-! ## A167321.P12280571921272670760

`gcd(A167323(n+1), A167325(n+1))`
-/

namespace A167321.P12280571921272670760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A167323 (n + 1)) (A167325 (n + 1))

end

end A167321.P12280571921272670760

/-! ## A167321.P3318912486959832435

`gcd(A167327(n+1), A167329(n+1))`
-/

namespace A167321.P3318912486959832435
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A167327 (n + 1)) (A167329 (n + 1))

end

end A167321.P3318912486959832435

/-! ## A167321.P4659346792294734636

`A167327(n+1)/A061142(n+1)²`
-/

namespace A167321.P4659346792294734636
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167327 (n + 1) : ℚ) / (A061142 (n + 1) ^ 2 : ℚ)

end

end A167321.P4659346792294734636

/-! ## A167321.P17617551047945775007

`A167323(n+1)²/A167327(n+1)`
-/

namespace A167321.P17617551047945775007
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167323 (n + 1) ^ 2 : ℚ) / (A167327 (n + 1) : ℚ)

end

end A167321.P17617551047945775007

/-! ## A167321.P14526612709922595709

`A167323(n+1)/sqrt(A165825(n+1))`
-/

namespace A167321.P14526612709922595709
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A167323 (n + 1) : ℝ) / Real.sqrt (A165825 (n + 1) : ℝ)

end

end A167321.P14526612709922595709

/-! ## A167321.P2889461567597730903

`A167329(n+1)/A166591(A061142(n+1))`
-/

namespace A167321.P2889461567597730903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167329 (n + 1) : ℚ) / (A166591 (A061142 (n + 1)).toNat : ℚ)

end

end A167321.P2889461567597730903

/-! ## A167321.P14668106632048065418

`A167323(n+1)/A118655(A001222(n+1)+1)`
-/

namespace A167321.P14668106632048065418
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167323 (n + 1) : ℚ) / (A118655 (A001222 (n + 1) + 1).toNat : ℚ)

end

end A167321.P14668106632048065418

/-! ## A167321.P10039891948897741706

`A061142(n+1)/A003958(n+1)*A109624(n+1)`
-/

namespace A167321.P10039891948897741706
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A109624 (n + 1) : ℚ)

end

end A167321.P10039891948897741706

/-! ## A167321.P13274300233551130150

`A166591(n+1)/A003959(n+1)*A166642(n+1)`
-/

namespace A167321.P13274300233551130150
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166642 (n + 1) : ℚ)

end

end A167321.P13274300233551130150

/-! ## A167321.P507166655313627132

`A061142(n+1)/A165824(n+1)*A167322(n+1)`
-/

namespace A167321.P507166655313627132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167322 (n + 1) : ℚ)

end

end A167321.P507166655313627132

/-! ## A167321.P4605831574445783036

`A061142(n+1)/A166590(n+1)*A167360(n+1)`
-/

namespace A167321.P4605831574445783036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167321.P4605831574445783036

/-! ## A167321.P15793304485245352032

`A166591(n+1)/A166590(n+1)*A167303(n+1)`
-/

namespace A167321.P15793304485245352032
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167303 (n + 1) : ℚ)

end

end A167321.P15793304485245352032

/-! ## A167321.P3636761481468656858

`A166591(n+1)/A167322(n+1)*A167325(n+1)`
-/

namespace A167321.P3636761481468656858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A167322 (n + 1) : ℚ) * (A167325 (n + 1) : ℚ)

end

end A167321.P3636761481468656858

/-!
# A167322: Totally multiplicative sequence with a(p) = 3*(p+3) for prime p.

The programs for A167322, there is no canonical definition to state claims against.
-/

/-! ## A167322.P9572067943050484157

`A165824(n+1)*A166591(n+1)`
-/

namespace A167322.P9572067943050484157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (n + 1) * A166591 (n + 1)

end

end A167322.P9572067943050484157

/-! ## A167322.P9297258726524610254

`3^A001222(n+1)*A166591(n+1)`
-/

namespace A167322.P9297258726524610254
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166591 (n + 1) : ℚ)

end

end A167322.P9297258726524610254

/-! ## A167322.P4519576747210013416

`A167325(1+n)/A061142(n+1)`
-/

namespace A167322.P4519576747210013416
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167325 (1 + n) : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167322.P4519576747210013416

/-! ## A167322.P12490260649501946213

`A167328(n+1)/A165824(n+1)`
-/

namespace A167322.P12490260649501946213
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167328 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ)

end

end A167322.P12490260649501946213

/-! ## A167322.P2096631634644732574

`gcd(A167325(n+1), A167328(n+1))`
-/

namespace A167322.P2096631634644732574
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A167325 (n + 1)) (A167328 (n + 1))

end

end A167322.P2096631634644732574

/-! ## A167322.P9371186575066623973

`A167325(n+1)/sqrt(A165825(n+1))`
-/

namespace A167322.P9371186575066623973
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A167325 (n + 1) : ℝ) / Real.sqrt (A165825 (n + 1) : ℝ)

end

end A167322.P9371186575066623973

/-! ## A167322.P13286948948189396974

`A167328(n+1)/sqrt(A165830(n+1))`
-/

namespace A167322.P13286948948189396974
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A167328 (n + 1) : ℝ) / Real.sqrt (A165830 (n + 1) : ℝ)

end

end A167322.P13286948948189396974

/-! ## A167322.P12800550639745173888

`sqrt(sqrt(A167363(n+1))*A167328(n+1))`
-/

namespace A167322.P12800550639745173888
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Real.sqrt (A167363 (n + 1) : ℝ) * (A167328 (n + 1) : ℝ))

end

end A167322.P12800550639745173888

/-! ## A167322.P17909085049872836643

`A003959(A061142(n+1))*A166591(n+1)`
-/

namespace A167322.P17909085049872836643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A061142 (n + 1)).toNat * A166591 (n + 1)

end

end A167322.P17909085049872836643

/-! ## A167322.P10330556897674861047

`A167325(n+1)/A000079(A001222(n+1))`
-/

namespace A167322.P10330556897674861047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167325 (n + 1) : ℚ) / (A000079 (A001222 (n + 1)).toNat : ℚ)

end

end A167322.P10330556897674861047

/-! ## A167322.P10281482279490527609

`A166591(n+1)/A003959(n+1)*A166643(n+1)`
-/

namespace A167322.P10281482279490527609
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166643 (n + 1) : ℚ)

end

end A167322.P10281482279490527609

/-! ## A167322.P1653291449415638134

`A165824(n+1)/A165825(n+1)*A167323(n+1)`
-/

namespace A167322.P1653291449415638134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167323 (n + 1) : ℚ)

end

end A167322.P1653291449415638134

/-! ## A167322.P1636347192972853322

`A165824(n+1)/A166590(n+1)*A167360(n+1)`
-/

namespace A167322.P1636347192972853322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167322.P1636347192972853322

/-! ## A167322.P5952951653089864195

`A166591(n+1)/A167321(n+1)*A167325(n+1)`
-/

namespace A167322.P5952951653089864195
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A167321 (n + 1) : ℚ) * (A167325 (n + 1) : ℚ)

end

end A167322.P5952951653089864195

/-! ## A167322.P12388244866109921872

`A167321(n+1)/A167323(n+1)*A167325(n+1)`
-/

namespace A167322.P12388244866109921872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (n + 1) : ℚ) / (A167323 (n + 1) : ℚ) * (A167325 (n + 1) : ℚ)

end

end A167322.P12388244866109921872

/-! ## A167322.P7907240061549494512

`A167321(n+1)/A167325(n+1)*A167328(n+1)`
-/

namespace A167322.P7907240061549494512
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (n + 1) : ℚ) / (A167325 (n + 1) : ℚ) * (A167328 (n + 1) : ℚ)

end

end A167322.P7907240061549494512

/-! ## A167322.P9754561603532524114

`A167323(n+1)*A167325(n+1)/A167327(n+1)`
-/

namespace A167322.P9754561603532524114
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167323 (n + 1) * A167325 (n + 1) : ℚ) / (A167327 (n + 1) : ℚ)

end

end A167322.P9754561603532524114

/-! ## A167322.P15826448865202108099

`A167324(n+1)*A167325(n+1)/A167329(n+1)`
-/

namespace A167322.P15826448865202108099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167324 (n + 1) * A167325 (n + 1) : ℚ) / (A167329 (n + 1) : ℚ)

end

end A167322.P15826448865202108099

/-! ## A167322.P11754448591196299550

`A165824(n+1)/A061142(n+1)²*A167323(n+1)`
-/

namespace A167322.P11754448591196299550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A061142 (n + 1) ^ 2 : ℚ) * (A167323 (n + 1) : ℚ)

end

end A167322.P11754448591196299550

/-! ## A167322.P15102371739033740986

`A167304(n+1)/A166590(n+1)²*A167360(n+1)`
-/

namespace A167322.P15102371739033740986
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167304 (n + 1) : ℚ) / (A166590 (n + 1) ^ 2 : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167322.P15102371739033740986

/-!
# A167323: Totally multiplicative sequence with a(p) = 4*(p+3) for prime p.

The programs for A167323, there is no canonical definition to state claims against.
-/

/-! ## A167323.P1191067379656384596

`A165825(n+1)*A166591(n+1)`
-/

namespace A167323.P1191067379656384596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165825 (n + 1) * A166591 (n + 1)

end

end A167323.P1191067379656384596

/-! ## A167323.P7813075533036708001

`4^A001222(n+1)*A166591(n+1)`
-/

namespace A167323.P7813075533036708001
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166591 (n + 1) : ℚ)

end

end A167323.P7813075533036708001

/-! ## A167323.P3006981428070327666

`4^∑{e}[n+1, #]*A166591(n+1)`
-/

namespace A167323.P3006981428070327666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℤ) * A166591 (n + 1)

end

end A167323.P3006981428070327666

/-! ## A167323.P2587880719376063518

`2^∑{p}[n+1, val(n+1, #)]*A167321(n+1)`
-/

namespace A167323.P2587880719376063518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (n + 1) p) : ℤ) * A167321 (n + 1)

end

end A167323.P2587880719376063518

/-! ## A167323.P7769818732279326983

`A061142(n+1)*A167321(n+1)`
-/

namespace A167323.P7769818732279326983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A167321 (n + 1)

end

end A167323.P7769818732279326983

/-! ## A167323.P10200910386540106892

`A167327(n+1)/A061142(n+1)`
-/

namespace A167323.P10200910386540106892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167327 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167323.P10200910386540106892

/-! ## A167323.P4361073311265320772

`A061142(n+1)²*A166591(n+1)`
-/

namespace A167323.P4361073311265320772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) ^ 2 * A166591 (n + 1)

end

end A167323.P4361073311265320772

/-! ## A167323.P7655499825682511147

`sqrt(A165825(n+1))*A167321(n+1)`
-/

namespace A167323.P7655499825682511147
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A167321 (n + 1) : ℝ)

end

end A167323.P7655499825682511147

/-! ## A167323.P13759370107544826754

`A167321(n+1)²/A166591(n+1)`
-/

namespace A167323.P13759370107544826754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (n + 1) ^ 2 : ℚ) / (A166591 (n + 1) : ℚ)

end

end A167323.P13759370107544826754

/-! ## A167323.P1772005200194092097

`sqrt(A167321(n+1)*A167327(n+1))`
-/

namespace A167323.P1772005200194092097
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167321 (n + 1) * A167327 (n + 1) : ℝ)

end

end A167323.P1772005200194092097

/-! ## A167323.P7490596979384577039

`A167325(n+1)²/A167328(n+1)`
-/

namespace A167323.P7490596979384577039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167325 (n + 1) ^ 2 : ℚ) / (A167328 (n + 1) : ℚ)

end

end A167323.P7490596979384577039

/-! ## A167323.P4969286689396494068

`2^A001222(n+1)*A167321(n+1)`
-/

namespace A167323.P4969286689396494068
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A167321 (n + 1) : ℚ)

end

end A167323.P4969286689396494068

/-! ## A167323.P8715301759346710853

`A167327(n+1)/2^A001222(n+1)`
-/

namespace A167323.P8715301759346710853
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167327 (n + 1) : ℚ) / (2 : ℚ) ^ (A001222 (n + 1) : ℤ)

end

end A167323.P8715301759346710853

/-! ## A167323.P13957377469495651076

`A109624(n+1)/A003958(n+1)*A165825(n+1)`
-/

namespace A167323.P13957377469495651076
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109624 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A165825 (n + 1) : ℚ)

end

end A167323.P13957377469495651076

/-! ## A167323.P10492327201254331303

`A166591(n+1)/A003959(n+1)*A166644(n+1)`
-/

namespace A167323.P10492327201254331303
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166644 (n + 1) : ℚ)

end

end A167323.P10492327201254331303

/-! ## A167323.P12744580491621837460

`A165825(n+1)/A166590(n+1)*A167360(n+1)`
-/

namespace A167323.P12744580491621837460
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165825 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167323.P12744580491621837460

/-! ## A167323.P11625804869027347610

`A166591(n+1)/A166590(n+1)*A167305(n+1)`
-/

namespace A167323.P11625804869027347610
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167323.P11625804869027347610

/-! ## A167323.P9988455997861042192

`A166634(n+1)/A166633(n+1)*A167322(n+1)`
-/

namespace A167323.P9988455997861042192
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166634 (n + 1) : ℚ) / (A166633 (n + 1) : ℚ) * (A167322 (n + 1) : ℚ)

end

end A167323.P9988455997861042192

/-! ## A167323.P6600328352359704719

`A166591(n+1)/A167321(n+1)*A167327(n+1)`
-/

namespace A167323.P6600328352359704719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A167321 (n + 1) : ℚ) * (A167327 (n + 1) : ℚ)

end

end A167323.P6600328352359704719

/-! ## A167323.P4729083913390398872

`A167321(n+1)/A167322(n+1)*A167325(n+1)`
-/

namespace A167323.P4729083913390398872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (n + 1) : ℚ) / (A167322 (n + 1) : ℚ) * (A167325 (n + 1) : ℚ)

end

end A167323.P4729083913390398872

/-!
# A167324: Totally multiplicative sequence with a(p) = 5*(p+3) for prime p.

The programs for A167324, there is no canonical definition to state claims against.
-/

/-! ## A167324.P6879352098713023137

`A165826(n+1)*A166591(n+1)`
-/

namespace A167324.P6879352098713023137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165826 (n + 1) * A166591 (n + 1)

end

end A167324.P6879352098713023137

/-! ## A167324.P13375700164283562562

`5^A001222(n+1)*A166591(n+1)`
-/

namespace A167324.P13375700164283562562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166591 (n + 1) : ℚ)

end

end A167324.P13375700164283562562

/-! ## A167324.P16475430170219979854

`A167329(1+n)/A061142(n+1)`
-/

namespace A167324.P16475430170219979854
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167329 (1 + n) : ℚ) / (A061142 (n + 1) : ℚ)

end

end A167324.P16475430170219979854

/-! ## A167324.P17913381487012713739

`sqrt(A167363(n+1))*A165826(n+1)`
-/

namespace A167324.P17913381487012713739
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167363 (n + 1) : ℝ) * (A165826 (n + 1) : ℝ)

end

end A167324.P17913381487012713739

/-! ## A167324.P9336702412974724067

`A167329(n+1)/sqrt(A165825(n+1))`
-/

namespace A167324.P9336702412974724067
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A167329 (n + 1) : ℝ) / Real.sqrt (A165825 (n + 1) : ℝ)

end

end A167324.P9336702412974724067

/-! ## A167324.P7614896700049907589

`A167329(n+1)/2^A001222(n+1)`
-/

namespace A167324.P7614896700049907589
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167329 (n + 1) : ℚ) / (2 : ℚ) ^ (A001222 (n + 1) : ℤ)

end

end A167324.P7614896700049907589

/-! ## A167324.P2362538128367247740

`A166591(A061142(n+1))*A166591(n+1)`
-/

namespace A167324.P2362538128367247740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166591 (A061142 (n + 1)).toNat * A166591 (n + 1)

end

end A167324.P2362538128367247740

/-! ## A167324.P3163578183714215643

`gcd(A167329(n+1)/A165872(n+1), A000038(n))`
-/

namespace A167324.P3163578183714215643
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((A167329 (n + 1) : ℚ) / (A165872 (n + 1) : ℚ))) (A000038 n)

end

end A167324.P3163578183714215643

/-! ## A167324.P9119855904138142651

`A165826(n+1)/A003959(n+1)*A167353(n+1)`
-/

namespace A167324.P9119855904138142651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165826 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167353 (n + 1) : ℚ)

end

end A167324.P9119855904138142651

/-! ## A167324.P6548240496248280555

`A165826(n+1)/A165830(n+1)*A167328(n+1)`
-/

namespace A167324.P6548240496248280555
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165826 (n + 1) : ℚ) / (A165830 (n + 1) : ℚ) * (A167328 (n + 1) : ℚ)

end

end A167324.P6548240496248280555

/-! ## A167324.P11979009902813272147

`A165826(n+1)/A166590(n+1)*A167360(n+1)`
-/

namespace A167324.P11979009902813272147
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165826 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167324.P11979009902813272147

/-! ## A167324.P150490014117800822

`A166591(n+1)/A166642(n+1)*A166650(n+1)`
-/

namespace A167324.P150490014117800822
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A166642 (n + 1) : ℚ) * (A166650 (n + 1) : ℚ)

end

end A167324.P150490014117800822

/-! ## A167324.P15640344595027499557

`A166635(n+1)/A166633(n+1)*A167322(n+1)`
-/

namespace A167324.P15640344595027499557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166635 (n + 1) : ℚ) / (A166633 (n + 1) : ℚ) * (A167322 (n + 1) : ℚ)

end

end A167324.P15640344595027499557

/-! ## A167324.P13246228134533442610

`A166591(n+1)/A167321(n+1)*A167329(n+1)`
-/

namespace A167324.P13246228134533442610
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A167321 (n + 1) : ℚ) * (A167329 (n + 1) : ℚ)

end

end A167324.P13246228134533442610

/-! ## A167324.P2486815843493412110

`A167321(n+1)/A167323(n+1)*A167329(n+1)`
-/

namespace A167324.P2486815843493412110
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (n + 1) : ℚ) / (A167323 (n + 1) : ℚ) * (A167329 (n + 1) : ℚ)

end

end A167324.P2486815843493412110

/-! ## A167324.P3148395130153815088

`A167322(n+1)/A167325(n+1)*A167329(n+1)`
-/

namespace A167324.P3148395130153815088
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167322 (n + 1) : ℚ) / (A167325 (n + 1) : ℚ) * (A167329 (n + 1) : ℚ)

end

end A167324.P3148395130153815088

/-! ## A167324.P3657339634929484814

`A167323(n+1)/A167327(n+1)*A167329(n+1)`
-/

namespace A167324.P3657339634929484814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167323 (n + 1) : ℚ) / (A167327 (n + 1) : ℚ) * (A167329 (n + 1) : ℚ)

end

end A167324.P3657339634929484814

/-! ## A167324.P3548876094755473118

`A109624(A061142(n+1))/A003958(n+1)*A109624(n+1)`
-/

namespace A167324.P3548876094755473118
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109624 (A061142 (n + 1)).toNat : ℚ) / (A003958 (n + 1) : ℚ) * (A109624 (n + 1) : ℚ)

end

end A167324.P3548876094755473118

/-! ## A167324.P7385020015292945103

`A109624(A061142(n+1))/A061142(n+1)*A167321(n+1)`
-/

namespace A167324.P7385020015292945103
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109624 (A061142 (n + 1)).toNat : ℚ) / (A061142 (n + 1) : ℚ) * (A167321 (n + 1) : ℚ)

end

end A167324.P7385020015292945103

/-! ## A167324.P10379446043534755866

`A109624(A061142(n+1))/A165825(n+1)*A167323(n+1)`
-/

namespace A167324.P10379446043534755866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109624 (A061142 (n + 1)).toNat : ℚ) / (A165825 (n + 1) : ℚ) * (A167323 (n + 1) : ℚ)

end

end A167324.P10379446043534755866

/-!
# A167325: Totally multiplicative sequence with a(p) = 6*(p+3) for prime p.

The programs for A167325, there is no canonical definition to state claims against.
-/

/-! ## A167325.P14212985059394680878

`A165827(n+1)*A166591(n+1)`
-/

namespace A167325.P14212985059394680878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165827 (n + 1) * A166591 (n + 1)

end

end A167325.P14212985059394680878

/-! ## A167325.P13740099580147745656

`6^A001222(n+1)*A166591(n+1)`
-/

namespace A167325.P13740099580147745656
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166591 (n + 1) : ℚ)

end

end A167325.P13740099580147745656

/-! ## A167325.P15303048805648962365

`A061142(n+1)*A167322(n+1)`
-/

namespace A167325.P15303048805648962365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A167322 (n + 1)

end

end A167325.P15303048805648962365

/-! ## A167325.P7664374831113251407

`A165824(n+1)*A167321(n+1)`
-/

namespace A167325.P7664374831113251407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (n + 1) * A167321 (n + 1)

end

end A167325.P7664374831113251407

/-! ## A167325.P655593234006799162

`lcm(A167321(n+1), A167322(n+1))`
-/

namespace A167325.P655593234006799162
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A167321 (n + 1)) (A167322 (n + 1))

end

end A167325.P655593234006799162

/-! ## A167325.P7183700985838841461

`sqrt(A165825(n+1))*A167322(n+1)`
-/

namespace A167325.P7183700985838841461
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A167322 (n + 1) : ℝ)

end

end A167325.P7183700985838841461

/-! ## A167325.P17592034399933214751

`sqrt(A167323(n+1)*A167328(n+1))`
-/

namespace A167325.P17592034399933214751
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167323 (n + 1) * A167328 (n + 1) : ℝ)

end

end A167325.P17592034399933214751

/-! ## A167325.P1140931615059409750

`3^A001222(n+1)*A167321(n+1)`
-/

namespace A167325.P1140931615059409750
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A167321 (n + 1) : ℚ)

end

end A167325.P1140931615059409750

/-! ## A167325.P12745161633587878194

`A000079(A001222(n+1))*A167322(n+1)`
-/

namespace A167325.P12745161633587878194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A001222 (n + 1)).toNat * A167322 (n + 1)

end

end A167325.P12745161633587878194

/-! ## A167325.P16353809286618690278

`A003959(A061142(n+1))*A167321(n+1)`
-/

namespace A167325.P16353809286618690278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A061142 (n + 1)).toNat * A167321 (n + 1)

end

end A167325.P16353809286618690278

/-! ## A167325.P3986952792816913182

`A166591(n+1)*A359530(A061142(n+1))`
-/

namespace A167325.P3986952792816913182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166591 (n + 1) * A359530 (A061142 (n + 1)).toNat

end

end A167325.P3986952792816913182

/-! ## A167325.P14052385705629099850

`A165824(n+1)/A061142(n+1)*A167323(n+1)`
-/

namespace A167325.P14052385705629099850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167323 (n + 1) : ℚ)

end

end A167325.P14052385705629099850

/-! ## A167325.P2110883951919745660

`A165827(n+1)/A166590(n+1)*A167360(n+1)`
-/

namespace A167325.P2110883951919745660
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165827 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167325.P2110883951919745660

/-! ## A167325.P3632788837113011998

`A166591(n+1)/A166590(n+1)*A167307(n+1)`
-/

namespace A167325.P3632788837113011998
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167307 (n + 1) : ℚ)

end

end A167325.P3632788837113011998

/-! ## A167325.P111214759712898589

`A167321(n+1)/A166591(n+1)*A167322(n+1)`
-/

namespace A167325.P111214759712898589
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (n + 1) : ℚ) / (A166591 (n + 1) : ℚ) * (A167322 (n + 1) : ℚ)

end

end A167325.P111214759712898589

/-! ## A167325.P17884142347830405526

`A167322(n+1)/A167321(n+1)*A167323(n+1)`
-/

namespace A167325.P17884142347830405526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167322 (n + 1) : ℚ) / (A167321 (n + 1) : ℚ) * (A167323 (n + 1) : ℚ)

end

end A167325.P17884142347830405526

/-! ## A167325.P9585660602780877026

`A167321(n+1)/A167322(n+1)*A167328(n+1)`
-/

namespace A167325.P9585660602780877026
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (n + 1) : ℚ) / (A167322 (n + 1) : ℚ) * (A167328 (n + 1) : ℚ)

end

end A167325.P9585660602780877026

/-! ## A167325.P9226689733246183778

`A167322(n+1)/A167323(n+1)*A167327(n+1)`
-/

namespace A167325.P9226689733246183778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167322 (n + 1) : ℚ) / (A167323 (n + 1) : ℚ) * (A167327 (n + 1) : ℚ)

end

end A167325.P9226689733246183778

/-! ## A167325.P17656298100001690294

`A167322(n+1)/A167324(n+1)*A167329(n+1)`
-/

namespace A167325.P17656298100001690294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167322 (n + 1) : ℚ) / (A167324 (n + 1) : ℚ) * (A167329 (n + 1) : ℚ)

end

end A167325.P17656298100001690294

/-! ## A167325.P840039849626903405

`sqrt(A061142(n+1)*A167321(n+1)*A167328(n+1))`
-/

namespace A167325.P840039849626903405
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A061142 (n + 1) * A167321 (n + 1) * A167328 (n + 1) : ℝ)

end

end A167325.P840039849626903405

/-!
# A167326: Totally multiplicative sequence with a(p) = 7*(p+3) for prime p.

The programs for A167326, there is no canonical definition to state claims against.
-/

/-! ## A167326.P6430872315365711651

`A165828(n+1)*A166591(n+1)`
-/

namespace A167326.P6430872315365711651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165828 (n + 1) * A166591 (n + 1)

end

end A167326.P6430872315365711651

/-! ## A167326.P6144320806503936000

`7^A001222(n+1)*A166591(n+1)`
-/

namespace A167326.P6144320806503936000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166591 (n + 1) : ℚ)

end

end A167326.P6144320806503936000

/-! ## A167326.P11314695173710366604

`sqrt(A167363(n+1))*A165828(n+1)`
-/

namespace A167326.P11314695173710366604
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167363 (n + 1) : ℝ) * (A165828 (n + 1) : ℝ)

end

end A167326.P11314695173710366604

/-! ## A167326.P9225056525425414033

`root(A167363(C(n+1, n)), 2)*A165828(n+1)`
-/

namespace A167326.P9225056525425414033
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A167363 (Nat.choose (n + 1) n) : ℝ) ^ (1 / (2 : ℝ)) * (A165828 (n + 1) : ℝ)

end

end A167326.P9225056525425414033

/-! ## A167326.P12033638131181786654

`A109624(n+1)/A003958(n+1)*A165828(n+1)`
-/

namespace A167326.P12033638131181786654
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109624 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A165828 (n + 1) : ℚ)

end

end A167326.P12033638131181786654

/-! ## A167326.P18156933955933968142

`A165828(n+1)/A003959(n+1)*A167353(n+1)`
-/

namespace A167326.P18156933955933968142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165828 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167353 (n + 1) : ℚ)

end

end A167326.P18156933955933968142

/-! ## A167326.P2967390103786713435

`A165828(n+1)/A061142(n+1)*A167321(n+1)`
-/

namespace A167326.P2967390103786713435
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165828 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167321 (n + 1) : ℚ)

end

end A167326.P2967390103786713435

/-! ## A167326.P7247886520145963359

`A165828(n+1)/A165824(n+1)*A167322(n+1)`
-/

namespace A167326.P7247886520145963359
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165828 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167322 (n + 1) : ℚ)

end

end A167326.P7247886520145963359

/-! ## A167326.P4251837158276383947

`A165828(n+1)/A166590(n+1)*A167360(n+1)`
-/

namespace A167326.P4251837158276383947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165828 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167326.P4251837158276383947

/-! ## A167326.P4781946388824162227

`gcd(A167321(n+1), A167328(n+1))*A165828(n+1)`
-/

namespace A167326.P4781946388824162227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A167321 (n + 1)) (A167328 (n + 1)) : ℤ) * A165828 (n + 1)

end

end A167326.P4781946388824162227

/-! ## A167326.P1042359419449225117

`A166591(n+1)*A359530(A165824(n+1))`
-/

namespace A167326.P1042359419449225117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166591 (n + 1) * A359530 (A165824 (n + 1)).toNat

end

end A167326.P1042359419449225117

/-!
# A167327: Totally multiplicative sequence with a(p) = 8*(p+3) for prime p.

The programs for A167327, there is no canonical definition to state claims against.
-/

/-! ## A167327.P466276703709390287

`A165829(n+1)*A166591(n+1)`
-/

namespace A167327.P466276703709390287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165829 (n + 1) * A166591 (n + 1)

end

end A167327.P466276703709390287

/-! ## A167327.P5755691287635308217

`8^A001222(n+1)*A166591(n+1)`
-/

namespace A167327.P5755691287635308217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166591 (n + 1) : ℚ)

end

end A167327.P5755691287635308217

/-! ## A167327.P5299532887489991728

`(2^∑{p}[n+1, val(n+1, #)])²*A167321(n+1)`
-/

namespace A167327.P5299532887489991728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ (∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (n + 1) p)) ^ 2 : ℤ) * A167321 (n + 1)

end

end A167327.P5299532887489991728

/-! ## A167327.P17496527938646323009

`A061142(n+1)*A167323(n+1)`
-/

namespace A167327.P17496527938646323009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A167323 (n + 1)

end

end A167327.P17496527938646323009

/-! ## A167327.P14166383886254790950

`A165825(n+1)*A167321(n+1)`
-/

namespace A167327.P14166383886254790950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165825 (n + 1) * A167321 (n + 1)

end

end A167327.P14166383886254790950

/-! ## A167327.P12041314282439785158

`A061142(n+1)²*A167321(n+1)`
-/

namespace A167327.P12041314282439785158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) ^ 2 * A167321 (n + 1)

end

end A167327.P12041314282439785158

/-! ## A167327.P17354182567569381921

`sqrt(A165825(n+1))*A167323(n+1)`
-/

namespace A167327.P17354182567569381921
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A167323 (n + 1) : ℝ)

end

end A167327.P17354182567569381921

/-! ## A167327.P5066980678188329415

`A167323(n+1)²/A167321(n+1)`
-/

namespace A167327.P5066980678188329415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167323 (n + 1) ^ 2 : ℚ) / (A167321 (n + 1) : ℚ)

end

end A167327.P5066980678188329415

/-! ## A167327.P8637490395735518245

`A118655(A001222(n+1)+1)*A167323(n+1)`
-/

namespace A167327.P8637490395735518245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118655 (A001222 (n + 1) + 1).toNat * A167323 (n + 1)

end

end A167327.P8637490395735518245

/-! ## A167327.P4213209877044108105

`A165829(n+1)/A166590(n+1)*A167360(n+1)`
-/

namespace A167327.P4213209877044108105
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165829 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167327.P4213209877044108105

/-! ## A167327.P26157390578187342

`A167321(n+1)/A166591(n+1)*A167323(n+1)`
-/

namespace A167327.P26157390578187342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (n + 1) : ℚ) / (A166591 (n + 1) : ℚ) * (A167323 (n + 1) : ℚ)

end

end A167327.P26157390578187342

/-! ## A167327.P10226576347992106359

`A167323(n+1)/A167322(n+1)*A167325(n+1)`
-/

namespace A167327.P10226576347992106359
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167323 (n + 1) : ℚ) / (A167322 (n + 1) : ℚ) * (A167325 (n + 1) : ℚ)

end

end A167327.P10226576347992106359

/-! ## A167327.P7185586319669088022

`A167323(n+1)/A167324(n+1)*A167329(n+1)`
-/

namespace A167327.P7185586319669088022
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167323 (n + 1) : ℚ) / (A167324 (n + 1) : ℚ) * (A167329 (n + 1) : ℚ)

end

end A167327.P7185586319669088022

/-! ## A167327.P13166788962070317439

`A061142(n+1)*A166591(n+1)*A061142(n+1)²`
-/

namespace A167327.P13166788962070317439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A166591 (n + 1) * A061142 (n + 1) ^ 2

end

end A167327.P13166788962070317439

/-! ## A167327.P2828633245709881103

`(A167325(n+1)/A167322(n+1))²*A167321(n+1)`
-/

namespace A167327.P2828633245709881103
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167325 (n + 1) : ℚ) / (A167322 (n + 1) : ℚ)) ^ 2 * (A167321 (n + 1) : ℚ)

end

end A167327.P2828633245709881103

/-! ## A167327.P14840408558589186800

`A167321(n+1)/A167363(n+1)*A167321(n+1)²`
-/

namespace A167327.P14840408558589186800
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (n + 1) : ℚ) / (A167363 (n + 1) : ℚ) * (A167321 (n + 1) ^ 2 : ℚ)

end

end A167327.P14840408558589186800

/-! ## A167327.P18102173271061476078

`A167321(A165824(n+1))/A165824(n+1)*A167321(n+1)`
-/

namespace A167327.P18102173271061476078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (A165824 (n + 1)).toNat : ℚ) / (A165824 (n + 1) : ℚ) * (A167321 (n + 1) : ℚ)

end

end A167327.P18102173271061476078

/-! ## A167327.P10596724852802768403

`A000005(A076734(n+1))*A167323(n+1)`
-/

namespace A167327.P10596724852802768403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A076734 (n + 1)).toNat * A167323 (n + 1)

end

end A167327.P10596724852802768403

/-! ## A167327.P11537822362928292293

`A061142((n+1)²)*A167321(n+1)`
-/

namespace A167327.P11537822362928292293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 ((n + 1) ^ 2) * A167321 (n + 1)

end

end A167327.P11537822362928292293

/-! ## A167327.P11487238598790521462

`A167323((n+1)²)/A167321(n+1)`
-/

namespace A167327.P11487238598790521462
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167323 ((n + 1) ^ 2) : ℚ) / (A167321 (n + 1) : ℚ)

end

end A167327.P11487238598790521462

/-!
# A167328: Totally multiplicative sequence with a(p) = 9*(p+3) for prime p.

The programs for A167328, there is no canonical definition to state claims against.
-/

/-! ## A167328.P6307730006316201457

`A165830(n+1)*A166591(n+1)`
-/

namespace A167328.P6307730006316201457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165830 (n + 1) * A166591 (n + 1)

end

end A167328.P6307730006316201457

/-! ## A167328.P10413736291486618689

`9^A001222(n+1)*A166591(n+1)`
-/

namespace A167328.P10413736291486618689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166591 (n + 1) : ℚ)

end

end A167328.P10413736291486618689

/-! ## A167328.P10020813037824932876

`A165824(1+n)*A167322(n+1)`
-/

namespace A167328.P10020813037824932876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (1 + n) * A167322 (n + 1)

end

end A167328.P10020813037824932876

/-! ## A167328.P5854494269796535791

`A165824(n+1)²*A166591(n+1)`
-/

namespace A167328.P5854494269796535791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165824 (n + 1) ^ 2 * A166591 (n + 1)

end

end A167328.P5854494269796535791

/-! ## A167328.P2444653892165312408

`sqrt(A165830(n+1))*A167322(n+1)`
-/

namespace A167328.P2444653892165312408
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165830 (n + 1) : ℝ) * (A167322 (n + 1) : ℝ)

end

end A167328.P2444653892165312408

/-! ## A167328.P9760840865393381816

`A167322(n+1)²/A166591(n+1)`
-/

namespace A167328.P9760840865393381816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167322 (n + 1) ^ 2 : ℚ) / (A166591 (n + 1) : ℚ)

end

end A167328.P9760840865393381816

/-! ## A167328.P17780933304138546270

`A167325(n+1)²/A167323(n+1)`
-/

namespace A167328.P17780933304138546270
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167325 (n + 1) ^ 2 : ℚ) / (A167323 (n + 1) : ℚ)

end

end A167328.P17780933304138546270

/-! ## A167328.P7719254273009217343

`3^A001222(n+1)*A167322(n+1)`
-/

namespace A167328.P7719254273009217343
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A167322 (n + 1) : ℚ)

end

end A167328.P7719254273009217343

/-! ## A167328.P2166136360132950938

`A167322(n+1)²/sqrt(A167363(n+1))`
-/

namespace A167328.P2166136360132950938
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A167322 (n + 1) ^ 2 : ℝ) / Real.sqrt (A167363 (n + 1) : ℝ)

end

end A167328.P2166136360132950938

/-! ## A167328.P15215765022706286178

`A003959(A061142(n+1))*A167322(n+1)`
-/

namespace A167328.P15215765022706286178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A061142 (n + 1)).toNat * A167322 (n + 1)

end

end A167328.P15215765022706286178

/-! ## A167328.P3525516683843812792

`A003959(A061142(n+1))²*A166591(n+1)`
-/

namespace A167328.P3525516683843812792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A061142 (n + 1)).toNat ^ 2 * A166591 (n + 1)

end

end A167328.P3525516683843812792

/-! ## A167328.P6399850433995087327

`A166633(n+1)/A003958(n+1)*A167322(n+1)`
-/

namespace A167328.P6399850433995087327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166633 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A167322 (n + 1) : ℚ)

end

end A167328.P6399850433995087327

/-! ## A167328.P706594177520137516

`A165830(n+1)/A166590(n+1)*A167360(n+1)`
-/

namespace A167328.P706594177520137516
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165830 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167328.P706594177520137516

/-! ## A167328.P15783934455884598848

`A167322(n+1)/A167321(n+1)*A167325(n+1)`
-/

namespace A167328.P15783934455884598848
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167322 (n + 1) : ℚ) / (A167321 (n + 1) : ℚ) * (A167325 (n + 1) : ℚ)

end

end A167328.P15783934455884598848

/-! ## A167328.P15977848470017327142

`(A165824(n+1)/A061142(n+1))²*A167323(n+1)`
-/

namespace A167328.P15977848470017327142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A165824 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)) ^ 2 * (A167323 (n + 1) : ℚ)

end

end A167328.P15977848470017327142

/-! ## A167328.P8853248544242878827

`A061142(n+1)/A167321(n+1)*A167322(n+1)²`
-/

namespace A167328.P8853248544242878827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061142 (n + 1) : ℚ) / (A167321 (n + 1) : ℚ) * (A167322 (n + 1) ^ 2 : ℚ)

end

end A167328.P8853248544242878827

/-! ## A167328.P14780890720556620036

`A165824(n+1)²/A165825(n+1)*A167323(n+1)`
-/

namespace A167328.P14780890720556620036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165824 (n + 1) ^ 2 : ℚ) / (A165825 (n + 1) : ℚ) * (A167323 (n + 1) : ℚ)

end

end A167328.P14780890720556620036

/-! ## A167328.P13473154339374869007

`(A165827(n+1)*A166591(n+1))²/A167323(n+1)`
-/

namespace A167328.P13473154339374869007
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A165827 (n + 1) * A166591 (n + 1)) ^ 2 : ℚ) / (A167323 (n + 1) : ℚ)

end

end A167328.P13473154339374869007

/-! ## A167328.P3495813128126507485

`(A167322(n+1)/A167321(n+1))²*A167323(n+1)`
-/

namespace A167328.P3495813128126507485
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167322 (n + 1) : ℚ) / (A167321 (n + 1) : ℚ)) ^ 2 * (A167323 (n + 1) : ℚ)

end

end A167328.P3495813128126507485

/-! ## A167328.P18325790202709336053

`A167322(n+1)²/gcd(A167322(n+1), A167324(n+1))`
-/

namespace A167328.P18325790202709336053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167322 (n + 1) ^ 2 : ℚ) / (Int.gcd (A167322 (n + 1)) (A167324 (n + 1)) : ℚ)

end

end A167328.P18325790202709336053

/-!
# A167329: Totally multiplicative sequence with a(p) = 10*(p+3) for prime p.

The programs for A167329, there is no canonical definition to state claims against.
-/

/-! ## A167329.P157135580132422392

`A165831(n+1)*A166591(n+1)`
-/

namespace A167329.P157135580132422392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165831 (n + 1) * A166591 (n + 1)

end

end A167329.P157135580132422392

/-! ## A167329.P9491595754394369812

`10^A001222(n+1)*A166591(n+1)`
-/

namespace A167329.P9491595754394369812
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166591 (n + 1) : ℚ)

end

end A167329.P9491595754394369812

/-! ## A167329.P4865710571767479857

`A061142(n+1)*A167324(n+1)`
-/

namespace A167329.P4865710571767479857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A167324 (n + 1)

end

end A167329.P4865710571767479857

/-! ## A167329.P12448560303641613400

`A165826(n+1)*A167321(n+1)`
-/

namespace A167329.P12448560303641613400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165826 (n + 1) * A167321 (n + 1)

end

end A167329.P12448560303641613400

/-! ## A167329.P2010126220206253214

`lcm(A167321(n+1), A167324(n+1))`
-/

namespace A167329.P2010126220206253214
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A167321 (n + 1)) (A167324 (n + 1))

end

end A167329.P2010126220206253214

/-! ## A167329.P18363558681850154492

`sqrt(A165825(n+1))*A167324(n+1)`
-/

namespace A167329.P18363558681850154492
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A167324 (n + 1) : ℝ)

end

end A167329.P18363558681850154492

/-! ## A167329.P15284382090035907781

`2^A001222(n+1)*A167324(n+1)`
-/

namespace A167329.P15284382090035907781
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A167324 (n + 1) : ℚ)

end

end A167329.P15284382090035907781

/-! ## A167329.P13481530573038744784

`A109624(A061142(n+1))*A167321(n+1)`
-/

namespace A167329.P13481530573038744784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109624 (A061142 (n + 1)).toNat * A167321 (n + 1)

end

end A167329.P13481530573038744784

/-! ## A167329.P17823891203690718968

`A166591(n+1)*A167321(A061142(n+1))`
-/

namespace A167329.P17823891203690718968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166591 (n + 1) * A167321 (A061142 (n + 1)).toNat

end

end A167329.P17823891203690718968

/-! ## A167329.P3772942778767118044

`A166591(n+1)/A003959(n+1)*A166650(n+1)`
-/

namespace A167329.P3772942778767118044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A166650 (n + 1) : ℚ)

end

end A167329.P3772942778767118044

/-! ## A167329.P16111096777031989817

`A165831(n+1)/A166590(n+1)*A167360(n+1)`
-/

namespace A167329.P16111096777031989817
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165831 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167329.P16111096777031989817

/-! ## A167329.P14938627224432699322

`A167321(n+1)/A166591(n+1)*A167324(n+1)`
-/

namespace A167329.P14938627224432699322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (n + 1) : ℚ) / (A166591 (n + 1) : ℚ) * (A167324 (n + 1) : ℚ)

end

end A167329.P14938627224432699322

/-! ## A167329.P13512837517214416040

`A167323(n+1)/A167321(n+1)*A167324(n+1)`
-/

namespace A167329.P13512837517214416040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167323 (n + 1) : ℚ) / (A167321 (n + 1) : ℚ) * (A167324 (n + 1) : ℚ)

end

end A167329.P13512837517214416040

/-! ## A167329.P6109054883256312885

`A167324(n+1)/A167322(n+1)*A167325(n+1)`
-/

namespace A167329.P6109054883256312885
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167324 (n + 1) : ℚ) / (A167322 (n + 1) : ℚ) * (A167325 (n + 1) : ℚ)

end

end A167329.P6109054883256312885

/-! ## A167329.P7559074368576704783

`A167324(n+1)/A167323(n+1)*A167327(n+1)`
-/

namespace A167329.P7559074368576704783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167324 (n + 1) : ℚ) / (A167323 (n + 1) : ℚ) * (A167327 (n + 1) : ℚ)

end

end A167329.P7559074368576704783

/-! ## A167329.P10422580637065807814

`A109624(A061142(n+1))/A061142(n+1)*A167323(n+1)`
-/

namespace A167329.P10422580637065807814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109624 (A061142 (n + 1)).toNat : ℚ) / (A061142 (n + 1) : ℚ) * (A167323 (n + 1) : ℚ)

end

end A167329.P10422580637065807814

/-! ## A167329.P15683735487162502339

`A167321(A061142(n+1))/A165825(n+1)*A167323(n+1)`
-/

namespace A167329.P15683735487162502339
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (A061142 (n + 1)).toNat : ℚ) / (A165825 (n + 1) : ℚ) * (A167323 (n + 1) : ℚ)

end

end A167329.P15683735487162502339

/-! ## A167329.P17090789907437517003

`A166591(n+1)*A167321(A167321(n+1)/A166591(n+1))`
-/

namespace A167329.P17090789907437517003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166591 (n + 1) * A167321 (SequenceMachineLib.roundAway ((A167321 (n + 1) : ℚ) / (A166591 (n + 1) : ℚ))).toNat

end

end A167329.P17090789907437517003

/-! ## A167329.P12262541201334125518

`A167321(n+1)²/A167323(n+1)*A167321(A061142(n+1))`
-/

namespace A167329.P12262541201334125518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (n + 1) ^ 2 : ℚ) / (A167323 (n + 1) : ℚ) * (A167321 (A061142 (n + 1)).toNat : ℚ)

end

end A167329.P12262541201334125518

/-! ## A167329.P14101324508501214184

`A167322(n+1)²/A167328(n+1)*A167321(A061142(n+1))`
-/

namespace A167329.P14101324508501214184
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167322 (n + 1) ^ 2 : ℚ) / (A167328 (n + 1) : ℚ) * (A167321 (A061142 (n + 1)).toNat : ℚ)

end

end A167329.P14101324508501214184

/-!
# A167330: Totally multiplicative sequence with a(p) = 2*(2p-1) = 4p-2 for prime p.

The programs for A167330, the canonical program `A167330.P13311422161193416646` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167330 has offset 1).

The definition of A167330 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166651, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167330.P13311422161193416646

`A061142(n+1)*A166651(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167330

/-- `A061142(n+1)*A166651(n+1)` -/
def P13311422161193416646.Spec : Prop :=
  ∀ n, P13311422161193416646.a n = A167330 (n + 1)

theorem P13311422161193416646.correct : P13311422161193416646.Spec := by
  intro n
  simp only [A167330, Nat.add_sub_cancel]

end A167330

/-! ## A167330.P9606326768648530246

`2^A001222(n+1)*A166651(n+1)`
-/

namespace A167330.P9606326768648530246
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166651 (n + 1) : ℚ)

end

end A167330.P9606326768648530246

namespace A167330

/-- `2^A001222(n+1)*A166651(n+1)` -/
def P9606326768648530246.Spec : Prop :=
  ∀ n, P9606326768648530246.a n = (A167330 (n + 1) : ℚ)

end A167330

/-! ## A167330.P40812010384152760

`lcm(A165872(1+n), A166651(n+1))`
-/

namespace A167330.P40812010384152760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A165872 (1 + n)) (A166651 (n + 1))

end

end A167330.P40812010384152760

namespace A167330

/-- `lcm(A165872(1+n), A166651(n+1))` -/
def P40812010384152760.Spec : Prop :=
  ∀ n, (P40812010384152760.a n : ℤ) = A167330 (n + 1)

end A167330

/-! ## A167330.P15767459762057713109

`2^Δ[A022559(n)]*A166651(n+1)`
-/

namespace A167330.P15767459762057713109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (f1 (n + 1) - f1 n : ℤ) * (A166651 (n + 1) : ℚ)

end

end A167330.P15767459762057713109

namespace A167330

/-- `2^Δ[A022559(n)]*A166651(n+1)` -/
def P15767459762057713109.Spec : Prop :=
  ∀ n, P15767459762057713109.a n = (A167330 (n + 1) : ℚ)

end A167330

/-! ## A167330.P11604709323670978972

`A000079(A001222(n+1))*A166651(n+1)`
-/

namespace A167330.P11604709323670978972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A001222 (n + 1)).toNat * A166651 (n + 1)

end

end A167330.P11604709323670978972

namespace A167330

/-- `A000079(A001222(n+1))*A166651(n+1)` -/
def P11604709323670978972.Spec : Prop :=
  ∀ n, P11604709323670978972.a n = A167330 (n + 1)

end A167330

/-! ## A167330.P10911147777708106486

`∏{d}[n+1, A004273(A004273(A120007(#)))+1]`
-/

namespace A167330.P10911147777708106486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), (A004273 (A004273 (A120007 d).toNat).toNat + 1)

end

end A167330.P10911147777708106486

namespace A167330

/-- `∏{d}[n+1, A004273(A004273(A120007(#)))+1]` -/
def P10911147777708106486.Spec : Prop :=
  ∀ n, P10911147777708106486.a n = A167330 (n + 1)

end A167330

/-! ## A167330.P7325241512572650675

`A166651(n+1)*A250479(A165824(n+1))`
-/

namespace A167330.P7325241512572650675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166651 (n + 1) * A250479 (A165824 (n + 1)).toNat

end

end A167330.P7325241512572650675

namespace A167330

/-- `A166651(n+1)*A250479(A165824(n+1))` -/
def P7325241512572650675.Spec : Prop :=
  ∀ n, P7325241512572650675.a n = A167330 (n + 1)

end A167330

/-!
# A167331: Totally multiplicative sequence with a(p) = 2*(3p-1) = 6p-2 for prime p.

The programs for A167331, there is no canonical definition to state claims against.
-/

/-! ## A167331.P16976597006411686982

`A061142(n+1)*A166652(n+1)`
-/

namespace A167331.P16976597006411686982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A166652 (n + 1)

end

end A167331.P16976597006411686982

/-! ## A167331.P10395368304174217434

`2^A001222(n+1)*A166652(n+1)`
-/

namespace A167331.P10395368304174217434
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166652 (n + 1) : ℚ)

end

end A167331.P10395368304174217434

/-! ## A167331.P7530771117995439716

`abs(A165872(n+1)*A166652(n+1))`
-/

namespace A167331.P7530771117995439716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A165872 (n + 1) * A166652 (n + 1)|

end

end A167331.P7530771117995439716

/-! ## A167331.P11169012836769018275

`sqrt(A165825(n+1))*A166652(n+1)`
-/

namespace A167331.P11169012836769018275
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A166652 (n + 1) : ℝ)

end

end A167331.P11169012836769018275

/-! ## A167331.P1733413083399893870

`A000079(Δ[A022559(n)])*A166652(n+1)`
-/

namespace A167331.P1733413083399893870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (f1 (n + 1) - f1 n).toNat * A166652 (n + 1)

end

end A167331.P1733413083399893870

/-! ## A167331.P14696821836214121864

`A000079(A001222(n+1))*A166652(n+1)`
-/

namespace A167331.P14696821836214121864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A001222 (n + 1)).toNat * A166652 (n + 1)

end

end A167331.P14696821836214121864

/-! ## A167331.P981629666541362108

`A011782(A073093(n+1))*A166652(n+1)`
-/

namespace A167331.P981629666541362108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A073093 (n + 1)).toNat * A166652 (n + 1)

end

end A167331.P981629666541362108

/-! ## A167331.P15604826241173432458

`A122111(A105560(n+1))*A166652(n+1)`
-/

namespace A167331.P15604826241173432458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122111 (A105560 (n + 1)).toNat * A166652 (n + 1)

end

end A167331.P15604826241173432458

/-! ## A167331.P13354301877703554288

`A016116(A255201(n+1))*A166652(n+1)`
-/

namespace A167331.P13354301877703554288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (A255201 (n + 1)).toNat * A166652 (n + 1)

end

end A167331.P13354301877703554288

/-! ## A167331.P18411914357738213601

`∏{e}[A181821(n+1), A330410(#)-1]`
-/

namespace A167331.P18411914357738213601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (A330410 (Nat.factorization (f1 n).natAbs p) - 1)

end

end A167331.P18411914357738213601

/-!
# A167332: Totally multiplicative sequence with a(p) = 2*(4*p-1) = 8*p-2 for prime p.

The programs for A167332, the canonical program `A167332.P5296278499809472685` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167332 has offset 1).

The definition of A167332 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166653, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167332.P5296278499809472685

`A061142(n+1)*A166653(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A167332

/-- `A061142(n+1)*A166653(n+1)` -/
def P5296278499809472685.Spec : Prop :=
  ∀ n, P5296278499809472685.a n = A167332 (n + 1)

theorem P5296278499809472685.correct : P5296278499809472685.Spec := by
  intro n
  simp only [A167332, Nat.add_sub_cancel]

end A167332

/-! ## A167332.P12128438685895417821

`2^A001222(n+1)*A166653(n+1)`
-/

namespace A167332.P12128438685895417821
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166653 (n + 1) : ℚ)

end

end A167332.P12128438685895417821

namespace A167332

/-- `2^A001222(n+1)*A166653(n+1)` -/
def P12128438685895417821.Spec : Prop :=
  ∀ n, P12128438685895417821.a n = (A167332 (n + 1) : ℚ)

end A167332

/-! ## A167332.P15113953248723789654

`lcm(A165872(n+1), A166653(n+1))`
-/

namespace A167332.P15113953248723789654
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A165872 (n + 1)) (A166653 (n + 1))

end

end A167332.P15113953248723789654

namespace A167332

/-- `lcm(A165872(n+1), A166653(n+1))` -/
def P15113953248723789654.Spec : Prop :=
  ∀ n, (P15113953248723789654.a n : ℤ) = A167332 (n + 1)

end A167332

/-! ## A167332.P18397803822790472201

`sqrt(A165825(n+1))*A166653(n+1)`
-/

namespace A167332.P18397803822790472201
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A166653 (n + 1) : ℝ)

end

end A167332.P18397803822790472201

namespace A167332

/-- `sqrt(A165825(n+1))*A166653(n+1)` -/
def P18397803822790472201.Spec : Prop :=
  ∀ n, P18397803822790472201.a n = (A167332 (n + 1) : ℝ)

end A167332

/-! ## A167332.P11228419675586647077

`A000079(A001222(n+1))*A166653(n+1)`
-/

namespace A167332.P11228419675586647077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A001222 (n + 1)).toNat * A166653 (n + 1)

end

end A167332.P11228419675586647077

namespace A167332

/-- `A000079(A001222(n+1))*A166653(n+1)` -/
def P11228419675586647077.Spec : Prop :=
  ∀ n, P11228419675586647077.a n = A167332 (n + 1)

end A167332

/-! ## A167332.P11589189747169949344

`lcm(A061142(n+1), A166653(A000027(n+1)))`
-/

namespace A167332.P11589189747169949344
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A061142 (n + 1)) (A166653 (A000027 (n + 1)).toNat)

end

end A167332.P11589189747169949344

namespace A167332

/-- `lcm(A061142(n+1), A166653(A000027(n+1)))` -/
def P11589189747169949344.Spec : Prop :=
  ∀ n, (P11589189747169949344.a n : ℤ) = A167332 (n + 1)

end A167332

/-! ## A167332.P245908906600064609

`A165831(n+1)/A165826(n+1)*A166653(n+1)`
-/

namespace A167332.P245908906600064609
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165831 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A166653 (n + 1) : ℚ)

end

end A167332.P245908906600064609

namespace A167332

/-- `A165831(n+1)/A165826(n+1)*A166653(n+1)` -/
def P245908906600064609.Spec : Prop :=
  ∀ n, P245908906600064609.a n = (A167332 (n + 1) : ℚ)

end A167332

/-! ## A167332.P17010313658095828757

`A003958(A165824(n+1))*A166653(n+1)`
-/

namespace A167332.P17010313658095828757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A165824 (n + 1)).toNat * A166653 (n + 1)

end

end A167332.P17010313658095828757

namespace A167332

/-- `A003958(A165824(n+1))*A166653(n+1)` -/
def P17010313658095828757.Spec : Prop :=
  ∀ n, P17010313658095828757.a n = A167332 (n + 1)

end A167332

/-! ## A167332.P3834758973883493726

`A003958(A165827(n+1))*A166653(n+1)`
-/

namespace A167332.P3834758973883493726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A165827 (n + 1)).toNat * A166653 (n + 1)

end

end A167332.P3834758973883493726

namespace A167332

/-- `A003958(A165827(n+1))*A166653(n+1)` -/
def P3834758973883493726.Spec : Prop :=
  ∀ n, P3834758973883493726.a n = A167332 (n + 1)

end A167332

/-!
# A167333: Totally multiplicative sequence with a(p) = 2*(5p-1) = 10p-2 for prime p.

The programs for A167333, there is no canonical definition to state claims against.
-/

/-! ## A167333.P10174680384046066533

`A061142(n+1)*A166654(n+1)`
-/

namespace A167333.P10174680384046066533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A166654 (n + 1)

end

end A167333.P10174680384046066533

/-! ## A167333.P12577060010289204087

`2^A001222(n+1)*A166654(n+1)`
-/

namespace A167333.P12577060010289204087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166654 (n + 1) : ℚ)

end

end A167333.P12577060010289204087

/-! ## A167333.P6488978485189418154

`abs(A165872(n+1)*A166654(n+1))`
-/

namespace A167333.P6488978485189418154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A165872 (n + 1) * A166654 (n + 1)|

end

end A167333.P6488978485189418154

/-! ## A167333.P17135927949745755808

`sqrt(A165825(n+1))*A166654(n+1)`
-/

namespace A167333.P17135927949745755808
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A166654 (n + 1) : ℝ)

end

end A167333.P17135927949745755808

/-! ## A167333.P13989268336485926316

`A003958(A165824(n+1))*A166654(n+1)`
-/

namespace A167333.P13989268336485926316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A165824 (n + 1)).toNat * A166654 (n + 1)

end

end A167333.P13989268336485926316

/-! ## A167333.P7297371735244733806

`A003963(A165827(n+1))*A166654(n+1)`
-/

namespace A167333.P7297371735244733806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A165827 (n + 1)).toNat * A166654 (n + 1)

end

end A167333.P7297371735244733806

/-!
# A167334: Totally multiplicative sequence with a(p) = 2*(2p+1) = 4p+2 for prime p.

The programs for A167334, the canonical program `A167334.P15740776329947131718` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167334 has offset 1).

The definition of A167334 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166660, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167334.P15740776329947131718

`A061142(n+1)*A166660(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A167334

/-- `A061142(n+1)*A166660(n+1)` -/
def P15740776329947131718.Spec : Prop :=
  ∀ n, P15740776329947131718.a n = A167334 (n + 1)

theorem P15740776329947131718.correct : P15740776329947131718.Spec := by
  intro n
  simp only [A167334, Nat.add_sub_cancel]

end A167334

/-! ## A167334.P17372026173825970751

`2^A001222(n+1)*A166660(n+1)`
-/

namespace A167334.P17372026173825970751
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166660 (n + 1) : ℚ)

end

end A167334.P17372026173825970751

namespace A167334

/-- `2^A001222(n+1)*A166660(n+1)` -/
def P17372026173825970751.Spec : Prop :=
  ∀ n, P17372026173825970751.a n = (A167334 (n + 1) : ℚ)

end A167334

/-! ## A167334.P247832838026957142

`lcm(A165872(n+1), A166660(n+1))`
-/

namespace A167334.P247832838026957142
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A165872 (n + 1)) (A166660 (n + 1))

end

end A167334.P247832838026957142

namespace A167334

/-- `lcm(A165872(n+1), A166660(n+1))` -/
def P247832838026957142.Spec : Prop :=
  ∀ n, (P247832838026957142.a n : ℤ) = A167334 (n + 1)

end A167334

/-! ## A167334.P3373896225147371074

`sqrt(A165825(n+1))*A166660(n+1)`
-/

namespace A167334.P3373896225147371074
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A166660 (n + 1) : ℝ)

end

end A167334.P3373896225147371074

namespace A167334

/-- `sqrt(A165825(n+1))*A166660(n+1)` -/
def P3373896225147371074.Spec : Prop :=
  ∀ n, P3373896225147371074.a n = (A167334 (n + 1) : ℝ)

end A167334

/-! ## A167334.P378643215134984851

`A000079(val(∏{e}[n+1, 2^#], 2))*A166660(n+1)`
-/

namespace A167334.P378643215134984851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f1 n), 2 ^ Nat.factorization (f1 n) p) 2) * A166660 (n + 1)

end

end A167334.P378643215134984851

namespace A167334

/-- `A000079(val(∏{e}[n+1, 2^#], 2))*A166660(n+1)` -/
def P378643215134984851.Spec : Prop :=
  ∀ n, P378643215134984851.a n = A167334 (n + 1)

end A167334

/-! ## A167334.P12953842498492637764

`A000079(A001222(n+1))*A166660(n+1)`
-/

namespace A167334.P12953842498492637764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A001222 (n + 1)).toNat * A166660 (n + 1)

end

end A167334.P12953842498492637764

namespace A167334

/-- `A000079(A001222(n+1))*A166660(n+1)` -/
def P12953842498492637764.Spec : Prop :=
  ∀ n, P12953842498492637764.a n = A167334 (n + 1)

end A167334

/-! ## A167334.P6286090636533958470

`A122111(A105560(n+1))*A166660(n+1)`
-/

namespace A167334.P6286090636533958470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122111 (A105560 (n + 1)).toNat * A166660 (n + 1)

end

end A167334.P6286090636533958470

namespace A167334

/-- `A122111(A105560(n+1))*A166660(n+1)` -/
def P6286090636533958470.Spec : Prop :=
  ∀ n, P6286090636533958470.a n = A167334 (n + 1)

end A167334

/-! ## A167334.P519274979315949773

`A165831(n+1)/A165826(n+1)*A166660(n+1)`
-/

namespace A167334.P519274979315949773
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165831 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A166660 (n + 1) : ℚ)

end

end A167334.P519274979315949773

namespace A167334

/-- `A165831(n+1)/A165826(n+1)*A166660(n+1)` -/
def P519274979315949773.Spec : Prop :=
  ∀ n, P519274979315949773.a n = (A167334 (n + 1) : ℚ)

end A167334

/-! ## A167334.P1561625940961789304

`A003958(A165824(n+1))*A166660(n+1)`
-/

namespace A167334.P1561625940961789304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A165824 (n + 1)).toNat * A166660 (n + 1)

end

end A167334.P1561625940961789304

namespace A167334

/-- `A003958(A165824(n+1))*A166660(n+1)` -/
def P1561625940961789304.Spec : Prop :=
  ∀ n, P1561625940961789304.a n = A167334 (n + 1)

end A167334

/-! ## A167334.P82474136703578585

`A000005(A076734(n+1))*A166660(n+1)`
-/

namespace A167334.P82474136703578585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A076734 (n + 1)).toNat * A166660 (n + 1)

end

end A167334.P82474136703578585

namespace A167334

/-- `A000005(A076734(n+1))*A166660(n+1)` -/
def P82474136703578585.Spec : Prop :=
  ∀ n, P82474136703578585.a n = A167334 (n + 1)

end A167334

/-!
# A167335: Totally multiplicative sequence with a(p) = 2*(3p+1) = 6p+2 for prime p.

The programs for A167335, the canonical program `A167335.P18242751094276829899` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167335 has offset 1).

The definition of A167335 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166661, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167335.P18242751094276829899

`A061142(n+1)*A166661(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A167335

/-- `A061142(n+1)*A166661(n+1)` -/
def P18242751094276829899.Spec : Prop :=
  ∀ n, P18242751094276829899.a n = A167335 (n + 1)

theorem P18242751094276829899.correct : P18242751094276829899.Spec := by
  intro n
  simp only [A167335, Nat.add_sub_cancel]

end A167335

/-! ## A167335.P2608650868073891565

`2^A001222(n+1)*A166661(n+1)`
-/

namespace A167335.P2608650868073891565
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166661 (n + 1) : ℚ)

end

end A167335.P2608650868073891565

namespace A167335

/-- `2^A001222(n+1)*A166661(n+1)` -/
def P2608650868073891565.Spec : Prop :=
  ∀ n, P2608650868073891565.a n = (A167335 (n + 1) : ℚ)

end A167335

/-! ## A167335.P2468393437415957191

`abs(A165872(n+1)*A166661(n+1))`
-/

namespace A167335.P2468393437415957191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A165872 (n + 1) * A166661 (n + 1)|

end

end A167335.P2468393437415957191

namespace A167335

/-- `abs(A165872(n+1)*A166661(n+1))` -/
def P2468393437415957191.Spec : Prop :=
  ∀ n, P2468393437415957191.a n = A167335 (n + 1)

end A167335

/-! ## A167335.P100946504618607527

`sqrt(A165825(n+1))*A166661(n+1)`
-/

namespace A167335.P100946504618607527
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A166661 (n + 1) : ℝ)

end

end A167335.P100946504618607527

namespace A167335

/-- `sqrt(A165825(n+1))*A166661(n+1)` -/
def P100946504618607527.Spec : Prop :=
  ∀ n, P100946504618607527.a n = (A167335 (n + 1) : ℝ)

end A167335

/-! ## A167335.P17657281038321775054

`A000079(∑{e}[xor(2*n, -2), #]-1)*A166661(n+1)`
-/

namespace A167335.P17657281038321775054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * n : ℤ) (-2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p - 1) * A166661 (n + 1)

end

end A167335.P17657281038321775054

namespace A167335

/-- `A000079(∑{e}[xor(2*n, -2), #]-1)*A166661(n+1)` -/
def P17657281038321775054.Spec : Prop :=
  ∀ n, P17657281038321775054.a n = A167335 (n + 1)

end A167335

/-! ## A167335.P16312780701666475050

`A000079(A001222(n+1))*A166661(n+1)`
-/

namespace A167335.P16312780701666475050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A001222 (n + 1)).toNat * A166661 (n + 1)

end

end A167335.P16312780701666475050

namespace A167335

/-- `A000079(A001222(n+1))*A166661(n+1)` -/
def P16312780701666475050.Spec : Prop :=
  ∀ n, P16312780701666475050.a n = A167335 (n + 1)

end A167335

/-! ## A167335.P11585201846864149220

`A011782(A073093(n+1))*A166661(n+1)`
-/

namespace A167335.P11585201846864149220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A073093 (n + 1)).toNat * A166661 (n + 1)

end

end A167335.P11585201846864149220

namespace A167335

/-- `A011782(A073093(n+1))*A166661(n+1)` -/
def P11585201846864149220.Spec : Prop :=
  ∀ n, P11585201846864149220.a n = A167335 (n + 1)

end A167335

/-! ## A167335.P143096209501878307

`A122111(A105560(n+1))*A166661(n+1)`
-/

namespace A167335.P143096209501878307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122111 (A105560 (n + 1)).toNat * A166661 (n + 1)

end

end A167335.P143096209501878307

namespace A167335

/-- `A122111(A105560(n+1))*A166661(n+1)` -/
def P143096209501878307.Spec : Prop :=
  ∀ n, P143096209501878307.a n = A167335 (n + 1)

end A167335

/-! ## A167335.P14317554202701803341

`A001316(A156552(n+1))*A166661(n+1)`
-/

namespace A167335.P14317554202701803341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A156552 (n + 1)).toNat * A166661 (n + 1)

end

end A167335.P14317554202701803341

namespace A167335

/-- `A001316(A156552(n+1))*A166661(n+1)` -/
def P14317554202701803341.Spec : Prop :=
  ∀ n, P14317554202701803341.a n = A167335 (n + 1)

end A167335

/-!
# A167336: Totally multiplicative sequence with a(p) = 2*(4p+1) = 8p+2 for prime p.

The programs for A167336, the canonical program `A167336.P8261214320383042198` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167336 has offset 1).

The definition of A167336 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166662, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167336.P8261214320383042198

`A061142(n+1)*A166662(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A167336

/-- `A061142(n+1)*A166662(n+1)` -/
def P8261214320383042198.Spec : Prop :=
  ∀ n, P8261214320383042198.a n = A167336 (n + 1)

theorem P8261214320383042198.correct : P8261214320383042198.Spec := by
  intro n
  simp only [A167336, Nat.add_sub_cancel]

end A167336

/-! ## A167336.P16208201787720025770

`2^A001222(n+1)*A166662(n+1)`
-/

namespace A167336.P16208201787720025770
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166662 (n + 1) : ℚ)

end

end A167336.P16208201787720025770

namespace A167336

/-- `2^A001222(n+1)*A166662(n+1)` -/
def P16208201787720025770.Spec : Prop :=
  ∀ n, P16208201787720025770.a n = (A167336 (n + 1) : ℚ)

end A167336

/-! ## A167336.P14802104801154926271

`lcm(A165872(n+1), A166662(n+1))`
-/

namespace A167336.P14802104801154926271
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A165872 (n + 1)) (A166662 (n + 1))

end

end A167336.P14802104801154926271

namespace A167336

/-- `lcm(A165872(n+1), A166662(n+1))` -/
def P14802104801154926271.Spec : Prop :=
  ∀ n, (P14802104801154926271.a n : ℤ) = A167336 (n + 1)

end A167336

/-! ## A167336.P14742660784535968116

`sqrt(A165825(n+1))*A166662(n+1)`
-/

namespace A167336.P14742660784535968116
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A166662 (n + 1) : ℝ)

end

end A167336.P14742660784535968116

namespace A167336

/-- `sqrt(A165825(n+1))*A166662(n+1)` -/
def P14742660784535968116.Spec : Prop :=
  ∀ n, P14742660784535968116.a n = (A167336 (n + 1) : ℝ)

end A167336

/-! ## A167336.P3978735259824209918

`A000079(A001222(n+1))*A166662(n+1)`
-/

namespace A167336.P3978735259824209918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A001222 (n + 1)).toNat * A166662 (n + 1)

end

end A167336.P3978735259824209918

namespace A167336

/-- `A000079(A001222(n+1))*A166662(n+1)` -/
def P3978735259824209918.Spec : Prop :=
  ∀ n, P3978735259824209918.a n = A167336 (n + 1)

end A167336

/-! ## A167336.P11288682879985761804

`A011782(A073093(n+1))*A166662(n+1)`
-/

namespace A167336.P11288682879985761804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A073093 (n + 1)).toNat * A166662 (n + 1)

end

end A167336.P11288682879985761804

namespace A167336

/-- `A011782(A073093(n+1))*A166662(n+1)` -/
def P11288682879985761804.Spec : Prop :=
  ∀ n, P11288682879985761804.a n = A167336 (n + 1)

end A167336

/-! ## A167336.P15502098483055008172

`A122111(A105560(n+1))*A166662(n+1)`
-/

namespace A167336.P15502098483055008172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122111 (A105560 (n + 1)).toNat * A166662 (n + 1)

end

end A167336.P15502098483055008172

namespace A167336

/-- `A122111(A105560(n+1))*A166662(n+1)` -/
def P15502098483055008172.Spec : Prop :=
  ∀ n, P15502098483055008172.a n = A167336 (n + 1)

end A167336

/-! ## A167336.P298323773997310560

`A006519(A165827(n+1))*A166662(n+1)`
-/

namespace A167336.P298323773997310560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A165827 (n + 1)).toNat * A166662 (n + 1)

end

end A167336.P298323773997310560

namespace A167336

/-- `A006519(A165827(n+1))*A166662(n+1)` -/
def P298323773997310560.Spec : Prop :=
  ∀ n, P298323773997310560.a n = A167336 (n + 1)

end A167336

/-! ## A167336.P5469584887583527108

`A137502(A165826(n+1))*A166662(n+1)`
-/

namespace A167336.P5469584887583527108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137502 (A165826 (n + 1)).toNat * A166662 (n + 1)

end

end A167336.P5469584887583527108

namespace A167336

/-- `A137502(A165826(n+1))*A166662(n+1)` -/
def P5469584887583527108.Spec : Prop :=
  ∀ n, P5469584887583527108.a n = A167336 (n + 1)

end A167336

/-!
# A167337: Totally multiplicative sequence with a(p) = 2*(5p+1) = 10p+2 for prime p.

The programs for A167337, there is no canonical definition to state claims against.
-/

/-! ## A167337.P7168263913100307753

`A061142(n+1)*A166663(n+1)`
-/

namespace A167337.P7168263913100307753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A166663 (n + 1)

end

end A167337.P7168263913100307753

/-! ## A167337.P3078024654305247818

`2^A001222(n+1)*A166663(n+1)`
-/

namespace A167337.P3078024654305247818
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001222 (n + 1) : ℤ) * (A166663 (n + 1) : ℚ)

end

end A167337.P3078024654305247818

/-! ## A167337.P7226512561748288176

`sqrt(A165825(n+1))*A166663(n+1)`
-/

namespace A167337.P7226512561748288176
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A165825 (n + 1) : ℝ) * (A166663 (n + 1) : ℝ)

end

end A167337.P7226512561748288176

/-! ## A167337.P15839477876471370853

`A000079(A001222(n+1))*A166663(n+1)`
-/

namespace A167337.P15839477876471370853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A001222 (n + 1)).toNat * A166663 (n + 1)

end

end A167337.P15839477876471370853

/-! ## A167337.P4335331500791808080

`A165843(n+1)/A165832(n+1)*A166663(n+1)`
-/

namespace A167337.P4335331500791808080
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165843 (n + 1) : ℚ) / (A165832 (n + 1) : ℚ) * (A166663 (n + 1) : ℚ)

end

end A167337.P4335331500791808080

/-! ## A167337.P10773619302696143653

`A165865(n+1)/A165843(n+1)*A166663(n+1)`
-/

namespace A167337.P10773619302696143653
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165865 (n + 1) : ℚ) / (A165843 (n + 1) : ℚ) * (A166663 (n + 1) : ℚ)

end

end A167337.P10773619302696143653

/-! ## A167337.P13632508937300617966

`A003958(A165824(n+1))*A166663(n+1)`
-/

namespace A167337.P13632508937300617966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A165824 (n + 1)).toNat * A166663 (n + 1)

end

end A167337.P13632508937300617966

/-! ## A167337.P18088113541193973238

`A046523(A165826(n+1))*A166663(n+1)`
-/

namespace A167337.P18088113541193973238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046523 (A165826 (n + 1)).toNat * A166663 (n + 1)

end

end A167337.P18088113541193973238

/-!
# A167338: Totally multiplicative sequence with a(p) = p*(p+1) = p^2+p for prime p.

The programs for A167338, the canonical program `A167338.P16855439668138890439` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167338 has offset 1).

The definition of A167338 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003959, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167338.P16855439668138890439

`(n+1)*A003959(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167338

/-- `(n+1)*A003959(n+1)` -/
def P16855439668138890439.Spec : Prop :=
  ∀ n, P16855439668138890439.a n = A167338 (n + 1)

theorem P16855439668138890439.correct : P16855439668138890439.Spec := by
  intro n
  simp only [A167338, Nat.add_sub_cancel]

end A167338

/-! ## A167338.P6171093142329988949

`(1+n)*sqrt(A167349(1+n))`
-/

namespace A167338.P6171093142329988949
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (1 + n : ℝ) * Real.sqrt (A167349 (1 + n) : ℝ)

end

end A167338.P6171093142329988949

namespace A167338

/-- `(1+n)*sqrt(A167349(1+n))` -/
def P6171093142329988949.Spec : Prop :=
  ∀ n, P6171093142329988949.a n = (A167338 (n + 1) : ℝ)

end A167338

/-! ## A167338.P16062912978113042523

`(n+1)*∑{d}[n+1, A003968(#)]`
-/

namespace A167338.P16062912978113042523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ d ∈ Nat.divisors (f1 n), A003968 d)

end

end A167338.P16062912978113042523

namespace A167338

/-- `(n+1)*∑{d}[n+1, A003968(#)]` -/
def P16062912978113042523.Spec : Prop :=
  ∀ n, P16062912978113042523.a n = A167338 (n + 1)

end A167338

/-! ## A167338.P17141507326353895074

`(1+n)*(A348507(n+1)+n+1)`
-/

namespace A167338.P17141507326353895074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (A348507 (n + 1) + (n + 1 : ℤ))

end

end A167338.P17141507326353895074

namespace A167338

/-- `(1+n)*(A348507(n+1)+n+1)` -/
def P17141507326353895074.Spec : Prop :=
  ∀ n, P17141507326353895074.a n = A167338 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17141507326353895074.correct : P17141507326353895074.Spec := by
  sequence_tactic Tactics.unfold_references [A167338] [A167338.P17141507326353895074.a, A167338.P16855439668138890439.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A348507, A348507.P8468116905144779811.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a] {features := []}

end A167338

/-! ## A167338.P916407849165087284

`(n+1)*(A348508(n+1)+2*(n+1))`
-/

namespace A167338.P916407849165087284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A348508 (n + 1) + (2 * (n + 1) : ℤ))

end

end A167338.P916407849165087284

namespace A167338

/-- `(n+1)*(A348508(n+1)+2*(n+1))` -/
def P916407849165087284.Spec : Prop :=
  ∀ n, P916407849165087284.a n = A167338 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P916407849165087284.correct : P916407849165087284.Spec := by
  sequence_tactic Tactics.unfold_references [A167338] [A167338.P916407849165087284.a, A167338.P16855439668138890439.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A348508, A348508.P7080885370460745572.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a] {features := []}

end A167338

/-! ## A167338.P8202377756592578779

`(1+n)*∑{d}[n+1, #*A327564((n+1)/#)]`
-/

namespace A167338.P8202377756592578779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A327564 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat)

end

end A167338.P8202377756592578779

namespace A167338

/-- `(1+n)*∑{d}[n+1, #*A327564((n+1)/#)]` -/
def P8202377756592578779.Spec : Prop :=
  ∀ n, P8202377756592578779.a n = A167338 (n + 1)

end A167338

/-! ## A167338.P11808497678166461742

`A001615(n+1)*A003968(n+1)`
-/

namespace A167338.P11808497678166461742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 1) * A003968 (n + 1)

end

end A167338.P11808497678166461742

namespace A167338

/-- `A001615(n+1)*A003968(n+1)` -/
def P11808497678166461742.Spec : Prop :=
  ∀ n, P11808497678166461742.a n = A167338 (n + 1)

end A167338

/-! ## A167338.P4735003409387478348

`A061142(n+1)*A133205(n+1)`
-/

namespace A167338.P4735003409387478348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (n + 1) * A133205 (n + 1)

end

end A167338.P4735003409387478348

namespace A167338

/-- `A061142(n+1)*A133205(n+1)` -/
def P4735003409387478348.Spec : Prop :=
  ∀ n, P4735003409387478348.a n = A167338 (n + 1)

end A167338

/-! ## A167338.P17492942069736666981

`(n+1)*∏{d}[n+1, A000203(A014963(#))]`
-/

namespace A167338.P17492942069736666981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∏ d ∈ Nat.divisors (f1 n), A000203 (A014963 d).toNat)

end

end A167338.P17492942069736666981

namespace A167338

/-- `(n+1)*∏{d}[n+1, A000203(A014963(#))]` -/
def P17492942069736666981.Spec : Prop :=
  ∀ n, P17492942069736666981.a n = A167338 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17492942069736666981.correct : P17492942069736666981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167338] [A167338.P17492942069736666981.f1, A167338.P17492942069736666981.a, A167338.P16855439668138890439.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A055615, A055615.P8993130195977213181.a]

end A167338

/-! ## A167338.P5403115691789607967

`A001615(n+1)*A007947(n+1)*A327564(n+1)`
-/

namespace A167338.P5403115691789607967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 1) * A007947 (n + 1) * A327564 (n + 1)

end

end A167338.P5403115691789607967

namespace A167338

/-- `A001615(n+1)*A007947(n+1)*A327564(n+1)` -/
def P5403115691789607967.Spec : Prop :=
  ∀ n, P5403115691789607967.a n = A167338 (n + 1)

end A167338

/-! ## A167338.P10701782079413993645

`A166626(n+1)/A165826(n+1)²*A166645(n+1)`
-/

namespace A167338.P10701782079413993645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166626 (n + 1) : ℚ) / (A165826 (n + 1) ^ 2 : ℚ) * (A166645 (n + 1) : ℚ)

end

end A167338.P10701782079413993645

namespace A167338

/-- `A166626(n+1)/A165826(n+1)²*A166645(n+1)` -/
def P10701782079413993645.Spec : Prop :=
  ∀ n, P10701782079413993645.a n = (A167338 (n + 1) : ℚ)

end A167338

/-! ## A167338.P15141309359716865790

`(n+1)*A064478(A087156(n+1))`
-/

namespace A167338.P15141309359716865790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A064478 (A087156 (n + 1)).toNat

end

end A167338.P15141309359716865790

namespace A167338

/-- `(n+1)*A064478(A087156(n+1))` -/
def P15141309359716865790.Spec : Prop :=
  ∀ n, P15141309359716865790.a n = A167338 (n + 1)

end A167338

/-! ## A167338.P10195679149125157761

`A181440(2*(n+1))/2*A064478(n+1)`
-/

namespace A167338.P10195679149125157761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181440 (2 * (n + 1)) : ℚ) / 2 * (A064478 (n + 1) : ℚ)

end

end A167338.P10195679149125157761

namespace A167338

/-- `A181440(2*(n+1))/2*A064478(n+1)` -/
def P10195679149125157761.Spec : Prop :=
  ∀ n, P10195679149125157761.a n = (A167338 (n + 1) : ℚ)

end A167338

/-! ## A167338.P2943753115275226688

`(n+1)*A064553(A064988(n+1))`
-/

namespace A167338.P2943753115275226688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A064553 (A064988 (n + 1)).toNat

end

end A167338.P2943753115275226688

namespace A167338

/-- `(n+1)*A064553(A064988(n+1))` -/
def P2943753115275226688.Spec : Prop :=
  ∀ n, P2943753115275226688.a n = A167338 (n + 1)

end A167338

/-! ## A167338.P14312778685299695454

`(n+1)*A327564(A064549(n+1))`
-/

namespace A167338.P14312778685299695454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A327564 (A064549 (n + 1)).toNat

end

end A167338.P14312778685299695454

namespace A167338

/-- `(n+1)*A327564(A064549(n+1))` -/
def P14312778685299695454.Spec : Prop :=
  ∀ n, P14312778685299695454.a n = A167338 (n + 1)

end A167338

/-! ## A167338.P640909972889079176

`A166626(n+1)/A165826((n+1)²)*A166645(n+1)`
-/

namespace A167338.P640909972889079176
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166626 (n + 1) : ℚ) / (A165826 ((n + 1) ^ 2) : ℚ) * (A166645 (n + 1) : ℚ)

end

end A167338.P640909972889079176

namespace A167338

/-- `A166626(n+1)/A165826((n+1)²)*A166645(n+1)` -/
def P640909972889079176.Spec : Prop :=
  ∀ n, P640909972889079176.a n = (A167338 (n + 1) : ℚ)

end A167338

/-!
# A167339: Totally multiplicative sequence with a(p) = p*(p-2) = p^2-2p for prime p.

The programs for A167339, the canonical program `A167339.P17538192624040358396` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167339 has offset 1).

The definition of A167339 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166586, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167339.P17538192624040358396

`(n+1)*A166586(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167339

/-- `(n+1)*A166586(n+1)` -/
def P17538192624040358396.Spec : Prop :=
  ∀ n, P17538192624040358396.a n = A167339 (n + 1)

theorem P17538192624040358396.correct : P17538192624040358396.Spec := by
  intro n
  simp only [A167339, Nat.add_sub_cancel]

end A167339

/-! ## A167339.P3238927435552016576

`(1+n)*sqrt(A167354(n+1))`
-/

namespace A167339.P3238927435552016576
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (1 + n : ℝ) * Real.sqrt (A167354 (n + 1) : ℝ)

end

end A167339.P3238927435552016576

namespace A167339

/-- `(1+n)*sqrt(A167354(n+1))` -/
def P3238927435552016576.Spec : Prop :=
  ∀ n, P3238927435552016576.a n = (A167339 (n + 1) : ℝ)

end A167339

/-! ## A167339.P11127977605564147415

`A166586(n+1)*A174239(n)`
-/

namespace A167339.P11127977605564147415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166586 (n + 1) * A174239 n

end

end A167339.P11127977605564147415

namespace A167339

/-- `A166586(n+1)*A174239(n)` -/
def P11127977605564147415.Spec : Prop :=
  ∀ n, P11127977605564147415.a n = A167339 (n + 1)

end A167339

/-! ## A167339.P13092166256608204476

`A166586(n+1)*A199343(n)`
-/

namespace A167339.P13092166256608204476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166586 (n + 1) * A199343 n

end

end A167339.P13092166256608204476

namespace A167339

/-- `A166586(n+1)*A199343(n)` -/
def P13092166256608204476.Spec : Prop :=
  ∀ n, P13092166256608204476.a n = A167339 (n + 1)

end A167339

/-! ## A167339.P9069794812438626420

`A166586(n+1)*A199344(n)`
-/

namespace A167339.P9069794812438626420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166586 (n + 1) * A199344 n

end

end A167339.P9069794812438626420

namespace A167339

/-- `A166586(n+1)*A199344(n)` -/
def P9069794812438626420.Spec : Prop :=
  ∀ n, P9069794812438626420.a n = A167339 (n + 1)

end A167339

/-! ## A167339.P15739241727975793542

`A166586(n+1)*A263449(n)`
-/

namespace A167339.P15739241727975793542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166586 (n + 1) * A263449 n

end

end A167339.P15739241727975793542

namespace A167339

/-- `A166586(n+1)*A263449(n)` -/
def P15739241727975793542.Spec : Prop :=
  ∀ n, P15739241727975793542.a n = A167339 (n + 1)

end A167339

/-! ## A167339.P4936534285194819260

`A166586(n+1)*A294178(n)`
-/

namespace A167339.P4936534285194819260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166586 (n + 1) * A294178 n

end

end A167339.P4936534285194819260

namespace A167339

/-- `A166586(n+1)*A294178(n)` -/
def P4936534285194819260.Spec : Prop :=
  ∀ n, P4936534285194819260.a n = A167339 (n + 1)

end A167339

/-! ## A167339.P802945746580456989

`A166586(n+1)*A392334(n)`
-/

namespace A167339.P802945746580456989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166586 (n + 1) * A392334 n

end

end A167339.P802945746580456989

namespace A167339

/-- `A166586(n+1)*A392334(n)` -/
def P802945746580456989.Spec : Prop :=
  ∀ n, P802945746580456989.a n = A167339 (n + 1)

end A167339

/-! ## A167339.P3189148494056699009

`A166586(n+1)*A400711(n)`
-/

namespace A167339.P3189148494056699009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166586 (n + 1) * A400711 n

end

end A167339.P3189148494056699009

namespace A167339

/-- `A166586(n+1)*A400711(n)` -/
def P3189148494056699009.Spec : Prop :=
  ∀ n, P3189148494056699009.a n = A167339 (n + 1)

end A167339

/-! ## A167339.P10698387516747757386

`A167350(n+1)/A003959(n+1)*(n+1)`
-/

namespace A167339.P10698387516747757386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167350 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (n + 1 : ℚ)

end

end A167339.P10698387516747757386

namespace A167339

/-- `A167350(n+1)/A003959(n+1)*(n+1)` -/
def P10698387516747757386.Spec : Prop :=
  ∀ n, P10698387516747757386.a n = (A167339 (n + 1) : ℚ)

end A167339

/-! ## A167339.P10682695756057513620

`(n+1)/A165825(n+1)*A167296(n+1)`
-/

namespace A167339.P10682695756057513620
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A165825 (n + 1) : ℚ) * (A167296 (n + 1) : ℚ)

end

end A167339.P10682695756057513620

namespace A167339

/-- `(n+1)/A165825(n+1)*A167296(n+1)` -/
def P10682695756057513620.Spec : Prop :=
  ∀ n, P10682695756057513620.a n = (A167339 (n + 1) : ℚ)

end A167339

/-! ## A167339.P10249163099125986959

`(n+1)/A165828(n+1)*A167299(n+1)`
-/

namespace A167339.P10249163099125986959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A165828 (n + 1) : ℚ) * (A167299 (n + 1) : ℚ)

end

end A167339.P10249163099125986959

namespace A167339

/-- `(n+1)/A165828(n+1)*A167299(n+1)` -/
def P10249163099125986959.Spec : Prop :=
  ∀ n, P10249163099125986959.a n = (A167339 (n + 1) : ℚ)

end A167339

/-! ## A167339.P5539652123039039627

`(n+1)*gcd(A167294(n+1), A167297(n+1))`
-/

namespace A167339.P5539652123039039627
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Int.gcd (A167294 (n + 1)) (A167297 (n + 1))

end

end A167339.P5539652123039039627

namespace A167339

/-- `(n+1)*gcd(A167294(n+1), A167297(n+1))` -/
def P5539652123039039627.Spec : Prop :=
  ∀ n, (P5539652123039039627.a n : ℤ) = A167339 (n + 1)

end A167339

/-! ## A167339.P14829405732546685973

`(n+1)*gcd(A167296(n+1), A167299(n+1))`
-/

namespace A167339.P14829405732546685973
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Int.gcd (A167296 (n + 1)) (A167299 (n + 1))

end

end A167339.P14829405732546685973

namespace A167339

/-- `(n+1)*gcd(A167296(n+1), A167299(n+1))` -/
def P14829405732546685973.Spec : Prop :=
  ∀ n, (P14829405732546685973.a n : ℤ) = A167339 (n + 1)

end A167339

/-!
# A167340: Totally multiplicative sequence with a(p) = p*(p+2) = p^2+2p for prime p.

The programs for A167340, the canonical program `A167340.P3802847850510465819` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167340 has offset 1).

The definition of A167340 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166590, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167340.P3802847850510465819

`(n+1)*A166590(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167340

/-- `(n+1)*A166590(n+1)` -/
def P3802847850510465819.Spec : Prop :=
  ∀ n, P3802847850510465819.a n = A167340 (n + 1)

theorem P3802847850510465819.correct : P3802847850510465819.Spec := by
  intro n
  simp only [A167340, Nat.add_sub_cancel]

end A167340

/-! ## A167340.P6172710071676355446

`sqrt(A167358(1+n))*(n+1)`
-/

namespace A167340.P6172710071676355446
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167358 (1 + n) : ℝ) * (n + 1 : ℝ)

end

end A167340.P6172710071676355446

namespace A167340

/-- `sqrt(A167358(1+n))*(n+1)` -/
def P6172710071676355446.Spec : Prop :=
  ∀ n, P6172710071676355446.a n = (A167340 (n + 1) : ℝ)

end A167340

/-! ## A167340.P17117513358444037930

`(n+1)/A003958(n+1)*A167346(n+1)`
-/

namespace A167340.P17117513358444037930
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A003958 (n + 1) : ℚ) * (A167346 (n + 1) : ℚ)

end

end A167340.P17117513358444037930

namespace A167340

/-- `(n+1)/A003958(n+1)*A167346(n+1)` -/
def P17117513358444037930.Spec : Prop :=
  ∀ n, P17117513358444037930.a n = (A167340 (n + 1) : ℚ)

end A167340

/-! ## A167340.P12020508705737560144

`(n+1)*A167351(n+1)/A003959(n+1)`
-/

namespace A167340.P12020508705737560144
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A167351 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ))

end

end A167340.P12020508705737560144

namespace A167340

/-- `(n+1)*A167351(n+1)/A003959(n+1)` -/
def P12020508705737560144.Spec : Prop :=
  ∀ n, P12020508705737560144.a n = (A167340 (n + 1) : ℚ)

end A167340

/-! ## A167340.P15991510514496007663

`(n+1)/A165825(n+1)*A167305(n+1)`
-/

namespace A167340.P15991510514496007663
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A165825 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167340.P15991510514496007663

namespace A167340

/-- `(n+1)/A165825(n+1)*A167305(n+1)` -/
def P15991510514496007663.Spec : Prop :=
  ∀ n, P15991510514496007663.a n = (A167340 (n + 1) : ℚ)

end A167340

/-! ## A167340.P16541782132709323371

`(n+1)*A167308(n+1)/A165828(n+1)`
-/

namespace A167340.P16541782132709323371
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A167308 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ))

end

end A167340.P16541782132709323371

namespace A167340

/-- `(n+1)*A167308(n+1)/A165828(n+1)` -/
def P16541782132709323371.Spec : Prop :=
  ∀ n, P16541782132709323371.a n = (A167340 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16541782132709323371.correct : P16541782132709323371.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167340] [A167340.P16541782132709323371.a, A167340.P3802847850510465819.a] [A165828, A165828.P4152720861513737696.a, A166590, A166590.P9721562619516484489.a, A167308, A167308.P11709965440896012958.a, A000420, A000420.P3695589171832359676.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167340

/-!
# A167341: Totally multiplicative sequence with a(p) = p*(p-3) = p^2-3p for prime p.

The programs for A167341, the canonical program `A167341.P9615713007832461623` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167341 has offset 1).

The definition of A167341 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166589, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167341.P9615713007832461623

`(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167341

/-- `(n+1)*A166589(n+1)` -/
def P9615713007832461623.Spec : Prop :=
  ∀ n, P9615713007832461623.a n = A167341 (n + 1)

theorem P9615713007832461623.correct : P9615713007832461623.Spec := by
  intro n
  simp only [A167341, Nat.add_sub_cancel]

end A167341

/-! ## A167341.P1177313872617383258

`A166589(n+1)*A222257(n)`
-/

namespace A167341.P1177313872617383258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166589 (n + 1) * A222257 n

end

end A167341.P1177313872617383258

namespace A167341

/-- `A166589(n+1)*A222257(n)` -/
def P1177313872617383258.Spec : Prop :=
  ∀ n, P1177313872617383258.a n = A167341 (n + 1)

end A167341

/-! ## A167341.P942483086101611641

`(n+1)*∏{d}[1+n, A007432(A014963(#))]`
-/

namespace A167341.P942483086101611641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∏ d ∈ Nat.divisors (f1 n), A007432 (A014963 d).toNat)

end

end A167341.P942483086101611641

namespace A167341

/-- `(n+1)*∏{d}[1+n, A007432(A014963(#))]` -/
def P942483086101611641.Spec : Prop :=
  ∀ n, P942483086101611641.a n = A167341 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P942483086101611641.correct : P942483086101611641.Spec := by
  sequence_tactic Tactics.offset_window_closers [A167341] [A167341.P942483086101611641.f1, A167341.P942483086101611641.a, A167341.P9615713007832461623.a] []

end A167341

/-! ## A167341.P7252754292762619601

`(n+1)*A167347(n+1)/A003958(n+1)`
-/

namespace A167341.P7252754292762619601
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A167347 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ))

end

end A167341.P7252754292762619601

namespace A167341

/-- `(n+1)*A167347(n+1)/A003958(n+1)` -/
def P7252754292762619601.Spec : Prop :=
  ∀ n, P7252754292762619601.a n = (A167341 (n + 1) : ℚ)

end A167341

/-! ## A167341.P6252768937161606441

`(n+1)/A165826(n+1)*A167315(n+1)`
-/

namespace A167341.P6252768937161606441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A165826 (n + 1) : ℚ) * (A167315 (n + 1) : ℚ)

end

end A167341.P6252768937161606441

namespace A167341

/-- `(n+1)/A165826(n+1)*A167315(n+1)` -/
def P6252768937161606441.Spec : Prop :=
  ∀ n, P6252768937161606441.a n = (A167341 (n + 1) : ℚ)

end A167341

/-! ## A167341.P6149879943636271184

`(n+1)/A165827(n+1)*A167316(n+1)`
-/

namespace A167341.P6149879943636271184
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A165827 (n + 1) : ℚ) * (A167316 (n + 1) : ℚ)

end

end A167341.P6149879943636271184

namespace A167341

/-- `(n+1)/A165827(n+1)*A167316(n+1)` -/
def P6149879943636271184.Spec : Prop :=
  ∀ n, P6149879943636271184.a n = (A167341 (n + 1) : ℚ)

end A167341

/-! ## A167341.P5660310302374708839

`(n+1)/A165828(n+1)*A167317(n+1)`
-/

namespace A167341.P5660310302374708839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A165828 (n + 1) : ℚ) * (A167317 (n + 1) : ℚ)

end

end A167341.P5660310302374708839

namespace A167341

/-- `(n+1)/A165828(n+1)*A167317(n+1)` -/
def P5660310302374708839.Spec : Prop :=
  ∀ n, P5660310302374708839.a n = (A167341 (n + 1) : ℚ)

end A167341

/-! ## A167341.P5234051357873485148

`(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167341.P5234051357873485148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167341.P5234051357873485148

namespace A167341

/-- `(n+1)/A166590(n+1)*A167359(n+1)` -/
def P5234051357873485148.Spec : Prop :=
  ∀ n, P5234051357873485148.a n = (A167341 (n + 1) : ℚ)

end A167341

/-!
# A167342: Totally multiplicative sequence with a(p) = p*(p+3) = p^2+3p for prime p.

The programs for A167342, there is no canonical definition to state claims against.
-/

/-! ## A167342.P2233661780515150250

`(n+1)*A166591(n+1)`
-/

namespace A167342.P2233661780515150250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A166591 (n + 1)

end

end A167342.P2233661780515150250

/-! ## A167342.P4595664747800689138

`(1+n)*sqrt(A167363(n+1))`
-/

namespace A167342.P4595664747800689138
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (1 + n : ℝ) * Real.sqrt (A167363 (n + 1) : ℝ)

end

end A167342.P4595664747800689138

/-! ## A167342.P10030079911151724553

`(1+n)*root(A167363(C(1+n, n)), 2)`
-/

namespace A167342.P10030079911151724553
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (1 + n : ℝ) * (A167363 (Nat.choose (1 + n) n) : ℝ) ^ (1 / (2 : ℝ))

end

end A167342.P10030079911151724553

/-! ## A167342.P9513214004730719066

`(1+n)*A109624(1+n)/A003958(n+1)`
-/

namespace A167342.P9513214004730719066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) * ((A109624 (1 + n) : ℚ) / (A003958 (n + 1) : ℚ))

end

end A167342.P9513214004730719066

/-! ## A167342.P16747699666623927358

`(n+1)*A167353(n+1)/A003959(n+1)`
-/

namespace A167342.P16747699666623927358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A167353 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ))

end

end A167342.P16747699666623927358

/-! ## A167342.P1647191907186813889

`(n+1)*A167321(n+1)/A061142(n+1)`
-/

namespace A167342.P1647191907186813889
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A167321 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ))

end

end A167342.P1647191907186813889

/-! ## A167342.P871630878977317041

`(n+1)*A167323(n+1)/A165825(n+1)`
-/

namespace A167342.P871630878977317041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A167323 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ))

end

end A167342.P871630878977317041

/-! ## A167342.P1741513086390419165

`(n+1)*gcd(A167321(n+1), A167322(n+1))`
-/

namespace A167342.P1741513086390419165
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Int.gcd (A167321 (n + 1)) (A167322 (n + 1))

end

end A167342.P1741513086390419165

/-! ## A167342.P17993401211572490696

`(n+1)*gcd(A167323(n+1), A167324(n+1))`
-/

namespace A167342.P17993401211572490696
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Int.gcd (A167323 (n + 1)) (A167324 (n + 1))

end

end A167342.P17993401211572490696

/-! ## A167342.P17615858978804516273

`(n+1)*gcd(A167326(n+1), A167327(n+1))`
-/

namespace A167342.P17615858978804516273
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Int.gcd (A167326 (n + 1)) (A167327 (n + 1))

end

end A167342.P17615858978804516273

/-!
# A167343: Totally multiplicative sequence with a(p) = (p-1)^2 = p^2-2p+1 for prime p.

The programs for A167343, the canonical program `A167343.P6110866401223025561` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167343 has offset 1).

The definition of A167343 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003958, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167343.P6110866401223025561

`A003958(n+1)²`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A167343

/-- `A003958(n+1)²` -/
def P6110866401223025561.Spec : Prop :=
  ∀ n, P6110866401223025561.a n = A167343 (n + 1)

theorem P6110866401223025561.correct : P6110866401223025561.Spec := by
  intro n
  simp only [A167343, Nat.add_sub_cancel]

end A167343

/-! ## A167343.P9716280427669852068

`A125131(1+n)²`
-/

namespace A167343.P9716280427669852068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125131 (1 + n) ^ 2

end

end A167343.P9716280427669852068

namespace A167343

/-- `A125131(1+n)²` -/
def P9716280427669852068.Spec : Prop :=
  ∀ n, P9716280427669852068.a n = A167343 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9716280427669852068.correct : P9716280427669852068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167343] [A167343.P9716280427669852068.a, A167343.P6110866401223025561.a] [A003958, A003958.P196685604458257440.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A120007, A120007.P17212889191585270917.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a, A000027, A000027.P10331202704469894836.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A167343

/-! ## A167343.P16893173090011847701

`A003958(1+n)^2`
-/

namespace A167343.P16893173090011847701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (1 + n) ^ 2

end

end A167343.P16893173090011847701

namespace A167343

/-- `A003958(1+n)^2` -/
def P16893173090011847701.Spec : Prop :=
  ∀ n, P16893173090011847701.a n = A167343 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P16893173090011847701.correct : P16893173090011847701.Spec := by
  sequence_tactic Tactics.unfold_ring [A167343] [A167343.P16893173090011847701.a, A167343.P6110866401223025561.a] []

end A167343

/-! ## A167343.P7562843095024593155

`A125131(n+1)^2`
-/

namespace A167343.P7562843095024593155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125131 (n + 1) ^ 2

end

end A167343.P7562843095024593155

namespace A167343

/-- `A125131(n+1)^2` -/
def P7562843095024593155.Spec : Prop :=
  ∀ n, P7562843095024593155.a n = A167343 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7562843095024593155.correct : P7562843095024593155.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167343] [A167343.P7562843095024593155.a, A167343.P6110866401223025561.a] [A003958, A003958.P196685604458257440.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A120007, A120007.P17212889191585270917.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a, A000027, A000027.P10331202704469894836.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A167343

/-! ## A167343.P10747739745273504467

`∑{d}[n+1, A003966(#)]²`
-/

namespace A167343.P10747739745273504467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), A003966 d) ^ 2

end

end A167343.P10747739745273504467

namespace A167343

/-- `∑{d}[n+1, A003966(#)]²` -/
def P10747739745273504467.Spec : Prop :=
  ∀ n, P10747739745273504467.a n = A167343 (n + 1)

end A167343

/-! ## A167343.P4658038087178128119

`∑{d}[n+1, A325126(#)]²`
-/

namespace A167343.P4658038087178128119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), A325126 d) ^ 2

end

end A167343.P4658038087178128119

namespace A167343

/-- `∑{d}[n+1, A325126(#)]²` -/
def P4658038087178128119.Spec : Prop :=
  ∀ n, P4658038087178128119.a n = A167343 (n + 1)

end A167343

/-! ## A167343.P14425395326379787775

`(1-A322582(n+1)+n)²`
-/

namespace A167343.P14425395326379787775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A322582 (n + 1) + (n : ℤ)) ^ 2

end

end A167343.P14425395326379787775

namespace A167343

/-- `(1-A322582(n+1)+n)²` -/
def P14425395326379787775.Spec : Prop :=
  ∀ n, P14425395326379787775.a n = A167343 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14425395326379787775.correct : P14425395326379787775.Spec := by
  sequence_tactic Tactics.unfold_references [A167343] [A167343.P14425395326379787775.a, A167343.P6110866401223025561.a] [A003958, A003958.P196685604458257440.a, A322582, A322582.P8560399753878851377.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A120007, A120007.P17212889191585270917.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a] {features := []}

end A167343

/-! ## A167343.P3614679684064590511

`(A079579(n+1)/(n+1))²`
-/

namespace A167343.P3614679684064590511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A079579 (n + 1) : ℚ) / (n + 1 : ℚ)) ^ 2

end

end A167343.P3614679684064590511

namespace A167343

/-- `(A079579(n+1)/(n+1))²` -/
def P3614679684064590511.Spec : Prop :=
  ∀ n, P3614679684064590511.a n = (A167343 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P3614679684064590511.correct : P3614679684064590511.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A167343] [A167343.P3614679684064590511.a, A167343.P6110866401223025561.a] [A003958, A003958.P196685604458257440.a, A079579, A079579.P7960359697621555488.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A120007, A120007.P17212889191585270917.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a]

end A167343

/-! ## A167343.P11784674070690764798

`∏{d}[n+1, A000010(A014963(#))²]`
-/

namespace A167343.P11784674070690764798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A000010 (A014963 d).toNat ^ 2

end

end A167343.P11784674070690764798

namespace A167343

/-- `∏{d}[n+1, A000010(A014963(#))²]` -/
def P11784674070690764798.Spec : Prop :=
  ∀ n, P11784674070690764798.a n = A167343 (n + 1)

end A167343

/-! ## A167343.P4867811110958854181

`A000290(1-A322582(n+1)+n)`
-/

namespace A167343.P4867811110958854181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (1 - A322582 (n + 1) + (n : ℤ)).toNat

end

end A167343.P4867811110958854181

namespace A167343

/-- `A000290(1-A322582(n+1)+n)` -/
def P4867811110958854181.Spec : Prop :=
  ∀ n, P4867811110958854181.a n = A167343 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4867811110958854181.correct : P4867811110958854181.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167343] [A167343.P4867811110958854181.a, A167343.P6110866401223025561.a] [A000290, A000290.P12206242496348924484.a, A003958, A003958.P196685604458257440.a, A322582, A322582.P8560399753878851377.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A120007, A120007.P17212889191585270917.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a]

end A167343

/-! ## A167343.P8626539072153387205

`A326297(n+1)*A351434(n+1)`
-/

namespace A167343.P8626539072153387205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326297 (n + 1) * A351434 (n + 1)

end

end A167343.P8626539072153387205

namespace A167343

/-- `A326297(n+1)*A351434(n+1)` -/
def P8626539072153387205.Spec : Prop :=
  ∀ n, P8626539072153387205.a n = A167343 (n + 1)

end A167343

/-! ## A167343.P14729228344143794741

`(A324044(n+1)+A033879(n+1))²`
-/

namespace A167343.P14729228344143794741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A324044 (n + 1) + A033879 (n + 1)) ^ 2

end

end A167343.P14729228344143794741

namespace A167343

/-- `(A324044(n+1)+A033879(n+1))²` -/
def P14729228344143794741.Spec : Prop :=
  ∀ n, P14729228344143794741.a n = A167343 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14729228344143794741.correct : P14729228344143794741.Spec := by
  sequence_tactic Tactics.unfold_references [A167343] [A167343.P14729228344143794741.a, A167343.P6110866401223025561.a] [A003958, A003958.P196685604458257440.a, A033879, A033879.P5965131822542929609.a, A324044, A324044.P16013423005150912487.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A120007, A120007.P17212889191585270917.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a] {features := []}

end A167343

/-! ## A167343.P2533335969793484935

`(A168065(n+1)-A168066(n+1))²`
-/

namespace A167343.P2533335969793484935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A168065 (n + 1) - A168066 (n + 1)) ^ 2

end

end A167343.P2533335969793484935

namespace A167343

/-- `(A168065(n+1)-A168066(n+1))²` -/
def P2533335969793484935.Spec : Prop :=
  ∀ n, P2533335969793484935.a n = A167343 (n + 1)

end A167343

/-! ## A167343.P5803840189744375367

`(A033880(n+1)-A324044(n+1))²`
-/

namespace A167343.P5803840189744375367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A033880 (n + 1) - A324044 (n + 1)) ^ 2

end

end A167343.P5803840189744375367

namespace A167343

/-- `(A033880(n+1)-A324044(n+1))²` -/
def P5803840189744375367.Spec : Prop :=
  ∀ n, P5803840189744375367.a n = A167343 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5803840189744375367.correct : P5803840189744375367.Spec := by
  sequence_tactic Tactics.unfold_references [A167343] [A167343.P5803840189744375367.a, A167343.P6110866401223025561.a] [A003958, A003958.P196685604458257440.a, A033880, A033880.P6005875780263802708.a, A324044, A324044.P16013423005150912487.a, A001065, A001065.P4097147489331274860.a, A033879, A033879.P5965131822542929609.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A120007, A120007.P17212889191585270917.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a] {features := []}

end A167343

/-! ## A167343.P5858643573257956740

`(A097945(n+1)-A322581(n+1))²`
-/

namespace A167343.P5858643573257956740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A097945 (n + 1) - A322581 (n + 1)) ^ 2

end

end A167343.P5858643573257956740

namespace A167343

/-- `(A097945(n+1)-A322581(n+1))²` -/
def P5858643573257956740.Spec : Prop :=
  ∀ n, P5858643573257956740.a n = A167343 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5858643573257956740.correct : P5858643573257956740.Spec := by
  sequence_tactic Tactics.unfold_references [A167343] [A167343.P5858643573257956740.a, A167343.P6110866401223025561.a] [A003958, A003958.P196685604458257440.a, A097945, A097945.P17891307065150780827.a, A322581, A322581.P15493543185383869202.a, A000010, A000010.P4673923239450215316.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A003557, A003557.P6364735403900941810.a, A120007, A120007.P17212889191585270917.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a] {features := []}

end A167343

/-! ## A167343.P7248507282154672476

`(A351442(n+1)-A351445(n+1))²`
-/

namespace A167343.P7248507282154672476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A351442 (n + 1) - A351445 (n + 1)) ^ 2

end

end A167343.P7248507282154672476

namespace A167343

/-- `(A351442(n+1)-A351445(n+1))²` -/
def P7248507282154672476.Spec : Prop :=
  ∀ n, P7248507282154672476.a n = A167343 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7248507282154672476.correct : P7248507282154672476.Spec := by
  sequence_tactic Tactics.unfold_references [A167343] [A167343.P7248507282154672476.a, A167343.P6110866401223025561.a] [A003958, A003958.P196685604458257440.a, A351442, A351442.P14048376927472810043.a, A351445, A351445.P15142338061005417043.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A120007, A120007.P17212889191585270917.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a] {features := []}

end A167343

/-! ## A167343.P15533277757572347710

`(A023900(n+1)*A326297(n+1))²`
-/

namespace A167343.P15533277757572347710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A023900 (n + 1) * A326297 (n + 1)) ^ 2

end

end A167343.P15533277757572347710

namespace A167343

/-- `(A023900(n+1)*A326297(n+1))²` -/
def P15533277757572347710.Spec : Prop :=
  ∀ n, P15533277757572347710.a n = A167343 (n + 1)

end A167343

/-! ## A167343.P15736398090213058182

`(A173557(n+1)*A326297(n+1))²`
-/

namespace A167343.P15736398090213058182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A173557 (n + 1) * A326297 (n + 1)) ^ 2

end

end A167343.P15736398090213058182

namespace A167343

/-- `(A173557(n+1)*A326297(n+1))²` -/
def P15736398090213058182.Spec : Prop :=
  ∀ n, P15736398090213058182.a n = A167343 (n + 1)

end A167343

/-! ## A167343.P17063393533137458471

`(A167344(n+1)/A003959(n+1))²`
-/

namespace A167343.P17063393533137458471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167344 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ)) ^ 2

end

end A167343.P17063393533137458471

namespace A167343

/-- `(A167344(n+1)/A003959(n+1))²` -/
def P17063393533137458471.Spec : Prop :=
  ∀ n, P17063393533137458471.a n = (A167343 (n + 1) : ℚ)

end A167343

/-! ## A167343.P7208624508120024960

`(A166632(n+1)/A061142(n+1))²`
-/

namespace A167343.P7208624508120024960
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A166632 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)) ^ 2

end

end A167343.P7208624508120024960

namespace A167343

/-- `(A166632(n+1)/A061142(n+1))²` -/
def P7208624508120024960.Spec : Prop :=
  ∀ n, P7208624508120024960.a n = (A167343 (n + 1) : ℚ)

end A167343

/-!
# A167344: Totally multiplicative sequence with a(p) = (p-1)*(p+1) = p^2-1 for prime p.

The programs for A167344, the canonical program `A167344.P17306748435152124065` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167344 has offset 1).

The definition of A167344 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003958, A003959, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167344.P17306748435152124065

`A003958(n+1)*A003959(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167344

/-- `A003958(n+1)*A003959(n+1)` -/
def P17306748435152124065.Spec : Prop :=
  ∀ n, P17306748435152124065.a n = A167344 (n + 1)

theorem P17306748435152124065.correct : P17306748435152124065.Spec := by
  intro n
  simp only [A167344, Nat.add_sub_cancel]

end A167344

/-! ## A167344.P6025819131245228148

`A340323(n+1)*A340368(n+1)`
-/

namespace A167344.P6025819131245228148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340323 (n + 1) * A340368 (n + 1)

end

end A167344.P6025819131245228148

namespace A167344

/-- `A340323(n+1)*A340368(n+1)` -/
def P6025819131245228148.Spec : Prop :=
  ∀ n, P6025819131245228148.a n = A167344 (n + 1)

end A167344

/-! ## A167344.P8003258775190405880

`abs(A125131(n+1))*A003959(n+1)`
-/

namespace A167344.P8003258775190405880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A125131 (n + 1)| * A003959 (n + 1)

end

end A167344.P8003258775190405880

namespace A167344

/-- `abs(A125131(n+1))*A003959(n+1)` -/
def P8003258775190405880.Spec : Prop :=
  ∀ n, P8003258775190405880.a n = A167344 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8003258775190405880.correct : P8003258775190405880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167344] [A167344.P8003258775190405880.a, A167344.P17306748435152124065.a] [A003958, A003958.P196685604458257440.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A120007, A120007.P17212889191585270917.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A000027, A000027.P10331202704469894836.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A080304, A080304.P9910366703239988167.a]

end A167344

/-! ## A167344.P18124098005978792967

`sqrt(A167349(n+1))*A003958(n+1)`
-/

namespace A167344.P18124098005978792967
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167349 (n + 1) : ℝ) * (A003958 (n + 1) : ℝ)

end

end A167344.P18124098005978792967

namespace A167344

/-- `sqrt(A167349(n+1))*A003958(n+1)` -/
def P18124098005978792967.Spec : Prop :=
  ∀ n, P18124098005978792967.a n = (A167344 (n + 1) : ℝ)

end A167344

/-! ## A167344.P13073700836253410374

`sqrt(A167343(n+1)*A167349(n+1))`
-/

namespace A167344.P13073700836253410374
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167343 (n + 1) * A167349 (n + 1) : ℝ)

end

end A167344.P13073700836253410374

namespace A167344

/-- `sqrt(A167343(n+1)*A167349(n+1))` -/
def P13073700836253410374.Spec : Prop :=
  ∀ n, P13073700836253410374.a n = (A167344 (n + 1) : ℝ)

end A167344

/-! ## A167344.P5188454623208696323

`A168065(n+1)²-A168066(n+1)²`
-/

namespace A167344.P5188454623208696323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168065 (n + 1) ^ 2 - A168066 (n + 1) ^ 2

end

end A167344.P5188454623208696323

namespace A167344

/-- `A168065(n+1)²-A168066(n+1)²` -/
def P5188454623208696323.Spec : Prop :=
  ∀ n, P5188454623208696323.a n = A167344 (n + 1)

end A167344

/-! ## A167344.P7721461821039177475

`(A168066(n+1)+A168065(n+1))*A003958(n+1)`
-/

namespace A167344.P7721461821039177475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A168066 (n + 1) + A168065 (n + 1)) * A003958 (n + 1)

end

end A167344.P7721461821039177475

namespace A167344

/-- `(A168066(n+1)+A168065(n+1))*A003958(n+1)` -/
def P7721461821039177475.Spec : Prop :=
  ∀ n, P7721461821039177475.a n = A167344 (n + 1)

end A167344

/-! ## A167344.P17246339250019717359

`(A168065(n+1)-A168066(n+1))*A003959(n+1)`
-/

namespace A167344.P17246339250019717359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A168065 (n + 1) - A168066 (n + 1)) * A003959 (n + 1)

end

end A167344.P17246339250019717359

namespace A167344

/-- `(A168065(n+1)-A168066(n+1))*A003959(n+1)` -/
def P17246339250019717359.Spec : Prop :=
  ∀ n, P17246339250019717359.a n = A167344 (n + 1)

end A167344

/-! ## A167344.P4348813435852526878

`(A348975(n+1)-A168036(n+1))*A003959(n+1)`
-/

namespace A167344.P4348813435852526878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348975 (n + 1) - A168036 (n + 1)) * A003959 (n + 1)

end

end A167344.P4348813435852526878

namespace A167344

/-- `(A348975(n+1)-A168036(n+1))*A003959(n+1)` -/
def P4348813435852526878.Spec : Prop :=
  ∀ n, P4348813435852526878.a n = A167344 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4348813435852526878.correct : P4348813435852526878.Spec := by
  sequence_tactic Tactics.unfold_references [A167344] [A167344.P4348813435852526878.a, A167344.P17306748435152124065.a] [A003958, A003958.P196685604458257440.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A168036, A168036.P2098310487666722677.a, A348975, A348975.P14334171170777144493.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A080304, A080304.P9910366703239988167.a] {features := []}

end A167344

/-! ## A167344.P6649086134665141597

`(A351442(n+1)-A351445(n+1))*A003959(n+1)`
-/

namespace A167344.P6649086134665141597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A351442 (n + 1) - A351445 (n + 1)) * A003959 (n + 1)

end

end A167344.P6649086134665141597

namespace A167344

/-- `(A351442(n+1)-A351445(n+1))*A003959(n+1)` -/
def P6649086134665141597.Spec : Prop :=
  ∀ n, P6649086134665141597.a n = A167344 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6649086134665141597.correct : P6649086134665141597.Spec := by
  sequence_tactic Tactics.unfold_references [A167344] [A167344.P6649086134665141597.a, A167344.P17306748435152124065.a] [A003958, A003958.P196685604458257440.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A351442, A351442.P14048376927472810043.a, A351445, A351445.P15142338061005417043.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a, A080304, A080304.P9910366703239988167.a] {features := []}

end A167344

/-! ## A167344.P15641003647892025697

`A003959(n+1)*A008836(n+1)*A125131(n+1)`
-/

namespace A167344.P15641003647892025697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (n + 1) * A008836 (n + 1) * A125131 (n + 1)

end

end A167344.P15641003647892025697

namespace A167344

/-- `A003959(n+1)*A008836(n+1)*A125131(n+1)` -/
def P15641003647892025697.Spec : Prop :=
  ∀ n, P15641003647892025697.a n = A167344 (n + 1)

end A167344

/-! ## A167344.P2185460429739577261

`A048250(n+1)*A326297(n+1)*A340368(n+1)`
-/

namespace A167344.P2185460429739577261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048250 (n + 1) * A326297 (n + 1) * A340368 (n + 1)

end

end A167344.P2185460429739577261

namespace A167344

/-- `A048250(n+1)*A326297(n+1)*A340368(n+1)` -/
def P2185460429739577261.Spec : Prop :=
  ∀ n, P2185460429739577261.a n = A167344 (n + 1)

end A167344

/-! ## A167344.P14293219353957011785

`A173557(n+1)*A327564(n+1)*A340323(n+1)`
-/

namespace A167344.P14293219353957011785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173557 (n + 1) * A327564 (n + 1) * A340323 (n + 1)

end

end A167344.P14293219353957011785

namespace A167344

/-- `A173557(n+1)*A327564(n+1)*A340323(n+1)` -/
def P14293219353957011785.Spec : Prop :=
  ∀ n, P14293219353957011785.a n = A167344 (n + 1)

end A167344

/-! ## A167344.P7496551459160704189

`A003959(n+1)/A061142(n+1)*A166632(n+1)`
-/

namespace A167344.P7496551459160704189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A166632 (n + 1) : ℚ)

end

end A167344.P7496551459160704189

namespace A167344

/-- `A003959(n+1)/A061142(n+1)*A166632(n+1)` -/
def P7496551459160704189.Spec : Prop :=
  ∀ n, P7496551459160704189.a n = (A167344 (n + 1) : ℚ)

end A167344

/-! ## A167344.P14558519478905398691

`A003958(n+1)/A061142(n+1)*A166642(n+1)`
-/

namespace A167344.P14558519478905398691
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A166642 (n + 1) : ℚ)

end

end A167344.P14558519478905398691

namespace A167344

/-- `A003958(n+1)/A061142(n+1)*A166642(n+1)` -/
def P14558519478905398691.Spec : Prop :=
  ∀ n, P14558519478905398691.a n = (A167344 (n + 1) : ℚ)

end A167344

/-! ## A167344.P92885739541386815

`A003959(n+1)/A165824(n+1)*A166633(n+1)`
-/

namespace A167344.P92885739541386815
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A166633 (n + 1) : ℚ)

end

end A167344.P92885739541386815

namespace A167344

/-- `A003959(n+1)/A165824(n+1)*A166633(n+1)` -/
def P92885739541386815.Spec : Prop :=
  ∀ n, P92885739541386815.a n = (A167344 (n + 1) : ℚ)

end A167344

/-! ## A167344.P15708717805766976389

`A003959(n+1)/A165825(n+1)*A166634(n+1)`
-/

namespace A167344.P15708717805766976389
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A166634 (n + 1) : ℚ)

end

end A167344.P15708717805766976389

namespace A167344

/-- `A003959(n+1)/A165825(n+1)*A166634(n+1)` -/
def P15708717805766976389.Spec : Prop :=
  ∀ n, P15708717805766976389.a n = (A167344 (n + 1) : ℚ)

end A167344

/-! ## A167344.P2983002508850253718

`A003959(n+1)/A165827(n+1)*A166636(n+1)`
-/

namespace A167344.P2983002508850253718
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A166636 (n + 1) : ℚ)

end

end A167344.P2983002508850253718

namespace A167344

/-- `A003959(n+1)/A165827(n+1)*A166636(n+1)` -/
def P2983002508850253718.Spec : Prop :=
  ∀ n, P2983002508850253718.a n = (A167344 (n + 1) : ℚ)

end A167344

/-! ## A167344.P3813344842237489839

`A003959(n+1)*A166637(n+1)/A165828(n+1)`
-/

namespace A167344.P3813344842237489839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) * A166637 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ)

end

end A167344.P3813344842237489839

namespace A167344

/-- `A003959(n+1)*A166637(n+1)/A165828(n+1)` -/
def P3813344842237489839.Spec : Prop :=
  ∀ n, P3813344842237489839.a n = (A167344 (n + 1) : ℚ)

end A167344

/-! ## A167344.P5169244788184809003

`A003958(n+1)/A165824(n+1)*A166643(n+1)`
-/

namespace A167344.P5169244788184809003
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A166643 (n + 1) : ℚ)

end

end A167344.P5169244788184809003

namespace A167344

/-- `A003958(n+1)/A165824(n+1)*A166643(n+1)` -/
def P5169244788184809003.Spec : Prop :=
  ∀ n, P5169244788184809003.a n = (A167344 (n + 1) : ℚ)

end A167344

/-!
# A167345: Totally multiplicative sequence with a(p) = (p-1)*(p-2) = p^2-3p+2 for prime p.

The programs for A167345, the canonical program `A167345.P13116550520045673211` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167345 has offset 1).

The definition of A167345 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003958, A166586, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167345.P13116550520045673211

`A003958(n+1)*A166586(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167345

/-- `A003958(n+1)*A166586(n+1)` -/
def P13116550520045673211.Spec : Prop :=
  ∀ n, P13116550520045673211.a n = A167345 (n + 1)

theorem P13116550520045673211.correct : P13116550520045673211.Spec := by
  intro n
  simp only [A167345, Nat.add_sub_cancel]

end A167345

/-! ## A167345.P5589471158338476803

`A166586(n+1)*A333787(n+1)`
-/

namespace A167345.P5589471158338476803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166586 (n + 1) * A333787 (n + 1)

end

end A167345.P5589471158338476803

namespace A167345

/-- `A166586(n+1)*A333787(n+1)` -/
def P5589471158338476803.Spec : Prop :=
  ∀ n, P5589471158338476803.a n = A167345 (n + 1)

end A167345

/-! ## A167345.P14593877625570983574

`abs(A125131(n+1)*A166586(n+1))`
-/

namespace A167345.P14593877625570983574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A125131 (n + 1) * A166586 (n + 1)|

end

end A167345.P14593877625570983574

namespace A167345

/-- `abs(A125131(n+1)*A166586(n+1))` -/
def P14593877625570983574.Spec : Prop :=
  ∀ n, P14593877625570983574.a n = A167345 (n + 1)

end A167345

/-! ## A167345.P8856307422925364999

`(A168065(n+1)-A168066(n+1))*A166586(n+1)`
-/

namespace A167345.P8856307422925364999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A168065 (n + 1) - A168066 (n + 1)) * A166586 (n + 1)

end

end A167345.P8856307422925364999

namespace A167345

/-- `(A168065(n+1)-A168066(n+1))*A166586(n+1)` -/
def P8856307422925364999.Spec : Prop :=
  ∀ n, P8856307422925364999.a n = A167345 (n + 1)

end A167345

/-! ## A167345.P2757430879113548547

`A003958(n+1)/A003959(n+1)*A167350(n+1)`
-/

namespace A167345.P2757430879113548547
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167350 (n + 1) : ℚ)

end

end A167345.P2757430879113548547

namespace A167345

/-- `A003958(n+1)/A003959(n+1)*A167350(n+1)` -/
def P2757430879113548547.Spec : Prop :=
  ∀ n, P2757430879113548547.a n = (A167345 (n + 1) : ℚ)

end A167345

/-! ## A167345.P18345780712801066981

`A003958(n+1)/A165826(n+1)*A167297(n+1)`
-/

namespace A167345.P18345780712801066981
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167297 (n + 1) : ℚ)

end

end A167345.P18345780712801066981

namespace A167345

/-- `A003958(n+1)/A165826(n+1)*A167297(n+1)` -/
def P18345780712801066981.Spec : Prop :=
  ∀ n, P18345780712801066981.a n = (A167345 (n + 1) : ℚ)

end A167345

/-! ## A167345.P12245264121283433539

`A003958(n+1)/A165827(n+1)*A167298(n+1)`
-/

namespace A167345.P12245264121283433539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A167298 (n + 1) : ℚ)

end

end A167345.P12245264121283433539

namespace A167345

/-- `A003958(n+1)/A165827(n+1)*A167298(n+1)` -/
def P12245264121283433539.Spec : Prop :=
  ∀ n, P12245264121283433539.a n = (A167345 (n + 1) : ℚ)

end A167345

/-! ## A167345.P6264426357607791639

`A003958(n+1)²/A166635(n+1)*A167297(n+1)`
-/

namespace A167345.P6264426357607791639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) ^ 2 : ℚ) / (A166635 (n + 1) : ℚ) * (A167297 (n + 1) : ℚ)

end

end A167345.P6264426357607791639

namespace A167345

/-- `A003958(n+1)²/A166635(n+1)*A167297(n+1)` -/
def P6264426357607791639.Spec : Prop :=
  ∀ n, P6264426357607791639.a n = (A167345 (n + 1) : ℚ)

end A167345

/-! ## A167345.P2622418276058384549

`A003958(n+1)²/A166637(n+1)*A167299(n+1)`
-/

namespace A167345.P2622418276058384549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) ^ 2 : ℚ) / (A166637 (n + 1) : ℚ) * (A167299 (n + 1) : ℚ)

end

end A167345.P2622418276058384549

namespace A167345

/-- `A003958(n+1)²/A166637(n+1)*A167299(n+1)` -/
def P2622418276058384549.Spec : Prop :=
  ∀ n, P2622418276058384549.a n = (A167345 (n + 1) : ℚ)

end A167345

/-! ## A167345.P5654760137822369522

`A003958((n+1)²)/A166635(n+1)*A167297(n+1)`
-/

namespace A167345.P5654760137822369522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 ((n + 1) ^ 2) : ℚ) / (A166635 (n + 1) : ℚ) * (A167297 (n + 1) : ℚ)

end

end A167345.P5654760137822369522

namespace A167345

/-- `A003958((n+1)²)/A166635(n+1)*A167297(n+1)` -/
def P5654760137822369522.Spec : Prop :=
  ∀ n, P5654760137822369522.a n = (A167345 (n + 1) : ℚ)

end A167345

/-! ## A167345.P2743403589918752036

`A003958((n+1)²)/A166637(n+1)*A167299(n+1)`
-/

namespace A167345.P2743403589918752036
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 ((n + 1) ^ 2) : ℚ) / (A166637 (n + 1) : ℚ) * (A167299 (n + 1) : ℚ)

end

end A167345.P2743403589918752036

namespace A167345

/-- `A003958((n+1)²)/A166637(n+1)*A167299(n+1)` -/
def P2743403589918752036.Spec : Prop :=
  ∀ n, P2743403589918752036.a n = (A167345 (n + 1) : ℚ)

end A167345

/-!
# A167346: Totally multiplicative sequence with a(p) = (p-1)*(p+2) = p^2+p-2 for prime p.

The programs for A167346, the canonical program `A167346.P12294668138433369996` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167346 has offset 1).

The definition of A167346 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A167346.P17549123060566637947

`A003958(n+1)*A166590(n+1)`
-/

namespace A167346.P17549123060566637947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (n + 1) * A166590 (n + 1)

end

end A167346.P17549123060566637947

namespace A167346

/-- `A003958(n+1)*A166590(n+1)` -/
def P17549123060566637947.Spec : Prop :=
  ∀ n, P17549123060566637947.a n = A167346 (n + 1)

end A167346

/-! ## A167346.P12294668138433369996

`∏{d}[1+n, A341772(A014963(#))]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A167346

/-- `∏{d}[1+n, A341772(A014963(#))]` -/
def P12294668138433369996.Spec : Prop :=
  ∀ n, P12294668138433369996.a n = A167346 (n + 1)

theorem P12294668138433369996.correct : P12294668138433369996.Spec := by
  intro n
  simp only [A167346, Nat.add_sub_cancel]

end A167346

/-! ## A167346.P8405879934936843734

`abs(A125131(n+1)*A166590(n+1))`
-/

namespace A167346.P8405879934936843734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A125131 (n + 1) * A166590 (n + 1)|

end

end A167346.P8405879934936843734

namespace A167346

/-- `abs(A125131(n+1)*A166590(n+1))` -/
def P8405879934936843734.Spec : Prop :=
  ∀ n, P8405879934936843734.a n = A167346 (n + 1)

end A167346

/-! ## A167346.P3208536310547526328

`(1-A322582(n+1)+n)*A166590(n+1)`
-/

namespace A167346.P3208536310547526328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A322582 (n + 1) + (n : ℤ)) * A166590 (n + 1)

end

end A167346.P3208536310547526328

namespace A167346

/-- `(1-A322582(n+1)+n)*A166590(n+1)` -/
def P3208536310547526328.Spec : Prop :=
  ∀ n, P3208536310547526328.a n = A167346 (n + 1)

end A167346

/-! ## A167346.P10079359938177426332

`gcd(A125131(n+1)*A166590(n+1), A000038(n))`
-/

namespace A167346.P10079359938177426332
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A125131 (n + 1) * A166590 (n + 1)) (A000038 n)

end

end A167346.P10079359938177426332

namespace A167346

/-- `gcd(A125131(n+1)*A166590(n+1), A000038(n))` -/
def P10079359938177426332.Spec : Prop :=
  ∀ n, (P10079359938177426332.a n : ℤ) = A167346 (n + 1)

end A167346

/-! ## A167346.P647885882446415953

`(A168065(n+1)-A168066(n+1))*A166590(n+1)`
-/

namespace A167346.P647885882446415953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A168065 (n + 1) - A168066 (n + 1)) * A166590 (n + 1)

end

end A167346.P647885882446415953

namespace A167346

/-- `(A168065(n+1)-A168066(n+1))*A166590(n+1)` -/
def P647885882446415953.Spec : Prop :=
  ∀ n, P647885882446415953.a n = A167346 (n + 1)

end A167346

/-! ## A167346.P13464567485478521959

`(A322581(n+1)-A097945(n+1))*A166590(n+1)`
-/

namespace A167346.P13464567485478521959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A322581 (n + 1) - A097945 (n + 1)) * A166590 (n + 1)

end

end A167346.P13464567485478521959

namespace A167346

/-- `(A322581(n+1)-A097945(n+1))*A166590(n+1)` -/
def P13464567485478521959.Spec : Prop :=
  ∀ n, P13464567485478521959.a n = A167346 (n + 1)

end A167346

/-! ## A167346.P898590758487956087

`(A348975(n+1)-A168036(n+1))*A166590(n+1)`
-/

namespace A167346.P898590758487956087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348975 (n + 1) - A168036 (n + 1)) * A166590 (n + 1)

end

end A167346.P898590758487956087

namespace A167346

/-- `(A348975(n+1)-A168036(n+1))*A166590(n+1)` -/
def P898590758487956087.Spec : Prop :=
  ∀ n, P898590758487956087.a n = A167346 (n + 1)

end A167346

/-! ## A167346.P15082677336275099459

`A003958(n+1)/A003959(n+1)*A167351(n+1)`
-/

namespace A167346.P15082677336275099459
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167351 (n + 1) : ℚ)

end

end A167346.P15082677336275099459

namespace A167346

/-- `A003958(n+1)/A003959(n+1)*A167351(n+1)` -/
def P15082677336275099459.Spec : Prop :=
  ∀ n, P15082677336275099459.a n = (A167346 (n + 1) : ℚ)

end A167346

/-! ## A167346.P6391046503743146009

`A003958(n+1)/A165825(n+1)*A167305(n+1)`
-/

namespace A167346.P6391046503743146009
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167346.P6391046503743146009

namespace A167346

/-- `A003958(n+1)/A165825(n+1)*A167305(n+1)` -/
def P6391046503743146009.Spec : Prop :=
  ∀ n, P6391046503743146009.a n = (A167346 (n + 1) : ℚ)

end A167346

/-! ## A167346.P3240647817674222965

`A003958(n+1)/A165826(n+1)*A167306(n+1)`
-/

namespace A167346.P3240647817674222965
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167306 (n + 1) : ℚ)

end

end A167346.P3240647817674222965

namespace A167346

/-- `A003958(n+1)/A165826(n+1)*A167306(n+1)` -/
def P3240647817674222965.Spec : Prop :=
  ∀ n, P3240647817674222965.a n = (A167346 (n + 1) : ℚ)

end A167346

/-! ## A167346.P4779426978745431792

`A003958(n+1)/A165827(n+1)*A167307(n+1)`
-/

namespace A167346.P4779426978745431792
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A167307 (n + 1) : ℚ)

end

end A167346.P4779426978745431792

namespace A167346

/-- `A003958(n+1)/A165827(n+1)*A167307(n+1)` -/
def P4779426978745431792.Spec : Prop :=
  ∀ n, P4779426978745431792.a n = (A167346 (n + 1) : ℚ)

end A167346

/-! ## A167346.P7082893230047880010

`A003958(n+1)/A165828(n+1)*A167308(n+1)`
-/

namespace A167346.P7082893230047880010
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ) * (A167308 (n + 1) : ℚ)

end

end A167346.P7082893230047880010

namespace A167346

/-- `A003958(n+1)/A165828(n+1)*A167308(n+1)` -/
def P7082893230047880010.Spec : Prop :=
  ∀ n, P7082893230047880010.a n = (A167346 (n + 1) : ℚ)

end A167346

/-! ## A167346.P11974990748251750524

`A003958(n+1)/A165829(n+1)*A167309(n+1)`
-/

namespace A167346.P11974990748251750524
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165829 (n + 1) : ℚ) * (A167309 (n + 1) : ℚ)

end

end A167346.P11974990748251750524

namespace A167346

/-- `A003958(n+1)/A165829(n+1)*A167309(n+1)` -/
def P11974990748251750524.Spec : Prop :=
  ∀ n, P11974990748251750524.a n = (A167346 (n + 1) : ℚ)

end A167346

/-! ## A167346.P5125272928670020053

`A003958(n+1)/A165830(n+1)*A167310(n+1)`
-/

namespace A167346.P5125272928670020053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165830 (n + 1) : ℚ) * (A167310 (n + 1) : ℚ)

end

end A167346.P5125272928670020053

namespace A167346

/-- `A003958(n+1)/A165830(n+1)*A167310(n+1)` -/
def P5125272928670020053.Spec : Prop :=
  ∀ n, P5125272928670020053.a n = (A167346 (n + 1) : ℚ)

end A167346

/-! ## A167346.P13052382496056299131

`A003958(n+1)/A165831(n+1)*A167311(n+1)`
-/

namespace A167346.P13052382496056299131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165831 (n + 1) : ℚ) * (A167311 (n + 1) : ℚ)

end

end A167346.P13052382496056299131

namespace A167346

/-- `A003958(n+1)/A165831(n+1)*A167311(n+1)` -/
def P13052382496056299131.Spec : Prop :=
  ∀ n, P13052382496056299131.a n = (A167346 (n + 1) : ℚ)

end A167346

/-! ## A167346.P7548598967746796338

`A003958(n+1)²/A166636(n+1)*A167307(n+1)`
-/

namespace A167346.P7548598967746796338
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) ^ 2 : ℚ) / (A166636 (n + 1) : ℚ) * (A167307 (n + 1) : ℚ)

end

end A167346.P7548598967746796338

namespace A167346

/-- `A003958(n+1)²/A166636(n+1)*A167307(n+1)` -/
def P7548598967746796338.Spec : Prop :=
  ∀ n, P7548598967746796338.a n = (A167346 (n + 1) : ℚ)

end A167346

/-! ## A167346.P13938340055364018799

`A003958(n+1)²/A166637(n+1)*A167308(n+1)`
-/

namespace A167346.P13938340055364018799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) ^ 2 : ℚ) / (A166637 (n + 1) : ℚ) * (A167308 (n + 1) : ℚ)

end

end A167346.P13938340055364018799

namespace A167346

/-- `A003958(n+1)²/A166637(n+1)*A167308(n+1)` -/
def P13938340055364018799.Spec : Prop :=
  ∀ n, P13938340055364018799.a n = (A167346 (n + 1) : ℚ)

end A167346

/-! ## A167346.P9981274540000228698

`A003958((n+1)²)/A166636(n+1)*A167307(n+1)`
-/

namespace A167346.P9981274540000228698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 ((n + 1) ^ 2) : ℚ) / (A166636 (n + 1) : ℚ) * (A167307 (n + 1) : ℚ)

end

end A167346.P9981274540000228698

namespace A167346

/-- `A003958((n+1)²)/A166636(n+1)*A167307(n+1)` -/
def P9981274540000228698.Spec : Prop :=
  ∀ n, P9981274540000228698.a n = (A167346 (n + 1) : ℚ)

end A167346

/-! ## A167346.P15574439440445820905

`A003958((n+1)²)/A166637(n+1)*A167308(n+1)`
-/

namespace A167346.P15574439440445820905
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 ((n + 1) ^ 2) : ℚ) / (A166637 (n + 1) : ℚ) * (A167308 (n + 1) : ℚ)

end

end A167346.P15574439440445820905

namespace A167346

/-- `A003958((n+1)²)/A166637(n+1)*A167308(n+1)` -/
def P15574439440445820905.Spec : Prop :=
  ∀ n, P15574439440445820905.a n = (A167346 (n + 1) : ℚ)

end A167346

/-!
# A167347: Totally multiplicative sequence with a(p) = (p-1)*(p-3) = p^2-4p+3 for prime p.

The programs for A167347, the canonical program `A167347.P12506259903497300645` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167347 has offset 1).

The definition of A167347 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003958, A166589, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167347.P12506259903497300645

`A003958(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167347

/-- `A003958(n+1)*A166589(n+1)` -/
def P12506259903497300645.Spec : Prop :=
  ∀ n, P12506259903497300645.a n = A167347 (n + 1)

theorem P12506259903497300645.correct : P12506259903497300645.Spec := by
  intro n
  simp only [A167347, Nat.add_sub_cancel]

end A167347

/-! ## A167347.P6458485211747591071

`A167341(n+1)/(n+1)*A003958(n+1)`
-/

namespace A167347.P6458485211747591071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167341 (n + 1) : ℚ) / (n + 1 : ℚ) * (A003958 (n + 1) : ℚ)

end

end A167347.P6458485211747591071

namespace A167347

/-- `A167341(n+1)/(n+1)*A003958(n+1)` -/
def P6458485211747591071.Spec : Prop :=
  ∀ n, P6458485211747591071.a n = (A167347 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6458485211747591071.correct : P6458485211747591071.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A167347] [A167347.P6458485211747591071.a, A167347.P12506259903497300645.a] [A003958, A003958.P196685604458257440.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A167341, A167341.P9615713007832461623.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A061397, A061397.P17730824645895443051.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167347

/-! ## A167347.P4178498191180642522

`∏{d}[1+n, A007432(A014963(#))]*A003958(n+1)`
-/

namespace A167347.P4178498191180642522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ d ∈ Nat.divisors (f1 n), A007432 (A014963 d).toNat) * A003958 (n + 1)

end

end A167347.P4178498191180642522

namespace A167347

/-- `∏{d}[1+n, A007432(A014963(#))]*A003958(n+1)` -/
def P4178498191180642522.Spec : Prop :=
  ∀ n, P4178498191180642522.a n = A167347 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4178498191180642522.correct : P4178498191180642522.Spec := by
  sequence_tactic Tactics.unfold_references [A167347] [A167347.P4178498191180642522.f1, A167347.P4178498191180642522.a, A167347.P12506259903497300645.a] [A003958, A003958.P196685604458257440.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A120007, A120007.P17212889191585270917.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a, A007427, A007427.P16363569186413612215.f1, A007427.P16363569186413612215.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A055615, A055615.P8993130195977213181.a, A061397, A061397.P17730824645895443051.a] {features := []}

end A167347

/-! ## A167347.P12181467761442262618

`A003958(n+1)/A003959(n+1)*A167352(n+1)`
-/

namespace A167347.P12181467761442262618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167347.P12181467761442262618

namespace A167347

/-- `A003958(n+1)/A003959(n+1)*A167352(n+1)` -/
def P12181467761442262618.Spec : Prop :=
  ∀ n, P12181467761442262618.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P16929747021303382224

`A003958(n+1)/A061142(n+1)*A167312(n+1)`
-/

namespace A167347.P16929747021303382224
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167347.P16929747021303382224

namespace A167347

/-- `A003958(n+1)/A061142(n+1)*A167312(n+1)` -/
def P16929747021303382224.Spec : Prop :=
  ∀ n, P16929747021303382224.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P16333947121588035838

`A003958(n+1)/A165824(n+1)*A167313(n+1)`
-/

namespace A167347.P16333947121588035838
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167347.P16333947121588035838

namespace A167347

/-- `A003958(n+1)/A165824(n+1)*A167313(n+1)` -/
def P16333947121588035838.Spec : Prop :=
  ∀ n, P16333947121588035838.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P8862341515392457477

`A003958(n+1)/A165825(n+1)*A167314(n+1)`
-/

namespace A167347.P8862341515392457477
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167347.P8862341515392457477

namespace A167347

/-- `A003958(n+1)/A165825(n+1)*A167314(n+1)` -/
def P8862341515392457477.Spec : Prop :=
  ∀ n, P8862341515392457477.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P17588638431040590970

`A003958(n+1)/A165826(n+1)*A167315(n+1)`
-/

namespace A167347.P17588638431040590970
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167315 (n + 1) : ℚ)

end

end A167347.P17588638431040590970

namespace A167347

/-- `A003958(n+1)/A165826(n+1)*A167315(n+1)` -/
def P17588638431040590970.Spec : Prop :=
  ∀ n, P17588638431040590970.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P9641125403163157171

`A003958(n+1)/A165827(n+1)*A167316(n+1)`
-/

namespace A167347.P9641125403163157171
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A167316 (n + 1) : ℚ)

end

end A167347.P9641125403163157171

namespace A167347

/-- `A003958(n+1)/A165827(n+1)*A167316(n+1)` -/
def P9641125403163157171.Spec : Prop :=
  ∀ n, P9641125403163157171.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P11533227218738201819

`A003958(n+1)/A165831(n+1)*A167320(n+1)`
-/

namespace A167347.P11533227218738201819
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A165831 (n + 1) : ℚ) * (A167320 (n + 1) : ℚ)

end

end A167347.P11533227218738201819

namespace A167347

/-- `A003958(n+1)/A165831(n+1)*A167320(n+1)` -/
def P11533227218738201819.Spec : Prop :=
  ∀ n, P11533227218738201819.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P5694552932181022860

`A003958(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167347.P5694552932181022860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167347.P5694552932181022860

namespace A167347

/-- `A003958(n+1)/A166590(n+1)*A167359(n+1)` -/
def P5694552932181022860.Spec : Prop :=
  ∀ n, P5694552932181022860.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P6910836473183003959

`A167316(n+1)/A167307(n+1)*A167346(n+1)`
-/

namespace A167347.P6910836473183003959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167316 (n + 1) : ℚ) / (A167307 (n + 1) : ℚ) * (A167346 (n + 1) : ℚ)

end

end A167347.P6910836473183003959

namespace A167347

/-- `A167316(n+1)/A167307(n+1)*A167346(n+1)` -/
def P6910836473183003959.Spec : Prop :=
  ∀ n, P6910836473183003959.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P4970008007634808784

`A003958(n+1)²/A166634(n+1)*A167314(n+1)`
-/

namespace A167347.P4970008007634808784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) ^ 2 : ℚ) / (A166634 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167347.P4970008007634808784

namespace A167347

/-- `A003958(n+1)²/A166634(n+1)*A167314(n+1)` -/
def P4970008007634808784.Spec : Prop :=
  ∀ n, P4970008007634808784.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P1126409279212796853

`A003958(n+1)²/A166641(n+1)*A167320(n+1)`
-/

namespace A167347.P1126409279212796853
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) ^ 2 : ℚ) / (A166641 (n + 1) : ℚ) * (A167320 (n + 1) : ℚ)

end

end A167347.P1126409279212796853

namespace A167347

/-- `A003958(n+1)²/A166641(n+1)*A167320(n+1)` -/
def P1126409279212796853.Spec : Prop :=
  ∀ n, P1126409279212796853.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P6581398080016777714

`A003958(n+1)*A167362(n+1)/sqrt(A167363(n+1))`
-/

namespace A167347.P6581398080016777714
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A003958 (n + 1) * A167362 (n + 1) : ℝ) / Real.sqrt (A167363 (n + 1) : ℝ)

end

end A167347.P6581398080016777714

namespace A167347

/-- `A003958(n+1)*A167362(n+1)/sqrt(A167363(n+1))` -/
def P6581398080016777714.Spec : Prop :=
  ∀ n, P6581398080016777714.a n = (A167347 (n + 1) : ℝ)

end A167347

/-! ## A167347.P14579258926355470989

`A166589(n+1)/A166637(A061142(n+1))*A166637(n+1)`
-/

namespace A167347.P14579258926355470989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A166637 (A061142 (n + 1)).toNat : ℚ) * (A166637 (n + 1) : ℚ)

end

end A167347.P14579258926355470989

namespace A167347

/-- `A166589(n+1)/A166637(A061142(n+1))*A166637(n+1)` -/
def P14579258926355470989.Spec : Prop :=
  ∀ n, P14579258926355470989.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P3190936053317976933

`A003958((n+1)²)/A166634(n+1)*A167314(n+1)`
-/

namespace A167347.P3190936053317976933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 ((n + 1) ^ 2) : ℚ) / (A166634 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167347.P3190936053317976933

namespace A167347

/-- `A003958((n+1)²)/A166634(n+1)*A167314(n+1)` -/
def P3190936053317976933.Spec : Prop :=
  ∀ n, P3190936053317976933.a n = (A167347 (n + 1) : ℚ)

end A167347

/-! ## A167347.P10913541849683978165

`A003958((n+1)²)/A166641(n+1)*A167320(n+1)`
-/

namespace A167347.P10913541849683978165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003958 ((n + 1) ^ 2) : ℚ) / (A166641 (n + 1) : ℚ) * (A167320 (n + 1) : ℚ)

end

end A167347.P10913541849683978165

namespace A167347

/-- `A003958((n+1)²)/A166641(n+1)*A167320(n+1)` -/
def P10913541849683978165.Spec : Prop :=
  ∀ n, P10913541849683978165.a n = (A167347 (n + 1) : ℚ)

end A167347

/-!
# A167348: Let a(n) be the n-th term of the sequence. Let m = primorial(a(n)); m is the minimum positive integer such that m/phi(m) >= n.

The programs for A167348, there is no canonical definition to state claims against.
-/

/-! ## A167348.P6957034549442894588

`A091440(ceil(acot(n)+n))`
-/

namespace A167348.P6957034549442894588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091440 ⌈SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌉.toNat

end

end A167348.P6957034549442894588

/-! ## A167348.P7663947875973153896

`A091440(n+1)+A000007(n)`
-/

namespace A167348.P7663947875973153896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091440 (n + 1) + A000007 n

end

end A167348.P7663947875973153896

/-! ## A167348.P15659796946278700579

`A091440(n+1)+A088157(n)`
-/

namespace A167348.P15659796946278700579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091440 (n + 1) + A088157 n

end

end A167348.P15659796946278700579

/-! ## A167348.P7508977333601914563

`A112316(n)+A091440(n+1)`
-/

namespace A167348.P7508977333601914563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112316 n + A091440 (n + 1)

end

end A167348.P7508977333601914563

/-!
# A167349: Totally multiplicative sequence with a(p) = (p+1)^2 = p^2+2p+1 for prime p.

The programs for A167349, the canonical program `A167349.P4063625469855848635` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167349 has offset 1).

The definition of A167349 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003959, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167349.P4063625469855848635

`A003959(n+1)²`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167349

/-- `A003959(n+1)²` -/
def P4063625469855848635.Spec : Prop :=
  ∀ n, P4063625469855848635.a n = A167349 (n + 1)

theorem P4063625469855848635.correct : P4063625469855848635.Spec := by
  intro n
  simp only [A167349, Nat.add_sub_cancel]

end A167349

/-! ## A167349.P8752451031437491334

`A003959(1+n)^2`
-/

namespace A167349.P8752451031437491334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (1 + n) ^ 2

end

end A167349.P8752451031437491334

namespace A167349

/-- `A003959(1+n)^2` -/
def P8752451031437491334.Spec : Prop :=
  ∀ n, P8752451031437491334.a n = A167349 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P8752451031437491334.correct : P8752451031437491334.Spec := by
  sequence_tactic Tactics.unfold_ring [A167349] [A167349.P8752451031437491334.a, A167349.P4063625469855848635.a] []

end A167349

/-! ## A167349.P7066644633090196391

`∑{d}[1+n, A003968(#)]²`
-/

namespace A167349.P7066644633090196391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), A003968 d) ^ 2

end

end A167349.P7066644633090196391

namespace A167349

/-- `∑{d}[1+n, A003968(#)]²` -/
def P7066644633090196391.Spec : Prop :=
  ∀ n, P7066644633090196391.a n = A167349 (n + 1)

end A167349

/-! ## A167349.P13024627368332520617

`(1+A348507(n+1)+n)²`
-/

namespace A167349.P13024627368332520617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + (A348507 (n + 1) + (n : ℤ))) ^ 2

end

end A167349.P13024627368332520617

namespace A167349

/-- `(1+A348507(n+1)+n)²` -/
def P13024627368332520617.Spec : Prop :=
  ∀ n, P13024627368332520617.a n = A167349 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13024627368332520617.correct : P13024627368332520617.Spec := by
  sequence_tactic Tactics.unfold_references [A167349] [A167349.P13024627368332520617.a, A167349.P4063625469855848635.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A348507, A348507.P8468116905144779811.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a] {features := []}

end A167349

/-! ## A167349.P17145282440877958755

`(A167338(n+1)/(n+1))²`
-/

namespace A167349.P17145282440877958755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167338 (n + 1) : ℚ) / (n + 1 : ℚ)) ^ 2

end

end A167349.P17145282440877958755

namespace A167349

/-- `(A167338(n+1)/(n+1))²` -/
def P17145282440877958755.Spec : Prop :=
  ∀ n, P17145282440877958755.a n = (A167349 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P17145282440877958755.correct : P17145282440877958755.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A167349] [A167349.P17145282440877958755.a, A167349.P4063625469855848635.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A167338, A167338.P16855439668138890439.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A167349

/-! ## A167349.P15690479921154770481

`(A348508(n+1)+2*(n+1))^2`
-/

namespace A167349.P15690479921154770481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348508 (n + 1) + (2 * (n + 1) : ℤ)) ^ 2

end

end A167349.P15690479921154770481

namespace A167349

/-- `(A348508(n+1)+2*(n+1))^2` -/
def P15690479921154770481.Spec : Prop :=
  ∀ n, P15690479921154770481.a n = A167349 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15690479921154770481.correct : P15690479921154770481.Spec := by
  sequence_tactic Tactics.unfold_references [A167349] [A167349.P15690479921154770481.a, A167349.P4063625469855848635.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A348508, A348508.P7080885370460745572.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a] {features := []}

end A167349

/-! ## A167349.P6950499193134475057

`∏{d}[n+1, A000203(A014963(#))²]`
-/

namespace A167349.P6950499193134475057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A000203 (A014963 d).toNat ^ 2

end

end A167349.P6950499193134475057

namespace A167349

/-- `∏{d}[n+1, A000203(A014963(#))²]` -/
def P6950499193134475057.Spec : Prop :=
  ∀ n, P6950499193134475057.a n = A167349 (n + 1)

end A167349

/-! ## A167349.P2858602654106622490

`A327564(n+1)*A351435(n+1)`
-/

namespace A167349.P2858602654106622490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327564 (n + 1) * A351435 (n + 1)

end

end A167349.P2858602654106622490

namespace A167349

/-- `A327564(n+1)*A351435(n+1)` -/
def P2858602654106622490.Spec : Prop :=
  ∀ n, P2858602654106622490.a n = A167349 (n + 1)

end A167349

/-! ## A167349.P4698750158430913487

`(A168066(n+1)+A168065(n+1))²`
-/

namespace A167349.P4698750158430913487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A168066 (n + 1) + A168065 (n + 1)) ^ 2

end

end A167349.P4698750158430913487

namespace A167349

/-- `(A168066(n+1)+A168065(n+1))²` -/
def P4698750158430913487.Spec : Prop :=
  ∀ n, P4698750158430913487.a n = A167349 (n + 1)

end A167349

/-! ## A167349.P3704404069603368294

`(A348029(n+1)+A000203(n+1))²`
-/

namespace A167349.P3704404069603368294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348029 (n + 1) + A000203 (n + 1)) ^ 2

end

end A167349.P3704404069603368294

namespace A167349

/-- `(A348029(n+1)+A000203(n+1))²` -/
def P3704404069603368294.Spec : Prop :=
  ∀ n, P3704404069603368294.a n = A167349 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3704404069603368294.correct : P3704404069603368294.Spec := by
  sequence_tactic Tactics.unfold_references [A167349] [A167349.P3704404069603368294.a, A167349.P4063625469855848635.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A348029, A348029.P15301953817482989203.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a] {features := []}

end A167349

/-! ## A167349.P539555607718109063

`(A348732(n+1)+A034448(n+1))²`
-/

namespace A167349.P539555607718109063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348732 (n + 1) + A034448 (n + 1)) ^ 2

end

end A167349.P539555607718109063

namespace A167349

/-- `(A348732(n+1)+A034448(n+1))²` -/
def P539555607718109063.Spec : Prop :=
  ∀ n, P539555607718109063.a n = A167349 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P539555607718109063.correct : P539555607718109063.Spec := by
  sequence_tactic Tactics.unfold_references [A167349] [A167349.P539555607718109063.a, A167349.P4063625469855848635.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A348732, A348732.P348791247222302933.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A014963, A014963.P5975177236000282614.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, A080304, A080304.P9910366703239988167.a] {features := []}

end A167349

/-! ## A167349.P8706157602809259331

`(A048250(n+1)*A327564(n+1))²`
-/

namespace A167349.P8706157602809259331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048250 (n + 1) * A327564 (n + 1)) ^ 2

end

end A167349.P8706157602809259331

namespace A167349

/-- `(A048250(n+1)*A327564(n+1))²` -/
def P8706157602809259331.Spec : Prop :=
  ∀ n, P8706157602809259331.a n = A167349 (n + 1)

end A167349

/-! ## A167349.P15397829305658197108

`(A323363(n+1)*A327564(n+1))²`
-/

namespace A167349.P15397829305658197108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A323363 (n + 1) * A327564 (n + 1)) ^ 2

end

end A167349.P15397829305658197108

namespace A167349

/-- `(A323363(n+1)*A327564(n+1))²` -/
def P15397829305658197108.Spec : Prop :=
  ∀ n, P15397829305658197108.a n = A167349 (n + 1)

end A167349

/-! ## A167349.P7445955663853255481

`(A348047(n+1)*A348049(n+1))²`
-/

namespace A167349.P7445955663853255481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348047 (n + 1) * A348049 (n + 1)) ^ 2

end

end A167349.P7445955663853255481

namespace A167349

/-- `(A348047(n+1)*A348049(n+1))²` -/
def P7445955663853255481.Spec : Prop :=
  ∀ n, P7445955663853255481.a n = A167349 (n + 1)

end A167349

/-! ## A167349.P13591943392617228196

`(A348733(n+1)*A348734(n+1))²`
-/

namespace A167349.P13591943392617228196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348733 (n + 1) * A348734 (n + 1)) ^ 2

end

end A167349.P13591943392617228196

namespace A167349

/-- `(A348733(n+1)*A348734(n+1))²` -/
def P13591943392617228196.Spec : Prop :=
  ∀ n, P13591943392617228196.a n = A167349 (n + 1)

end A167349

/-! ## A167349.P5825126009591000596

`(A348972(n+1)*A348974(n+1))²`
-/

namespace A167349.P5825126009591000596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348972 (n + 1) * A348974 (n + 1)) ^ 2

end

end A167349.P5825126009591000596

namespace A167349

/-- `(A348972(n+1)*A348974(n+1))²` -/
def P5825126009591000596.Spec : Prop :=
  ∀ n, P5825126009591000596.a n = A167349 (n + 1)

end A167349

/-! ## A167349.P10417132382459299298

`(A167344(n+1)/A003958(n+1))²`
-/

namespace A167349.P10417132382459299298
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167344 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ)) ^ 2

end

end A167349.P10417132382459299298

namespace A167349

/-- `(A167344(n+1)/A003958(n+1))²` -/
def P10417132382459299298.Spec : Prop :=
  ∀ n, P10417132382459299298.a n = (A167349 (n + 1) : ℚ)

end A167349

/-! ## A167349.P9679292258622540362

`(A166642(n+1)/A061142(n+1))²`
-/

namespace A167349.P9679292258622540362
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A166642 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)) ^ 2

end

end A167349.P9679292258622540362

namespace A167349

/-- `(A166642(n+1)/A061142(n+1))²` -/
def P9679292258622540362.Spec : Prop :=
  ∀ n, P9679292258622540362.a n = (A167349 (n + 1) : ℚ)

end A167349

/-! ## A167349.P2120171832032875376

`A166642(n+1)²/A165825(n+1)`
-/

namespace A167349.P2120171832032875376
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166642 (n + 1) ^ 2 : ℚ) / (A165825 (n + 1) : ℚ)

end

end A167349.P2120171832032875376

namespace A167349

/-- `A166642(n+1)²/A165825(n+1)` -/
def P2120171832032875376.Spec : Prop :=
  ∀ n, P2120171832032875376.a n = (A167349 (n + 1) : ℚ)

end A167349

/-! ## A167349.P6175724100877935300

`(A166643(n+1)/A165824(n+1))²`
-/

namespace A167349.P6175724100877935300
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A166643 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ)) ^ 2

end

end A167349.P6175724100877935300

namespace A167349

/-- `(A166643(n+1)/A165824(n+1))²` -/
def P6175724100877935300.Spec : Prop :=
  ∀ n, P6175724100877935300.a n = (A167349 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6175724100877935300.correct : P6175724100877935300.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167349] [A167349.P6175724100877935300.a, A167349.P4063625469855848635.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A165824, A165824.P4759849129403630457.a, A166643, A166643.P11291291286064258783.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000244, A000244.P17162167222172810417.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A167349

/-!
# A167350: Totally multiplicative sequence with a(p) = (p+1)*(p-2) = p^2-p-2 for prime p.

The programs for A167350, the canonical program `A167350.P7668436297064043008` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167350 has offset 1).

The definition of A167350 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003959, A166586, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167350.P7668436297064043008

`A003959(n+1)*A166586(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167350

/-- `A003959(n+1)*A166586(n+1)` -/
def P7668436297064043008.Spec : Prop :=
  ∀ n, P7668436297064043008.a n = A167350 (n + 1)

theorem P7668436297064043008.correct : P7668436297064043008.Spec := by
  intro n
  simp only [A167350, Nat.add_sub_cancel]

end A167350

/-! ## A167350.P16024625899079181574

`A003960(1+n)*A167294(n+1)`
-/

namespace A167350.P16024625899079181574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003960 (1 + n) * A167294 (n + 1)

end

end A167350.P16024625899079181574

namespace A167350

/-- `A003960(1+n)*A167294(n+1)` -/
def P16024625899079181574.Spec : Prop :=
  ∀ n, P16024625899079181574.a n = A167350 (n + 1)

end A167350

/-! ## A167350.P11960739587328965840

`A167294(n+1)*A290323(n+1)`
-/

namespace A167350.P11960739587328965840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167294 (n + 1) * A290323 (n + 1)

end

end A167350.P11960739587328965840

namespace A167350

/-- `A167294(n+1)*A290323(n+1)` -/
def P11960739587328965840.Spec : Prop :=
  ∀ n, P11960739587328965840.a n = A167350 (n + 1)

end A167350

/-! ## A167350.P15336046088538797198

`sqrt(A167354(n+1))*A003959(n+1)`
-/

namespace A167350.P15336046088538797198
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167354 (n + 1) : ℝ) * (A003959 (n + 1) : ℝ)

end

end A167350.P15336046088538797198

namespace A167350

/-- `sqrt(A167354(n+1))*A003959(n+1)` -/
def P15336046088538797198.Spec : Prop :=
  ∀ n, P15336046088538797198.a n = (A167350 (n + 1) : ℝ)

end A167350

/-! ## A167350.P1292625220762198578

`(A168066(n+1)+A168065(n+1))*A166586(n+1)`
-/

namespace A167350.P1292625220762198578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A168066 (n + 1) + A168065 (n + 1)) * A166586 (n + 1)

end

end A167350.P1292625220762198578

namespace A167350

/-- `(A168066(n+1)+A168065(n+1))*A166586(n+1)` -/
def P1292625220762198578.Spec : Prop :=
  ∀ n, P1292625220762198578.a n = A167350 (n + 1)

end A167350

/-! ## A167350.P2407332095796678827

`A003959(n+1)/A003958(n+1)*A167345(n+1)`
-/

namespace A167350.P2407332095796678827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A167345 (n + 1) : ℚ)

end

end A167350.P2407332095796678827

namespace A167350

/-- `A003959(n+1)/A003958(n+1)*A167345(n+1)` -/
def P2407332095796678827.Spec : Prop :=
  ∀ n, P2407332095796678827.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P18346706754329164105

`A003959(n+1)/A061142(n+1)*A167294(n+1)`
-/

namespace A167350.P18346706754329164105
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167294 (n + 1) : ℚ)

end

end A167350.P18346706754329164105

namespace A167350

/-- `A003959(n+1)/A061142(n+1)*A167294(n+1)` -/
def P18346706754329164105.Spec : Prop :=
  ∀ n, P18346706754329164105.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P12514219029986697743

`A003959(n+1)/A165824(n+1)*A167295(n+1)`
-/

namespace A167350.P12514219029986697743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167295 (n + 1) : ℚ)

end

end A167350.P12514219029986697743

namespace A167350

/-- `A003959(n+1)/A165824(n+1)*A167295(n+1)` -/
def P12514219029986697743.Spec : Prop :=
  ∀ n, P12514219029986697743.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P15856895856605386141

`A003959(n+1)/A165825(n+1)*A167296(n+1)`
-/

namespace A167350.P15856895856605386141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167296 (n + 1) : ℚ)

end

end A167350.P15856895856605386141

namespace A167350

/-- `A003959(n+1)/A165825(n+1)*A167296(n+1)` -/
def P15856895856605386141.Spec : Prop :=
  ∀ n, P15856895856605386141.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P11634565411214848778

`A003959(n+1)/A165826(n+1)*A167297(n+1)`
-/

namespace A167350.P11634565411214848778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167297 (n + 1) : ℚ)

end

end A167350.P11634565411214848778

namespace A167350

/-- `A003959(n+1)/A165826(n+1)*A167297(n+1)` -/
def P11634565411214848778.Spec : Prop :=
  ∀ n, P11634565411214848778.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P10386797981832179225

`A003959(n+1)/A165827(n+1)*A167298(n+1)`
-/

namespace A167350.P10386797981832179225
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A167298 (n + 1) : ℚ)

end

end A167350.P10386797981832179225

namespace A167350

/-- `A003959(n+1)/A165827(n+1)*A167298(n+1)` -/
def P10386797981832179225.Spec : Prop :=
  ∀ n, P10386797981832179225.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P7742757827904527321

`A003959(n+1)/A165828(n+1)*A167299(n+1)`
-/

namespace A167350.P7742757827904527321
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ) * (A167299 (n + 1) : ℚ)

end

end A167350.P7742757827904527321

namespace A167350

/-- `A003959(n+1)/A165828(n+1)*A167299(n+1)` -/
def P7742757827904527321.Spec : Prop :=
  ∀ n, P7742757827904527321.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P14939629951890240647

`A003959(n+1)/A165829(n+1)*A167300(n+1)`
-/

namespace A167350.P14939629951890240647
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165829 (n + 1) : ℚ) * (A167300 (n + 1) : ℚ)

end

end A167350.P14939629951890240647

namespace A167350

/-- `A003959(n+1)/A165829(n+1)*A167300(n+1)` -/
def P14939629951890240647.Spec : Prop :=
  ∀ n, P14939629951890240647.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P15690109543993725337

`A003959(n+1)/A165830(n+1)*A167301(n+1)`
-/

namespace A167350.P15690109543993725337
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165830 (n + 1) : ℚ) * (A167301 (n + 1) : ℚ)

end

end A167350.P15690109543993725337

namespace A167350

/-- `A003959(n+1)/A165830(n+1)*A167301(n+1)` -/
def P15690109543993725337.Spec : Prop :=
  ∀ n, P15690109543993725337.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P17818793262084674279

`A003959(n+1)/A165831(n+1)*A167302(n+1)`
-/

namespace A167350.P17818793262084674279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165831 (n + 1) : ℚ) * (A167302 (n + 1) : ℚ)

end

end A167350.P17818793262084674279

namespace A167350

/-- `A003959(n+1)/A165831(n+1)*A167302(n+1)` -/
def P17818793262084674279.Spec : Prop :=
  ∀ n, P17818793262084674279.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P10197141925739572917

`A003959(n+1)/A166590(n+1)*A167355(n+1)`
-/

namespace A167350.P10197141925739572917
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167355 (n + 1) : ℚ)

end

end A167350.P10197141925739572917

namespace A167350

/-- `A003959(n+1)/A166590(n+1)*A167355(n+1)` -/
def P10197141925739572917.Spec : Prop :=
  ∀ n, P10197141925739572917.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P14595607443521810445

`A003959(n+1)/A166591(n+1)*A167357(n+1)`
-/

namespace A167350.P14595607443521810445
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A166591 (n + 1) : ℚ) * (A167357 (n + 1) : ℚ)

end

end A167350.P14595607443521810445

namespace A167350

/-- `A003959(n+1)/A166591(n+1)*A167357(n+1)` -/
def P14595607443521810445.Spec : Prop :=
  ∀ n, P14595607443521810445.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P7351707714011689919

`A003959(n+1)²/A166643(n+1)*A167295(n+1)`
-/

namespace A167350.P7351707714011689919
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) ^ 2 : ℚ) / (A166643 (n + 1) : ℚ) * (A167295 (n + 1) : ℚ)

end

end A167350.P7351707714011689919

namespace A167350

/-- `A003959(n+1)²/A166643(n+1)*A167295(n+1)` -/
def P7351707714011689919.Spec : Prop :=
  ∀ n, P7351707714011689919.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P2470992843204435272

`A003959(n+1)²/A166645(n+1)*A167297(n+1)`
-/

namespace A167350.P2470992843204435272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) ^ 2 : ℚ) / (A166645 (n + 1) : ℚ) * (A167297 (n + 1) : ℚ)

end

end A167350.P2470992843204435272

namespace A167350

/-- `A003959(n+1)²/A166645(n+1)*A167297(n+1)` -/
def P2470992843204435272.Spec : Prop :=
  ∀ n, P2470992843204435272.a n = (A167350 (n + 1) : ℚ)

end A167350

/-! ## A167350.P9888994105278716130

`A003959(n+1)²/A166647(n+1)*A167299(n+1)`
-/

namespace A167350.P9888994105278716130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) ^ 2 : ℚ) / (A166647 (n + 1) : ℚ) * (A167299 (n + 1) : ℚ)

end

end A167350.P9888994105278716130

namespace A167350

/-- `A003959(n+1)²/A166647(n+1)*A167299(n+1)` -/
def P9888994105278716130.Spec : Prop :=
  ∀ n, P9888994105278716130.a n = (A167350 (n + 1) : ℚ)

end A167350

/-!
# A167351: Totally multiplicative sequence with a(p) = (p+1)*(p+2) = p^2+3p+2 for prime p.

The programs for A167351, the canonical program `A167351.P2583603583113237971` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167351 has offset 1).

The definition of A167351 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003959, A166590, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167351.P2583603583113237971

`A003959(n+1)*A166590(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167351

/-- `A003959(n+1)*A166590(n+1)` -/
def P2583603583113237971.Spec : Prop :=
  ∀ n, P2583603583113237971.a n = A167351 (n + 1)

theorem P2583603583113237971.correct : P2583603583113237971.Spec := by
  intro n
  simp only [A167351, Nat.add_sub_cancel]

end A167351

/-! ## A167351.P14879674919397958101

`sqrt(A167358(1+n))*A003959(n+1)`
-/

namespace A167351.P14879674919397958101
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167358 (1 + n) : ℝ) * (A003959 (n + 1) : ℝ)

end

end A167351.P14879674919397958101

namespace A167351

/-- `sqrt(A167358(1+n))*A003959(n+1)` -/
def P14879674919397958101.Spec : Prop :=
  ∀ n, P14879674919397958101.a n = (A167351 (n + 1) : ℝ)

end A167351

/-! ## A167351.P6388641212556627079

`sqrt(A167349(n+1))*A166590(n+1)`
-/

namespace A167351.P6388641212556627079
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167349 (n + 1) : ℝ) * (A166590 (n + 1) : ℝ)

end

end A167351.P6388641212556627079

namespace A167351

/-- `sqrt(A167349(n+1))*A166590(n+1)` -/
def P6388641212556627079.Spec : Prop :=
  ∀ n, P6388641212556627079.a n = (A167351 (n + 1) : ℝ)

end A167351

/-! ## A167351.P2397210896713399611

`∑{d}[n+1, A003968(#)]*A166590(n+1)`
-/

namespace A167351.P2397210896713399611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), A003968 d) * A166590 (n + 1)

end

end A167351.P2397210896713399611

namespace A167351

/-- `∑{d}[n+1, A003968(#)]*A166590(n+1)` -/
def P2397210896713399611.Spec : Prop :=
  ∀ n, P2397210896713399611.a n = A167351 (n + 1)

end A167351

/-! ## A167351.P17080730269228211523

`A167340(n+1)/(n+1)*A003959(n+1)`
-/

namespace A167351.P17080730269228211523
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167340 (n + 1) : ℚ) / (n + 1 : ℚ) * (A003959 (n + 1) : ℚ)

end

end A167351.P17080730269228211523

namespace A167351

/-- `A167340(n+1)/(n+1)*A003959(n+1)` -/
def P17080730269228211523.Spec : Prop :=
  ∀ n, P17080730269228211523.a n = (A167351 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P17080730269228211523.correct : P17080730269228211523.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A167351] [A167351.P17080730269228211523.a, A167351.P2583603583113237971.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A166590, A166590.P9721562619516484489.a, A167340, A167340.P3802847850510465819.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003958, A003958.P196685604458257440.a, A014963, A014963.P5975177236000282614.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A080304, A080304.P9910366703239988167.a, A120007, A120007.P17212889191585270917.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167351

/-! ## A167351.P14509505838488810491

`A167338(n+1)/(n+1)*A166590(n+1)`
-/

namespace A167351.P14509505838488810491
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167338 (n + 1) : ℚ) / (n + 1 : ℚ) * (A166590 (n + 1) : ℚ)

end

end A167351.P14509505838488810491

namespace A167351

/-- `A167338(n+1)/(n+1)*A166590(n+1)` -/
def P14509505838488810491.Spec : Prop :=
  ∀ n, P14509505838488810491.a n = (A167351 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P14509505838488810491.correct : P14509505838488810491.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A167351] [A167351.P14509505838488810491.a, A167351.P2583603583113237971.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A166590, A166590.P9721562619516484489.a, A167338, A167338.P16855439668138890439.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003958, A003958.P196685604458257440.a, A014963, A014963.P5975177236000282614.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A080304, A080304.P9910366703239988167.a, A120007, A120007.P17212889191585270917.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167351

/-! ## A167351.P2165266406855949930

`∏{d}[n+1, A000203(A014963(#))]*A166590(n+1)`
-/

namespace A167351.P2165266406855949930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ d ∈ Nat.divisors (f1 n), A000203 (A014963 d).toNat) * A166590 (n + 1)

end

end A167351.P2165266406855949930

namespace A167351

/-- `∏{d}[n+1, A000203(A014963(#))]*A166590(n+1)` -/
def P2165266406855949930.Spec : Prop :=
  ∀ n, P2165266406855949930.a n = A167351 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2165266406855949930.correct : P2165266406855949930.Spec := by
  sequence_tactic Tactics.offset_window_closers [A167351] [A167351.P2165266406855949930.f1, A167351.P2165266406855949930.a, A167351.P2583603583113237971.a] []

end A167351

/-! ## A167351.P6232986271159366079

`(A168066(n+1)+A168065(n+1))*A166590(n+1)`
-/

namespace A167351.P6232986271159366079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A168066 (n + 1) + A168065 (n + 1)) * A166590 (n + 1)

end

end A167351.P6232986271159366079

namespace A167351

/-- `(A168066(n+1)+A168065(n+1))*A166590(n+1)` -/
def P6232986271159366079.Spec : Prop :=
  ∀ n, P6232986271159366079.a n = A167351 (n + 1)

end A167351

/-! ## A167351.P7798156181204574602

`(A348029(n+1)+A000203(n+1))*A166590(n+1)`
-/

namespace A167351.P7798156181204574602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348029 (n + 1) + A000203 (n + 1)) * A166590 (n + 1)

end

end A167351.P7798156181204574602

namespace A167351

/-- `(A348029(n+1)+A000203(n+1))*A166590(n+1)` -/
def P7798156181204574602.Spec : Prop :=
  ∀ n, P7798156181204574602.a n = A167351 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7798156181204574602.correct : P7798156181204574602.Spec := by
  sequence_tactic Tactics.unfold_references [A167351] [A167351.P7798156181204574602.a, A167351.P2583603583113237971.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A166590, A166590.P9721562619516484489.a, A348029, A348029.P15301953817482989203.a, A003958, A003958.P196685604458257440.a, A014963, A014963.P5975177236000282614.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A080304, A080304.P9910366703239988167.a, A120007, A120007.P17212889191585270917.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a] {features := []}

end A167351

/-! ## A167351.P768433125835816397

`A003959(n+1)/A003958(n+1)*A167346(n+1)`
-/

namespace A167351.P768433125835816397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A167346 (n + 1) : ℚ)

end

end A167351.P768433125835816397

namespace A167351

/-- `A003959(n+1)/A003958(n+1)*A167346(n+1)` -/
def P768433125835816397.Spec : Prop :=
  ∀ n, P768433125835816397.a n = (A167351 (n + 1) : ℚ)

end A167351

/-! ## A167351.P15307059640625222441

`A003959(n+1)/A061142(n+1)*A167303(n+1)`
-/

namespace A167351.P15307059640625222441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167303 (n + 1) : ℚ)

end

end A167351.P15307059640625222441

namespace A167351

/-- `A003959(n+1)/A061142(n+1)*A167303(n+1)` -/
def P15307059640625222441.Spec : Prop :=
  ∀ n, P15307059640625222441.a n = (A167351 (n + 1) : ℚ)

end A167351

/-! ## A167351.P12155747722621279559

`A003959(n+1)/A165824(n+1)*A167304(n+1)`
-/

namespace A167351.P12155747722621279559
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167304 (n + 1) : ℚ)

end

end A167351.P12155747722621279559

namespace A167351

/-- `A003959(n+1)/A165824(n+1)*A167304(n+1)` -/
def P12155747722621279559.Spec : Prop :=
  ∀ n, P12155747722621279559.a n = (A167351 (n + 1) : ℚ)

end A167351

/-! ## A167351.P4225688805834551429

`A003959(n+1)/A165825(n+1)*A167305(n+1)`
-/

namespace A167351.P4225688805834551429
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167305 (n + 1) : ℚ)

end

end A167351.P4225688805834551429

namespace A167351

/-- `A003959(n+1)/A165825(n+1)*A167305(n+1)` -/
def P4225688805834551429.Spec : Prop :=
  ∀ n, P4225688805834551429.a n = (A167351 (n + 1) : ℚ)

end A167351

/-! ## A167351.P7979898891367413319

`A003959(n+1)/A165826(n+1)*A167306(n+1)`
-/

namespace A167351.P7979898891367413319
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167306 (n + 1) : ℚ)

end

end A167351.P7979898891367413319

namespace A167351

/-- `A003959(n+1)/A165826(n+1)*A167306(n+1)` -/
def P7979898891367413319.Spec : Prop :=
  ∀ n, P7979898891367413319.a n = (A167351 (n + 1) : ℚ)

end A167351

/-! ## A167351.P540886421325001924

`A003959(n+1)/A165827(n+1)*A167307(n+1)`
-/

namespace A167351.P540886421325001924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A167307 (n + 1) : ℚ)

end

end A167351.P540886421325001924

namespace A167351

/-- `A003959(n+1)/A165827(n+1)*A167307(n+1)` -/
def P540886421325001924.Spec : Prop :=
  ∀ n, P540886421325001924.a n = (A167351 (n + 1) : ℚ)

end A167351

/-! ## A167351.P9496783393156782873

`A003959(n+1)/A165828(n+1)*A167308(n+1)`
-/

namespace A167351.P9496783393156782873
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ) * (A167308 (n + 1) : ℚ)

end

end A167351.P9496783393156782873

namespace A167351

/-- `A003959(n+1)/A165828(n+1)*A167308(n+1)` -/
def P9496783393156782873.Spec : Prop :=
  ∀ n, P9496783393156782873.a n = (A167351 (n + 1) : ℚ)

end A167351

/-! ## A167351.P17550622479242623886

`A003959(n+1)/A165829(n+1)*A167309(n+1)`
-/

namespace A167351.P17550622479242623886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165829 (n + 1) : ℚ) * (A167309 (n + 1) : ℚ)

end

end A167351.P17550622479242623886

namespace A167351

/-- `A003959(n+1)/A165829(n+1)*A167309(n+1)` -/
def P17550622479242623886.Spec : Prop :=
  ∀ n, P17550622479242623886.a n = (A167351 (n + 1) : ℚ)

end A167351

/-! ## A167351.P12082614081972196170

`A003959(n+1)/A165830(n+1)*A167310(n+1)`
-/

namespace A167351.P12082614081972196170
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165830 (n + 1) : ℚ) * (A167310 (n + 1) : ℚ)

end

end A167351.P12082614081972196170

namespace A167351

/-- `A003959(n+1)/A165830(n+1)*A167310(n+1)` -/
def P12082614081972196170.Spec : Prop :=
  ∀ n, P12082614081972196170.a n = (A167351 (n + 1) : ℚ)

end A167351

/-! ## A167351.P4795790687270001724

`A003959(n+1)/A165831(n+1)*A167311(n+1)`
-/

namespace A167351.P4795790687270001724
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165831 (n + 1) : ℚ) * (A167311 (n + 1) : ℚ)

end

end A167351.P4795790687270001724

namespace A167351

/-- `A003959(n+1)/A165831(n+1)*A167311(n+1)` -/
def P4795790687270001724.Spec : Prop :=
  ∀ n, P4795790687270001724.a n = (A167351 (n + 1) : ℚ)

end A167351

/-! ## A167351.P5187980226264578946

`A003959(n+1)/A166591(n+1)*A167360(n+1)`
-/

namespace A167351.P5187980226264578946
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A166591 (n + 1) : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167351.P5187980226264578946

namespace A167351

/-- `A003959(n+1)/A166591(n+1)*A167360(n+1)` -/
def P5187980226264578946.Spec : Prop :=
  ∀ n, P5187980226264578946.a n = (A167351 (n + 1) : ℚ)

end A167351

/-!
# A167352: Totally multiplicative sequence with a(p) = (p+1)*(p-3) = p^2-2p-3 for prime p.

The programs for A167352, the canonical program `A167352.P11746959549573865569` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167352 has offset 1).

The definition of A167352 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003959, A166589, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167352.P11746959549573865569

`A003959(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167352

/-- `A003959(n+1)*A166589(n+1)` -/
def P11746959549573865569.Spec : Prop :=
  ∀ n, P11746959549573865569.a n = A167352 (n + 1)

theorem P11746959549573865569.correct : P11746959549573865569.Spec := by
  intro n
  simp only [A167352, Nat.add_sub_cancel]

end A167352

/-! ## A167352.P283176766342024251

`∑{d}[n+1, A003968(#)]*A166589(n+1)`
-/

namespace A167352.P283176766342024251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), A003968 d) * A166589 (n + 1)

end

end A167352.P283176766342024251

namespace A167352

/-- `∑{d}[n+1, A003968(#)]*A166589(n+1)` -/
def P283176766342024251.Spec : Prop :=
  ∀ n, P283176766342024251.a n = A167352 (n + 1)

end A167352

/-! ## A167352.P18285801399056895341

`(A348507(n+1)+1+n)*A166589(n+1)`
-/

namespace A167352.P18285801399056895341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348507 (n + 1) + 1 + (n : ℤ)) * A166589 (n + 1)

end

end A167352.P18285801399056895341

namespace A167352

/-- `(A348507(n+1)+1+n)*A166589(n+1)` -/
def P18285801399056895341.Spec : Prop :=
  ∀ n, P18285801399056895341.a n = A167352 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18285801399056895341.correct : P18285801399056895341.Spec := by
  sequence_tactic Tactics.unfold_references [A167352] [A167352.P18285801399056895341.a, A167352.P11746959549573865569.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A348507, A348507.P8468116905144779811.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a] {features := []}

end A167352

/-! ## A167352.P8586586611122101350

`(A348508(n+1)+2*(n+1))*A166589(n+1)`
-/

namespace A167352.P8586586611122101350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348508 (n + 1) + (2 * (n + 1) : ℤ)) * A166589 (n + 1)

end

end A167352.P8586586611122101350

namespace A167352

/-- `(A348508(n+1)+2*(n+1))*A166589(n+1)` -/
def P8586586611122101350.Spec : Prop :=
  ∀ n, P8586586611122101350.a n = A167352 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8586586611122101350.correct : P8586586611122101350.Spec := by
  sequence_tactic Tactics.unfold_references [A167352] [A167352.P8586586611122101350.a, A167352.P11746959549573865569.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A348508, A348508.P7080885370460745572.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a] {features := []}

end A167352

/-! ## A167352.P2059821900616798990

`∑{d}[n+1, #*A327564((n+1)/#)]*A166589(n+1)`
-/

namespace A167352.P2059821900616798990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A327564 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat) * A166589 (n + 1)

end

end A167352.P2059821900616798990

namespace A167352

/-- `∑{d}[n+1, #*A327564((n+1)/#)]*A166589(n+1)` -/
def P2059821900616798990.Spec : Prop :=
  ∀ n, P2059821900616798990.a n = A167352 (n + 1)

end A167352

/-! ## A167352.P5649396556200467457

`∏{d}[n+1, A000203(A014963(#))]*A166589(n+1)`
-/

namespace A167352.P5649396556200467457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ d ∈ Nat.divisors (f1 n), A000203 (A014963 d).toNat) * A166589 (n + 1)

end

end A167352.P5649396556200467457

namespace A167352

/-- `∏{d}[n+1, A000203(A014963(#))]*A166589(n+1)` -/
def P5649396556200467457.Spec : Prop :=
  ∀ n, P5649396556200467457.a n = A167352 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5649396556200467457.correct : P5649396556200467457.Spec := by
  sequence_tactic Tactics.offset_window_closers [A167352] [A167352.P5649396556200467457.f1, A167352.P5649396556200467457.a, A167352.P11746959549573865569.a] []

end A167352

/-! ## A167352.P13562474591732615990

`(A348029(n+1)+A000203(n+1))*A166589(n+1)`
-/

namespace A167352.P13562474591732615990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348029 (n + 1) + A000203 (n + 1)) * A166589 (n + 1)

end

end A167352.P13562474591732615990

namespace A167352

/-- `(A348029(n+1)+A000203(n+1))*A166589(n+1)` -/
def P13562474591732615990.Spec : Prop :=
  ∀ n, P13562474591732615990.a n = A167352 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13562474591732615990.correct : P13562474591732615990.Spec := by
  sequence_tactic Tactics.unfold_references [A167352] [A167352.P13562474591732615990.a, A167352.P11746959549573865569.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A348029, A348029.P15301953817482989203.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a] {features := []}

end A167352

/-! ## A167352.P3731562225079349944

`(A348732(n+1)+A034448(n+1))*A166589(n+1)`
-/

namespace A167352.P3731562225079349944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A348732 (n + 1) + A034448 (n + 1)) * A166589 (n + 1)

end

end A167352.P3731562225079349944

namespace A167352

/-- `(A348732(n+1)+A034448(n+1))*A166589(n+1)` -/
def P3731562225079349944.Spec : Prop :=
  ∀ n, P3731562225079349944.a n = A167352 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3731562225079349944.correct : P3731562225079349944.Spec := by
  sequence_tactic Tactics.unfold_references [A167352] [A167352.P3731562225079349944.a, A167352.P11746959549573865569.a] [A003959, A003959.P4118819690015594160.f1, A003959.P4118819690015594160.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A348732, A348732.P348791247222302933.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a] {features := []}

end A167352

/-! ## A167352.P468521147587111219

`A003959(n+1)/A003958(n+1)*A167347(n+1)`
-/

namespace A167352.P468521147587111219
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A167347 (n + 1) : ℚ)

end

end A167352.P468521147587111219

namespace A167352

/-- `A003959(n+1)/A003958(n+1)*A167347(n+1)` -/
def P468521147587111219.Spec : Prop :=
  ∀ n, P468521147587111219.a n = (A167352 (n + 1) : ℚ)

end A167352

/-! ## A167352.P16839712612301480431

`A003959(n+1)/A061142(n+1)*A167312(n+1)`
-/

namespace A167352.P16839712612301480431
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167352.P16839712612301480431

namespace A167352

/-- `A003959(n+1)/A061142(n+1)*A167312(n+1)` -/
def P16839712612301480431.Spec : Prop :=
  ∀ n, P16839712612301480431.a n = (A167352 (n + 1) : ℚ)

end A167352

/-! ## A167352.P15824781841354452681

`A003959(n+1)/A165824(n+1)*A167313(n+1)`
-/

namespace A167352.P15824781841354452681
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167352.P15824781841354452681

namespace A167352

/-- `A003959(n+1)/A165824(n+1)*A167313(n+1)` -/
def P15824781841354452681.Spec : Prop :=
  ∀ n, P15824781841354452681.a n = (A167352 (n + 1) : ℚ)

end A167352

/-! ## A167352.P12214457424242384202

`A003959(n+1)/A165825(n+1)*A167314(n+1)`
-/

namespace A167352.P12214457424242384202
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167352.P12214457424242384202

namespace A167352

/-- `A003959(n+1)/A165825(n+1)*A167314(n+1)` -/
def P12214457424242384202.Spec : Prop :=
  ∀ n, P12214457424242384202.a n = (A167352 (n + 1) : ℚ)

end A167352

/-! ## A167352.P15012275831059857011

`A003959(n+1)/A165826(n+1)*A167315(n+1)`
-/

namespace A167352.P15012275831059857011
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167315 (n + 1) : ℚ)

end

end A167352.P15012275831059857011

namespace A167352

/-- `A003959(n+1)/A165826(n+1)*A167315(n+1)` -/
def P15012275831059857011.Spec : Prop :=
  ∀ n, P15012275831059857011.a n = (A167352 (n + 1) : ℚ)

end A167352

/-! ## A167352.P8714768092608052048

`A003959(n+1)/A165827(n+1)*A167316(n+1)`
-/

namespace A167352.P8714768092608052048
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A167316 (n + 1) : ℚ)

end

end A167352.P8714768092608052048

namespace A167352

/-- `A003959(n+1)/A165827(n+1)*A167316(n+1)` -/
def P8714768092608052048.Spec : Prop :=
  ∀ n, P8714768092608052048.a n = (A167352 (n + 1) : ℚ)

end A167352

/-! ## A167352.P12226004790535472034

`A003959(n+1)/A165828(n+1)*A167317(n+1)`
-/

namespace A167352.P12226004790535472034
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ) * (A167317 (n + 1) : ℚ)

end

end A167352.P12226004790535472034

namespace A167352

/-- `A003959(n+1)/A165828(n+1)*A167317(n+1)` -/
def P12226004790535472034.Spec : Prop :=
  ∀ n, P12226004790535472034.a n = (A167352 (n + 1) : ℚ)

end A167352

/-! ## A167352.P2556977695562523942

`A003959(n+1)/A165829(n+1)*A167318(n+1)`
-/

namespace A167352.P2556977695562523942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165829 (n + 1) : ℚ) * (A167318 (n + 1) : ℚ)

end

end A167352.P2556977695562523942

namespace A167352

/-- `A003959(n+1)/A165829(n+1)*A167318(n+1)` -/
def P2556977695562523942.Spec : Prop :=
  ∀ n, P2556977695562523942.a n = (A167352 (n + 1) : ℚ)

end A167352

/-! ## A167352.P3156201187356965768

`A003959(n+1)/A165830(n+1)*A167319(n+1)`
-/

namespace A167352.P3156201187356965768
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165830 (n + 1) : ℚ) * (A167319 (n + 1) : ℚ)

end

end A167352.P3156201187356965768

namespace A167352

/-- `A003959(n+1)/A165830(n+1)*A167319(n+1)` -/
def P3156201187356965768.Spec : Prop :=
  ∀ n, P3156201187356965768.a n = (A167352 (n + 1) : ℚ)

end A167352

/-! ## A167352.P14012071397381192270

`A003959(n+1)/A165831(n+1)*A167320(n+1)`
-/

namespace A167352.P14012071397381192270
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165831 (n + 1) : ℚ) * (A167320 (n + 1) : ℚ)

end

end A167352.P14012071397381192270

namespace A167352

/-- `A003959(n+1)/A165831(n+1)*A167320(n+1)` -/
def P14012071397381192270.Spec : Prop :=
  ∀ n, P14012071397381192270.a n = (A167352 (n + 1) : ℚ)

end A167352

/-! ## A167352.P8473349440074082131

`A003959(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167352.P8473349440074082131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167352.P8473349440074082131

namespace A167352

/-- `A003959(n+1)/A166590(n+1)*A167359(n+1)` -/
def P8473349440074082131.Spec : Prop :=
  ∀ n, P8473349440074082131.a n = (A167352 (n + 1) : ℚ)

end A167352

/-!
# A167353: Totally multiplicative sequence with a(p) = (p+1)*(p+3) = p^2+4p+3 for prime p.

The programs for A167353, there is no canonical definition to state claims against.
-/

/-! ## A167353.P4667646287537390970

`A003959(n+1)*A166591(n+1)`
-/

namespace A167353.P4667646287537390970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (n + 1) * A166591 (n + 1)

end

end A167353.P4667646287537390970

/-! ## A167353.P3608015451114123741

`sqrt(A167363(n+1))*A003959(n+1)`
-/

namespace A167353.P3608015451114123741
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167363 (n + 1) : ℝ) * (A003959 (n + 1) : ℝ)

end

end A167353.P3608015451114123741

/-! ## A167353.P7605363135910053884

`A003959(n+1)/A003958(n+1)*A109624(n+1)`
-/

namespace A167353.P7605363135910053884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A109624 (n + 1) : ℚ)

end

end A167353.P7605363135910053884

/-! ## A167353.P9900871833149899996

`A003959(n+1)/A061142(n+1)*A167321(n+1)`
-/

namespace A167353.P9900871833149899996
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167321 (n + 1) : ℚ)

end

end A167353.P9900871833149899996

/-! ## A167353.P15570100048740354893

`A003959(n+1)/A165824(n+1)*A167322(n+1)`
-/

namespace A167353.P15570100048740354893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167322 (n + 1) : ℚ)

end

end A167353.P15570100048740354893

/-! ## A167353.P3942841499196982903

`A003959(n+1)/A165825(n+1)*A167323(n+1)`
-/

namespace A167353.P3942841499196982903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167323 (n + 1) : ℚ)

end

end A167353.P3942841499196982903

/-! ## A167353.P10806745240585800951

`A003959(n+1)/A165828(n+1)*A167326(n+1)`
-/

namespace A167353.P10806745240585800951
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ) * (A167326 (n + 1) : ℚ)

end

end A167353.P10806745240585800951

/-! ## A167353.P13005462726882807125

`A003959(n+1)/A165831(n+1)*A167329(n+1)`
-/

namespace A167353.P13005462726882807125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A165831 (n + 1) : ℚ) * (A167329 (n + 1) : ℚ)

end

end A167353.P13005462726882807125

/-! ## A167353.P962554873323854410

`A003959(n+1)/A166590(n+1)*A167360(n+1)`
-/

namespace A167353.P962554873323854410
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167353.P962554873323854410

/-! ## A167353.P14080027301960977871

`A166645(n+1)/A165866(n+1)*A167328(n+1)`
-/

namespace A167353.P14080027301960977871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166645 (n + 1) : ℚ) / (A165866 (n + 1) : ℚ) * (A167328 (n + 1) : ℚ)

end

end A167353.P14080027301960977871

/-! ## A167353.P17183504656114330541

`gcd(A167321(n+1), A167326(n+1))*A003959(n+1)`
-/

namespace A167353.P17183504656114330541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A167321 (n + 1)) (A167326 (n + 1)) : ℤ) * A003959 (n + 1)

end

end A167353.P17183504656114330541

/-! ## A167353.P16524873828489177077

`gcd(A167323(n+1), A167328(n+1))*A003959(n+1)`
-/

namespace A167353.P16524873828489177077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A167323 (n + 1)) (A167328 (n + 1)) : ℤ) * A003959 (n + 1)

end

end A167353.P16524873828489177077

/-! ## A167353.P5838934456925858424

`A003959(n+1)²/A166645(n+1)*A167324(n+1)`
-/

namespace A167353.P5838934456925858424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) ^ 2 : ℚ) / (A166645 (n + 1) : ℚ) * (A167324 (n + 1) : ℚ)

end

end A167353.P5838934456925858424

/-! ## A167353.P421325375753018866

`A003959(n+1)²/A166650(n+1)*A167329(n+1)`
-/

namespace A167353.P421325375753018866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) ^ 2 : ℚ) / (A166650 (n + 1) : ℚ) * (A167329 (n + 1) : ℚ)

end

end A167353.P421325375753018866

/-! ## A167353.P18268285501289251588

`A003959(n+1)/A003959(A061142(n+1))*A167322(n+1)`
-/

namespace A167353.P18268285501289251588
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 (n + 1) : ℚ) / (A003959 (A061142 (n + 1)).toNat : ℚ) * (A167322 (n + 1) : ℚ)

end

end A167353.P18268285501289251588

/-! ## A167353.P2183798081676591611

`A003959((n+1)²)/A166645(n+1)*A167324(n+1)`
-/

namespace A167353.P2183798081676591611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 ((n + 1) ^ 2) : ℚ) / (A166645 (n + 1) : ℚ) * (A167324 (n + 1) : ℚ)

end

end A167353.P2183798081676591611

/-! ## A167353.P15300995514445285364

`A003959((n+1)²)/A166650(n+1)*A167329(n+1)`
-/

namespace A167353.P15300995514445285364
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003959 ((n + 1) ^ 2) : ℚ) / (A166650 (n + 1) : ℚ) * (A167329 (n + 1) : ℚ)

end

end A167353.P15300995514445285364

/-!
# A167354: Totally multiplicative sequence with a(p) = (p-2)^2 = p^2-4p+4 for prime p.

The programs for A167354, the canonical program `A167354.P13081332751895378008` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167354 has offset 1).

The definition of A167354 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166586, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167354.P13081332751895378008

`A166586(n+1)²`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167354

/-- `A166586(n+1)²` -/
def P13081332751895378008.Spec : Prop :=
  ∀ n, P13081332751895378008.a n = A167354 (n + 1)

theorem P13081332751895378008.correct : P13081332751895378008.Spec := by
  intro n
  simp only [A167354, Nat.add_sub_cancel]

end A167354

/-! ## A167354.P9270635201356385164

`A166586(1+n)^2`
-/

namespace A167354.P9270635201356385164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166586 (1 + n) ^ 2

end

end A167354.P9270635201356385164

namespace A167354

/-- `A166586(1+n)^2` -/
def P9270635201356385164.Spec : Prop :=
  ∀ n, P9270635201356385164.a n = A167354 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P9270635201356385164.correct : P9270635201356385164.Spec := by
  sequence_tactic Tactics.unfold_ring [A167354] [A167354.P9270635201356385164.a, A167354.P13081332751895378008.a] []

end A167354

/-! ## A167354.P6546738700401201406

`(A167339(1+n)/(n+1))²`
-/

namespace A167354.P6546738700401201406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167339 (1 + n) : ℚ) / (n + 1 : ℚ)) ^ 2

end

end A167354.P6546738700401201406

namespace A167354

/-- `(A167339(1+n)/(n+1))²` -/
def P6546738700401201406.Spec : Prop :=
  ∀ n, P6546738700401201406.a n = (A167354 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P6546738700401201406.correct : P6546738700401201406.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A167354] [A167354.P6546738700401201406.a, A167354.P13081332751895378008.a] [A166586, A166586.P14911084209555858703.f1, A166586.P14911084209555858703.a, A167339, A167339.P17538192624040358396.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A167354

/-! ## A167354.P5777926445712332704

`∏{d}[n+1, (2-A014963(#))²]`
-/

namespace A167354.P5777926445712332704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), (2 - A014963 d) ^ 2

end

end A167354.P5777926445712332704

namespace A167354

/-- `∏{d}[n+1, (2-A014963(#))²]` -/
def P5777926445712332704.Spec : Prop :=
  ∀ n, P5777926445712332704.a n = A167354 (n + 1)

end A167354

/-! ## A167354.P2995035379699386667

`A000290(A166586(1+n))`
-/

namespace A167354.P2995035379699386667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A166586 (1 + n)).toNat

end

end A167354.P2995035379699386667

namespace A167354

/-- `A000290(A166586(1+n))` -/
def P2995035379699386667.Spec : Prop :=
  ∀ n, P2995035379699386667.a n = A167354 (n + 1)

end A167354

/-! ## A167354.P886522939355096908

`(A167345(n+1)/A003958(n+1))²`
-/

namespace A167354.P886522939355096908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167345 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ)) ^ 2

end

end A167354.P886522939355096908

namespace A167354

/-- `(A167345(n+1)/A003958(n+1))²` -/
def P886522939355096908.Spec : Prop :=
  ∀ n, P886522939355096908.a n = (A167354 (n + 1) : ℚ)

end A167354

/-! ## A167354.P13171843372605516119

`(A167350(n+1)/A003959(n+1))²`
-/

namespace A167354.P13171843372605516119
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167350 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ)) ^ 2

end

end A167354.P13171843372605516119

namespace A167354

/-- `(A167350(n+1)/A003959(n+1))²` -/
def P13171843372605516119.Spec : Prop :=
  ∀ n, P13171843372605516119.a n = (A167354 (n + 1) : ℚ)

end A167354

/-! ## A167354.P12718513058031351498

`(A167294(n+1)/A061142(n+1))²`
-/

namespace A167354.P12718513058031351498
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167294 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)) ^ 2

end

end A167354.P12718513058031351498

namespace A167354

/-- `(A167294(n+1)/A061142(n+1))²` -/
def P12718513058031351498.Spec : Prop :=
  ∀ n, P12718513058031351498.a n = (A167354 (n + 1) : ℚ)

end A167354

/-! ## A167354.P2912654839737302639

`(A167295(n+1)/A079065(n+1))²`
-/

namespace A167354.P2912654839737302639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167295 (n + 1) : ℚ) / (A079065 (n + 1) : ℚ)) ^ 2

end

end A167354.P2912654839737302639

namespace A167354

/-- `(A167295(n+1)/A079065(n+1))²` -/
def P2912654839737302639.Spec : Prop :=
  ∀ n, P2912654839737302639.a n = (A167354 (n + 1) : ℚ)

end A167354

/-! ## A167354.P13353475592537976652

`A167294(n+1)²/A165825(n+1)`
-/

namespace A167354.P13353475592537976652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167294 (n + 1) ^ 2 : ℚ) / (A165825 (n + 1) : ℚ)

end

end A167354.P13353475592537976652

namespace A167354

/-- `A167294(n+1)²/A165825(n+1)` -/
def P13353475592537976652.Spec : Prop :=
  ∀ n, P13353475592537976652.a n = (A167354 (n + 1) : ℚ)

end A167354

/-! ## A167354.P10488149249731848611

`(A167295(n+1)/A165824(n+1))²`
-/

namespace A167354.P10488149249731848611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167295 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ)) ^ 2

end

end A167354.P10488149249731848611

namespace A167354

/-- `(A167295(n+1)/A165824(n+1))²` -/
def P10488149249731848611.Spec : Prop :=
  ∀ n, P10488149249731848611.a n = (A167354 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10488149249731848611.correct : P10488149249731848611.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167354] [A167354.P10488149249731848611.a, A167354.P13081332751895378008.a] [A165824, A165824.P4759849129403630457.a, A166586, A166586.P14911084209555858703.f1, A166586.P14911084209555858703.a, A167295, A167295.P13206562216047799824.a, A000244, A000244.P17162167222172810417.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A167354

/-! ## A167354.P6604481117371705624

`(A167296(n+1)/A165825(n+1))²`
-/

namespace A167354.P6604481117371705624
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167296 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ)) ^ 2

end

end A167354.P6604481117371705624

namespace A167354

/-- `(A167296(n+1)/A165825(n+1))²` -/
def P6604481117371705624.Spec : Prop :=
  ∀ n, P6604481117371705624.a n = (A167354 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6604481117371705624.correct : P6604481117371705624.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167354] [A167354.P6604481117371705624.a, A167354.P13081332751895378008.a] [A165825, A165825.P13849165785140245908.a, A166586, A166586.P14911084209555858703.f1, A166586.P14911084209555858703.a, A167296, A167296.P13875685190120444450.a, A000302, A000302.P5166485833484575275.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A167354

/-! ## A167354.P12949973060722811398

`(A167297(n+1)/A165826(n+1))²`
-/

namespace A167354.P12949973060722811398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167297 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ)) ^ 2

end

end A167354.P12949973060722811398

namespace A167354

/-- `(A167297(n+1)/A165826(n+1))²` -/
def P12949973060722811398.Spec : Prop :=
  ∀ n, P12949973060722811398.a n = (A167354 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12949973060722811398.correct : P12949973060722811398.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167354] [A167354.P12949973060722811398.a, A167354.P13081332751895378008.a] [A165826, A165826.P17731145702728149685.a, A166586, A166586.P14911084209555858703.f1, A166586.P14911084209555858703.a, A167297, A167297.P13532023426897284505.a, A000351, A000351.P3157381177678935815.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A167354

/-! ## A167354.P8818432907190777142

`(A167298(n+1)/A165827(n+1))²`
-/

namespace A167354.P8818432907190777142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167298 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ)) ^ 2

end

end A167354.P8818432907190777142

namespace A167354

/-- `(A167298(n+1)/A165827(n+1))²` -/
def P8818432907190777142.Spec : Prop :=
  ∀ n, P8818432907190777142.a n = (A167354 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8818432907190777142.correct : P8818432907190777142.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167354] [A167354.P8818432907190777142.a, A167354.P13081332751895378008.a] [A165827, A165827.P4021865755216149742.a, A166586, A166586.P14911084209555858703.f1, A166586.P14911084209555858703.a, A167298, A167298.P7720321459380714383.a, A000400, A000400.P10889281521385558416.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A167354

/-! ## A167354.P6141873689225239113

`(A167299(n+1)/A165828(n+1))²`
-/

namespace A167354.P6141873689225239113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167299 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ)) ^ 2

end

end A167354.P6141873689225239113

namespace A167354

/-- `(A167299(n+1)/A165828(n+1))²` -/
def P6141873689225239113.Spec : Prop :=
  ∀ n, P6141873689225239113.a n = (A167354 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6141873689225239113.correct : P6141873689225239113.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167354] [A167354.P6141873689225239113.a, A167354.P13081332751895378008.a] [A165828, A165828.P4152720861513737696.a, A166586, A166586.P14911084209555858703.f1, A166586.P14911084209555858703.a, A167299, A167299.P13735396666551431878.a, A000420, A000420.P3695589171832359676.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A167354

/-! ## A167354.P6842176388492995292

`(A167300(n+1)/A165829(n+1))²`
-/

namespace A167354.P6842176388492995292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167300 (n + 1) : ℚ) / (A165829 (n + 1) : ℚ)) ^ 2

end

end A167354.P6842176388492995292

namespace A167354

/-- `(A167300(n+1)/A165829(n+1))²` -/
def P6842176388492995292.Spec : Prop :=
  ∀ n, P6842176388492995292.a n = (A167354 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6842176388492995292.correct : P6842176388492995292.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167354] [A167354.P6842176388492995292.a, A167354.P13081332751895378008.a] [A165829, A165829.P9254517341196850222.a, A166586, A166586.P14911084209555858703.f1, A166586.P14911084209555858703.a, A167300, A167300.P9508345572658895137.a, A001018, A001018.P5588564631493008987.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A167354

/-! ## A167354.P6746440276763857022

`(A167301(n+1)/A165830(n+1))²`
-/

namespace A167354.P6746440276763857022
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167301 (n + 1) : ℚ) / (A165830 (n + 1) : ℚ)) ^ 2

end

end A167354.P6746440276763857022

namespace A167354

/-- `(A167301(n+1)/A165830(n+1))²` -/
def P6746440276763857022.Spec : Prop :=
  ∀ n, P6746440276763857022.a n = (A167354 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6746440276763857022.correct : P6746440276763857022.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167354] [A167354.P6746440276763857022.a, A167354.P13081332751895378008.a] [A165830, A165830.P8080473799805907904.a, A166586, A166586.P14911084209555858703.f1, A166586.P14911084209555858703.a, A167301, A167301.P17273096670180522839.a, A001019, A001019.P4632907595368420400.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A167354

/-! ## A167354.P6240380479323200193

`(A167302(n+1)/A165831(n+1))²`
-/

namespace A167354.P6240380479323200193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167302 (n + 1) : ℚ) / (A165831 (n + 1) : ℚ)) ^ 2

end

end A167354.P6240380479323200193

namespace A167354

/-- `(A167302(n+1)/A165831(n+1))²` -/
def P6240380479323200193.Spec : Prop :=
  ∀ n, P6240380479323200193.a n = (A167354 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6240380479323200193.correct : P6240380479323200193.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167354] [A167354.P6240380479323200193.a, A167354.P13081332751895378008.a] [A165831, A165831.P18296274249843642018.a, A166586, A166586.P14911084209555858703.f1, A166586.P14911084209555858703.a, A167302, A167302.P478153043190130814.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A011557, A011557.P11220211478167790856.a, A014963, A014963.P5975177236000282614.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a]

end A167354

/-! ## A167354.P17467059246522574484

`(A167355(n+1)/A166590(n+1))²`
-/

namespace A167354.P17467059246522574484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167355 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ)) ^ 2

end

end A167354.P17467059246522574484

namespace A167354

/-- `(A167355(n+1)/A166590(n+1))²` -/
def P17467059246522574484.Spec : Prop :=
  ∀ n, P17467059246522574484.a n = (A167354 (n + 1) : ℚ)

end A167354

/-! ## A167354.P609749921370011438

`(A167357(n+1)/A166591(n+1))²`
-/

namespace A167354.P609749921370011438
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167357 (n + 1) : ℚ) / (A166591 (n + 1) : ℚ)) ^ 2

end

end A167354.P609749921370011438

namespace A167354

/-- `(A167357(n+1)/A166591(n+1))²` -/
def P609749921370011438.Spec : Prop :=
  ∀ n, P609749921370011438.a n = (A167354 (n + 1) : ℚ)

end A167354

/-!
# A167355: Totally multiplicative sequence with a(p) = (p-2)*(p+2) = p^2-4 for prime p.

The programs for A167355, the canonical program `A167355.P16103125878729455081` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167355 has offset 1).

The definition of A167355 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166586, A166590, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167355.P16103125878729455081

`A166586(n+1)*A166590(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167355

/-- `A166586(n+1)*A166590(n+1)` -/
def P16103125878729455081.Spec : Prop :=
  ∀ n, P16103125878729455081.a n = A167355 (n + 1)

theorem P16103125878729455081.correct : P16103125878729455081.Spec := by
  intro n
  simp only [A167355, Nat.add_sub_cancel]

end A167355

/-! ## A167355.P17537262342797255645

`sqrt(A167354(n+1))*A166590(n+1)`
-/

namespace A167355.P17537262342797255645
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167354 (n + 1) : ℝ) * (A166590 (n + 1) : ℝ)

end

end A167355.P17537262342797255645

namespace A167355

/-- `sqrt(A167354(n+1))*A166590(n+1)` -/
def P17537262342797255645.Spec : Prop :=
  ∀ n, P17537262342797255645.a n = (A167355 (n + 1) : ℝ)

end A167355

/-! ## A167355.P10482097091164224005

`sqrt(A167354(n+1)*A167358(n+1))`
-/

namespace A167355.P10482097091164224005
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167354 (n + 1) * A167358 (n + 1) : ℝ)

end

end A167355.P10482097091164224005

namespace A167355

/-- `sqrt(A167354(n+1)*A167358(n+1))` -/
def P10482097091164224005.Spec : Prop :=
  ∀ n, P10482097091164224005.a n = (A167355 (n + 1) : ℝ)

end A167355

/-! ## A167355.P3584176630856219039

`A166586(n+1)/A003958(n+1)*A167346(n+1)`
-/

namespace A167355.P3584176630856219039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166586 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A167346 (n + 1) : ℚ)

end

end A167355.P3584176630856219039

namespace A167355

/-- `A166586(n+1)/A003958(n+1)*A167346(n+1)` -/
def P3584176630856219039.Spec : Prop :=
  ∀ n, P3584176630856219039.a n = (A167355 (n + 1) : ℚ)

end A167355

/-! ## A167355.P13828349335327463203

`A166590(n+1)/A003959(n+1)*A167350(n+1)`
-/

namespace A167355.P13828349335327463203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167350 (n + 1) : ℚ)

end

end A167355.P13828349335327463203

namespace A167355

/-- `A166590(n+1)/A003959(n+1)*A167350(n+1)` -/
def P13828349335327463203.Spec : Prop :=
  ∀ n, P13828349335327463203.a n = (A167355 (n + 1) : ℚ)

end A167355

/-! ## A167355.P16767529542508006043

`A167339(n+1)/A167340(n+1)*A167358(n+1)`
-/

namespace A167355.P16767529542508006043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167339 (n + 1) : ℚ) / (A167340 (n + 1) : ℚ) * (A167358 (n + 1) : ℚ)

end

end A167355.P16767529542508006043

namespace A167355

/-- `A167339(n+1)/A167340(n+1)*A167358(n+1)` -/
def P16767529542508006043.Spec : Prop :=
  ∀ n, P16767529542508006043.a n = (A167355 (n + 1) : ℚ)

end A167355

/-! ## A167355.P2868557207790378108

`A167340(n+1)/A167342(n+1)*A167357(n+1)`
-/

namespace A167355.P2868557207790378108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167340 (n + 1) : ℚ) / (A167342 (n + 1) : ℚ) * (A167357 (n + 1) : ℚ)

end

end A167355.P2868557207790378108

namespace A167355

/-- `A167340(n+1)/A167342(n+1)*A167357(n+1)` -/
def P2868557207790378108.Spec : Prop :=
  ∀ n, P2868557207790378108.a n = (A167355 (n + 1) : ℚ)

end A167355

/-! ## A167355.P12378040413827068168

`A167339(n+1)/A167342(n+1)*A167360(n+1)`
-/

namespace A167355.P12378040413827068168
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167339 (n + 1) : ℚ) / (A167342 (n + 1) : ℚ) * (A167360 (n + 1) : ℚ)

end

end A167355.P12378040413827068168

namespace A167355

/-- `A167339(n+1)/A167342(n+1)*A167360(n+1)` -/
def P12378040413827068168.Spec : Prop :=
  ∀ n, P12378040413827068168.a n = (A167355 (n + 1) : ℚ)

end A167355

/-!
# A167356: Totally multiplicative sequence with a(p) = (p-2)*(p-3) = p^2-5p+6 for prime p.

The programs for A167356, the canonical program `A167356.P16659837918283053024` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167356 has offset 1).

The definition of A167356 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166586, A166589, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167356.P16659837918283053024

`A166586(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167356

/-- `A166586(n+1)*A166589(n+1)` -/
def P16659837918283053024.Spec : Prop :=
  ∀ n, P16659837918283053024.a n = A167356 (n + 1)

theorem P16659837918283053024.correct : P16659837918283053024.Spec := by
  intro n
  simp only [A167356, Nat.add_sub_cancel]

end A167356

/-! ## A167356.P17070774025480201715

`sqrt(A167361(n+1))*A166586(n+1)`
-/

namespace A167356.P17070774025480201715
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167361 (n + 1) : ℝ) * (A166586 (n + 1) : ℝ)

end

end A167356.P17070774025480201715

namespace A167356

/-- `sqrt(A167361(n+1))*A166586(n+1)` -/
def P17070774025480201715.Spec : Prop :=
  ∀ n, P17070774025480201715.a n = (A167356 (n + 1) : ℝ)

end A167356

/-! ## A167356.P545706905704336867

`sqrt(A167354(n+1)*A167361(n+1))`
-/

namespace A167356.P545706905704336867
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167354 (n + 1) * A167361 (n + 1) : ℝ)

end

end A167356.P545706905704336867

namespace A167356

/-- `sqrt(A167354(n+1)*A167361(n+1))` -/
def P545706905704336867.Spec : Prop :=
  ∀ n, P545706905704336867.a n = (A167356 (n + 1) : ℝ)

end A167356

/-! ## A167356.P2622931745014292279

`A166586(n+1)/A003958(n+1)*A167347(n+1)`
-/

namespace A167356.P2622931745014292279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166586 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A167347 (n + 1) : ℚ)

end

end A167356.P2622931745014292279

namespace A167356

/-- `A166586(n+1)/A003958(n+1)*A167347(n+1)` -/
def P2622931745014292279.Spec : Prop :=
  ∀ n, P2622931745014292279.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P6612382739015786146

`A166589(n+1)/A061142(n+1)*A167294(n+1)`
-/

namespace A167356.P6612382739015786146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167294 (n + 1) : ℚ)

end

end A167356.P6612382739015786146

namespace A167356

/-- `A166589(n+1)/A061142(n+1)*A167294(n+1)` -/
def P6612382739015786146.Spec : Prop :=
  ∀ n, P6612382739015786146.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P597031093205971866

`A166589(n+1)/A165824(n+1)*A167295(n+1)`
-/

namespace A167356.P597031093205971866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167295 (n + 1) : ℚ)

end

end A167356.P597031093205971866

namespace A167356

/-- `A166589(n+1)/A165824(n+1)*A167295(n+1)` -/
def P597031093205971866.Spec : Prop :=
  ∀ n, P597031093205971866.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P13953875186514960655

`A166589(n+1)/A165825(n+1)*A167296(n+1)`
-/

namespace A167356.P13953875186514960655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167296 (n + 1) : ℚ)

end

end A167356.P13953875186514960655

namespace A167356

/-- `A166589(n+1)/A165825(n+1)*A167296(n+1)` -/
def P13953875186514960655.Spec : Prop :=
  ∀ n, P13953875186514960655.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P9213191030197188964

`A166589(n+1)/A165826(n+1)*A167297(n+1)`
-/

namespace A167356.P9213191030197188964
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167297 (n + 1) : ℚ)

end

end A167356.P9213191030197188964

namespace A167356

/-- `A166589(n+1)/A165826(n+1)*A167297(n+1)` -/
def P9213191030197188964.Spec : Prop :=
  ∀ n, P9213191030197188964.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P17157911767977111087

`A166589(n+1)/A165827(n+1)*A167298(n+1)`
-/

namespace A167356.P17157911767977111087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A167298 (n + 1) : ℚ)

end

end A167356.P17157911767977111087

namespace A167356

/-- `A166589(n+1)/A165827(n+1)*A167298(n+1)` -/
def P17157911767977111087.Spec : Prop :=
  ∀ n, P17157911767977111087.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P16644740331551776209

`A166589(n+1)/A165828(n+1)*A167299(n+1)`
-/

namespace A167356.P16644740331551776209
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ) * (A167299 (n + 1) : ℚ)

end

end A167356.P16644740331551776209

namespace A167356

/-- `A166589(n+1)/A165828(n+1)*A167299(n+1)` -/
def P16644740331551776209.Spec : Prop :=
  ∀ n, P16644740331551776209.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P7329181659951264813

`A166589(n+1)/A165829(n+1)*A167300(n+1)`
-/

namespace A167356.P7329181659951264813
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A165829 (n + 1) : ℚ) * (A167300 (n + 1) : ℚ)

end

end A167356.P7329181659951264813

namespace A167356

/-- `A166589(n+1)/A165829(n+1)*A167300(n+1)` -/
def P7329181659951264813.Spec : Prop :=
  ∀ n, P7329181659951264813.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P1395227124908773657

`A166589(n+1)/A165830(n+1)*A167301(n+1)`
-/

namespace A167356.P1395227124908773657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A165830 (n + 1) : ℚ) * (A167301 (n + 1) : ℚ)

end

end A167356.P1395227124908773657

namespace A167356

/-- `A166589(n+1)/A165830(n+1)*A167301(n+1)` -/
def P1395227124908773657.Spec : Prop :=
  ∀ n, P1395227124908773657.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P909444579792172925

`A166589(n+1)/A165831(n+1)*A167302(n+1)`
-/

namespace A167356.P909444579792172925
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A165831 (n + 1) : ℚ) * (A167302 (n + 1) : ℚ)

end

end A167356.P909444579792172925

namespace A167356

/-- `A166589(n+1)/A165831(n+1)*A167302(n+1)` -/
def P909444579792172925.Spec : Prop :=
  ∀ n, P909444579792172925.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P6624991288147895683

`A166586(n+1)/A165824(n+1)*A167313(n+1)`
-/

namespace A167356.P6624991288147895683
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166586 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167356.P6624991288147895683

namespace A167356

/-- `A166586(n+1)/A165824(n+1)*A167313(n+1)` -/
def P6624991288147895683.Spec : Prop :=
  ∀ n, P6624991288147895683.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P7003766325313704667

`A166586(n+1)/A165825(n+1)*A167314(n+1)`
-/

namespace A167356.P7003766325313704667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166586 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167356.P7003766325313704667

namespace A167356

/-- `A166586(n+1)/A165825(n+1)*A167314(n+1)` -/
def P7003766325313704667.Spec : Prop :=
  ∀ n, P7003766325313704667.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P1704247910841275969

`A166586(n+1)/A165826(n+1)*A167315(n+1)`
-/

namespace A167356.P1704247910841275969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166586 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167315 (n + 1) : ℚ)

end

end A167356.P1704247910841275969

namespace A167356

/-- `A166586(n+1)/A165826(n+1)*A167315(n+1)` -/
def P1704247910841275969.Spec : Prop :=
  ∀ n, P1704247910841275969.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P12234336238075990535

`A166586(n+1)/A165827(n+1)*A167316(n+1)`
-/

namespace A167356.P12234336238075990535
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166586 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A167316 (n + 1) : ℚ)

end

end A167356.P12234336238075990535

namespace A167356

/-- `A166586(n+1)/A165827(n+1)*A167316(n+1)` -/
def P12234336238075990535.Spec : Prop :=
  ∀ n, P12234336238075990535.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P6230644434008896115

`A166586(n+1)/A165828(n+1)*A167317(n+1)`
-/

namespace A167356.P6230644434008896115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166586 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ) * (A167317 (n + 1) : ℚ)

end

end A167356.P6230644434008896115

namespace A167356

/-- `A166586(n+1)/A165828(n+1)*A167317(n+1)` -/
def P6230644434008896115.Spec : Prop :=
  ∀ n, P6230644434008896115.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P10928921394240686566

`A166589(n+1)/A166590(n+1)*A167355(n+1)`
-/

namespace A167356.P10928921394240686566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167355 (n + 1) : ℚ)

end

end A167356.P10928921394240686566

namespace A167356

/-- `A166589(n+1)/A166590(n+1)*A167355(n+1)` -/
def P10928921394240686566.Spec : Prop :=
  ∀ n, P10928921394240686566.a n = (A167356 (n + 1) : ℚ)

end A167356

/-! ## A167356.P379718490180473290

`A166589(n+1)/A166591(n+1)*A167357(n+1)`
-/

namespace A167356.P379718490180473290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A166591 (n + 1) : ℚ) * (A167357 (n + 1) : ℚ)

end

end A167356.P379718490180473290

namespace A167356

/-- `A166589(n+1)/A166591(n+1)*A167357(n+1)` -/
def P379718490180473290.Spec : Prop :=
  ∀ n, P379718490180473290.a n = (A167356 (n + 1) : ℚ)

end A167356

/-!
# A167357: Totally multiplicative sequence with a(p) = (p-2)*(p+3) = p^2+p-6 for prime p.

The programs for A167357, there is no canonical definition to state claims against.
-/

/-! ## A167357.P14234690982125222039

`A166586(n+1)*A166591(n+1)`
-/

namespace A167357.P14234690982125222039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166586 (n + 1) * A166591 (n + 1)

end

end A167357.P14234690982125222039

/-! ## A167357.P11349341763162864909

`sqrt(A167363(n+1))*A166586(n+1)`
-/

namespace A167357.P11349341763162864909
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167363 (n + 1) : ℝ) * (A166586 (n + 1) : ℝ)

end

end A167357.P11349341763162864909

/-! ## A167357.P8405727689971896949

`sqrt(A167354(n+1)*A167363(n+1))`
-/

namespace A167357.P8405727689971896949
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167354 (n + 1) * A167363 (n + 1) : ℝ)

end

end A167357.P8405727689971896949

/-! ## A167357.P14067512238940723207

`A166586(n+1)/A003959(n+1)*A167353(n+1)`
-/

namespace A167357.P14067512238940723207
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166586 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167353 (n + 1) : ℚ)

end

end A167357.P14067512238940723207

/-! ## A167357.P3552016417920890955

`A166586(n+1)/A165828(n+1)*A167326(n+1)`
-/

namespace A167357.P3552016417920890955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166586 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ) * (A167326 (n + 1) : ℚ)

end

end A167357.P3552016417920890955

/-! ## A167357.P4937293104479339491

`A166591(n+1)/A166590(n+1)*A167355(n+1)`
-/

namespace A167357.P4937293104479339491
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167355 (n + 1) : ℚ)

end

end A167357.P4937293104479339491

/-! ## A167357.P18438149827606719876

`A167342(n+1)/A167340(n+1)*A167355(n+1)`
-/

namespace A167357.P18438149827606719876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167342 (n + 1) : ℚ) / (A167340 (n + 1) : ℚ) * (A167355 (n + 1) : ℚ)

end

end A167357.P18438149827606719876

/-! ## A167357.P17589884380767850473

`A167350(n+1)/A167353(n+1)*A167363(n+1)`
-/

namespace A167357.P17589884380767850473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167350 (n + 1) : ℚ) / (A167353 (n + 1) : ℚ) * (A167363 (n + 1) : ℚ)

end

end A167357.P17589884380767850473

/-!
# A167358: Totally multiplicative sequence with a(p) = (p+2)^2 = p^2+4p+4 for prime p.

The programs for A167358, the canonical program `A167358.P1480310879331971813` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167358 has offset 1).

The definition of A167358 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166590, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167358.P1480310879331971813

`A166590(n+1)²`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167358

/-- `A166590(n+1)²` -/
def P1480310879331971813.Spec : Prop :=
  ∀ n, P1480310879331971813.a n = A167358 (n + 1)

theorem P1480310879331971813.correct : P1480310879331971813.Spec := by
  intro n
  simp only [A167358, Nat.add_sub_cancel]

end A167358

/-! ## A167358.P7886767801153862093

`(A167340(1+n)/(n+1))²`
-/

namespace A167358.P7886767801153862093
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167340 (1 + n) : ℚ) / (n + 1 : ℚ)) ^ 2

end

end A167358.P7886767801153862093

namespace A167358

/-- `(A167340(1+n)/(n+1))²` -/
def P7886767801153862093.Spec : Prop :=
  ∀ n, P7886767801153862093.a n = (A167358 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P7886767801153862093.correct : P7886767801153862093.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A167358] [A167358.P7886767801153862093.a, A167358.P1480310879331971813.a] [A166590, A166590.P9721562619516484489.a, A167340, A167340.P3802847850510465819.a, A003958, A003958.P196685604458257440.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167358

/-! ## A167358.P13880724790746645834

`A166590(A000027(n+1))^2`
-/

namespace A167358.P13880724790746645834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (A000027 (n + 1)).toNat ^ 2

end

end A167358.P13880724790746645834

namespace A167358

/-- `A166590(A000027(n+1))^2` -/
def P13880724790746645834.Spec : Prop :=
  ∀ n, P13880724790746645834.a n = A167358 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13880724790746645834.correct : P13880724790746645834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167358] [A167358.P13880724790746645834.a, A167358.P1480310879331971813.a] [A000027, A000027.P10331202704469894836.a, A166590, A166590.P9721562619516484489.a, A003958, A003958.P196685604458257440.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167358

/-! ## A167358.P17746402805111579349

`A166590(n+1)^log2(A040002(n))`
-/

namespace A167358.P17746402805111579349
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℝ) ^ (Real.logb 2 (A040002 n : ℝ))

end

end A167358.P17746402805111579349

namespace A167358

/-- `A166590(n+1)^log2(A040002(n))` -/
def P17746402805111579349.Spec : Prop :=
  ∀ n, P17746402805111579349.a n = (A167358 (n + 1) : ℝ)

end A167358

/-! ## A167358.P1417246476875345737

`A166590(1+n)*A166590(n+1)`
-/

namespace A167358.P1417246476875345737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (1 + n) * A166590 (n + 1)

end

end A167358.P1417246476875345737

namespace A167358

/-- `A166590(1+n)*A166590(n+1)` -/
def P1417246476875345737.Spec : Prop :=
  ∀ n, P1417246476875345737.a n = A167358 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P1417246476875345737.correct : P1417246476875345737.Spec := by
  sequence_tactic Tactics.unfold_ring [A167358] [A167358.P1417246476875345737.a, A167358.P1480310879331971813.a] []

end A167358

/-! ## A167358.P16924040145766792010

`A166590(n+1)^(4-A040000(n))`
-/

namespace A167358.P16924040145766792010
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) ^ (4 - A040000 n : ℤ)

end

end A167358.P16924040145766792010

namespace A167358

/-- `A166590(n+1)^(4-A040000(n))` -/
def P16924040145766792010.Spec : Prop :=
  ∀ n, P16924040145766792010.a n = (A167358 (n + 1) : ℚ)

end A167358

/-! ## A167358.P6443430751934531012

`A166590(1+n)^(2%A008574(n))`
-/

namespace A167358.P6443430751934531012
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (1 + n) : ℚ) ^ (Int.tmod 2 (A008574 n) : ℤ)

end

end A167358.P6443430751934531012

namespace A167358

/-- `A166590(1+n)^(2%A008574(n))` -/
def P6443430751934531012.Spec : Prop :=
  ∀ n, P6443430751934531012.a n = (A167358 (n + 1) : ℚ)

end A167358

/-! ## A167358.P8442039707998827729

`(A167346(n+1)/A003958(n+1))²`
-/

namespace A167358.P8442039707998827729
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167346 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ)) ^ 2

end

end A167358.P8442039707998827729

namespace A167358

/-- `(A167346(n+1)/A003958(n+1))²` -/
def P8442039707998827729.Spec : Prop :=
  ∀ n, P8442039707998827729.a n = (A167358 (n + 1) : ℚ)

end A167358

/-! ## A167358.P10246004879195873844

`(A167351(n+1)/A003959(n+1))²`
-/

namespace A167358.P10246004879195873844
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167351 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ)) ^ 2

end

end A167358.P10246004879195873844

namespace A167358

/-- `(A167351(n+1)/A003959(n+1))²` -/
def P10246004879195873844.Spec : Prop :=
  ∀ n, P10246004879195873844.a n = (A167358 (n + 1) : ℚ)

end A167358

/-! ## A167358.P3523642611422237222

`(A167303(n+1)/A061142(n+1))²`
-/

namespace A167358.P3523642611422237222
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167303 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)) ^ 2

end

end A167358.P3523642611422237222

namespace A167358

/-- `(A167303(n+1)/A061142(n+1))²` -/
def P3523642611422237222.Spec : Prop :=
  ∀ n, P3523642611422237222.a n = (A167358 (n + 1) : ℚ)

end A167358

/-! ## A167358.P1225066071563855331

`A167303(n+1)²/A165825(n+1)`
-/

namespace A167358.P1225066071563855331
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167303 (n + 1) ^ 2 : ℚ) / (A165825 (n + 1) : ℚ)

end

end A167358.P1225066071563855331

namespace A167358

/-- `A167303(n+1)²/A165825(n+1)` -/
def P1225066071563855331.Spec : Prop :=
  ∀ n, P1225066071563855331.a n = (A167358 (n + 1) : ℚ)

end A167358

/-! ## A167358.P7732369531494191021

`(A167304(n+1)/A165824(n+1))²`
-/

namespace A167358.P7732369531494191021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167304 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ)) ^ 2

end

end A167358.P7732369531494191021

namespace A167358

/-- `(A167304(n+1)/A165824(n+1))²` -/
def P7732369531494191021.Spec : Prop :=
  ∀ n, P7732369531494191021.a n = (A167358 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7732369531494191021.correct : P7732369531494191021.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167358] [A167358.P7732369531494191021.a, A167358.P1480310879331971813.a] [A165824, A165824.P4759849129403630457.a, A166590, A166590.P9721562619516484489.a, A167304, A167304.P2031203534849749010.a, A000244, A000244.P17162167222172810417.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167358

/-! ## A167358.P16400816334312839248

`(A167305(n+1)/A165825(n+1))²`
-/

namespace A167358.P16400816334312839248
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167305 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ)) ^ 2

end

end A167358.P16400816334312839248

namespace A167358

/-- `(A167305(n+1)/A165825(n+1))²` -/
def P16400816334312839248.Spec : Prop :=
  ∀ n, P16400816334312839248.a n = (A167358 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16400816334312839248.correct : P16400816334312839248.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167358] [A167358.P16400816334312839248.a, A167358.P1480310879331971813.a] [A165825, A165825.P13849165785140245908.a, A166590, A166590.P9721562619516484489.a, A167305, A167305.P2194561417994562381.a, A000302, A000302.P5166485833484575275.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167358

/-! ## A167358.P925709386676297947

`(A167306(n+1)/A165826(n+1))²`
-/

namespace A167358.P925709386676297947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167306 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ)) ^ 2

end

end A167358.P925709386676297947

namespace A167358

/-- `(A167306(n+1)/A165826(n+1))²` -/
def P925709386676297947.Spec : Prop :=
  ∀ n, P925709386676297947.a n = (A167358 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P925709386676297947.correct : P925709386676297947.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167358] [A167358.P925709386676297947.a, A167358.P1480310879331971813.a] [A165826, A165826.P17731145702728149685.a, A166590, A166590.P9721562619516484489.a, A167306, A167306.P910132846413458269.a, A000351, A000351.P3157381177678935815.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167358

/-! ## A167358.P3024188665527231405

`(A167307(n+1)/A165827(n+1))²`
-/

namespace A167358.P3024188665527231405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167307 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ)) ^ 2

end

end A167358.P3024188665527231405

namespace A167358

/-- `(A167307(n+1)/A165827(n+1))²` -/
def P3024188665527231405.Spec : Prop :=
  ∀ n, P3024188665527231405.a n = (A167358 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3024188665527231405.correct : P3024188665527231405.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167358] [A167358.P3024188665527231405.a, A167358.P1480310879331971813.a] [A165827, A165827.P4021865755216149742.a, A166590, A166590.P9721562619516484489.a, A167307, A167307.P16545490870235879032.a, A000400, A000400.P10889281521385558416.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167358

/-! ## A167358.P6576943550754514006

`(A167308(n+1)/A165828(n+1))²`
-/

namespace A167358.P6576943550754514006
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167308 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ)) ^ 2

end

end A167358.P6576943550754514006

namespace A167358

/-- `(A167308(n+1)/A165828(n+1))²` -/
def P6576943550754514006.Spec : Prop :=
  ∀ n, P6576943550754514006.a n = (A167358 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6576943550754514006.correct : P6576943550754514006.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167358] [A167358.P6576943550754514006.a, A167358.P1480310879331971813.a] [A165828, A165828.P4152720861513737696.a, A166590, A166590.P9721562619516484489.a, A167308, A167308.P11709965440896012958.a, A000420, A000420.P3695589171832359676.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167358

/-! ## A167358.P15888708990804551988

`(A167309(n+1)/A165829(n+1))²`
-/

namespace A167358.P15888708990804551988
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167309 (n + 1) : ℚ) / (A165829 (n + 1) : ℚ)) ^ 2

end

end A167358.P15888708990804551988

namespace A167358

/-- `(A167309(n+1)/A165829(n+1))²` -/
def P15888708990804551988.Spec : Prop :=
  ∀ n, P15888708990804551988.a n = (A167358 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15888708990804551988.correct : P15888708990804551988.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167358] [A167358.P15888708990804551988.a, A167358.P1480310879331971813.a] [A165829, A165829.P9254517341196850222.a, A166590, A166590.P9721562619516484489.a, A167309, A167309.P13045580764982160414.a, A001018, A001018.P5588564631493008987.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167358

/-! ## A167358.P11703687940203820966

`(A167310(n+1)/A165830(n+1))²`
-/

namespace A167358.P11703687940203820966
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167310 (n + 1) : ℚ) / (A165830 (n + 1) : ℚ)) ^ 2

end

end A167358.P11703687940203820966

namespace A167358

/-- `(A167310(n+1)/A165830(n+1))²` -/
def P11703687940203820966.Spec : Prop :=
  ∀ n, P11703687940203820966.a n = (A167358 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11703687940203820966.correct : P11703687940203820966.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167358] [A167358.P11703687940203820966.a, A167358.P1480310879331971813.a] [A165830, A165830.P8080473799805907904.a, A166590, A166590.P9721562619516484489.a, A167310, A167310.P14212856181125560351.a, A001019, A001019.P4632907595368420400.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167358

/-! ## A167358.P9068316180967807507

`(A167311(n+1)/A165831(n+1))²`
-/

namespace A167358.P9068316180967807507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167311 (n + 1) : ℚ) / (A165831 (n + 1) : ℚ)) ^ 2

end

end A167358.P9068316180967807507

namespace A167358

/-- `(A167311(n+1)/A165831(n+1))²` -/
def P9068316180967807507.Spec : Prop :=
  ∀ n, P9068316180967807507.a n = (A167358 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9068316180967807507.correct : P9068316180967807507.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167358] [A167358.P9068316180967807507.a, A167358.P1480310879331971813.a] [A165831, A165831.P18296274249843642018.a, A166590, A166590.P9721562619516484489.a, A167311, A167311.P16369773176810613857.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A011557, A011557.P11220211478167790856.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A014963, A014963.P5975177236000282614.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A120007, A120007.P17212889191585270917.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167358

/-! ## A167358.P14048839626535454955

`(A167360(n+1)/A166591(n+1))²`
-/

namespace A167358.P14048839626535454955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167360 (n + 1) : ℚ) / (A166591 (n + 1) : ℚ)) ^ 2

end

end A167358.P14048839626535454955

namespace A167358

/-- `(A167360(n+1)/A166591(n+1))²` -/
def P14048839626535454955.Spec : Prop :=
  ∀ n, P14048839626535454955.a n = (A167358 (n + 1) : ℚ)

end A167358

/-!
# A167359: Totally multiplicative sequence with a(p) = (p+2)*(p-3) = p^2-p-6 for prime p.

The programs for A167359, the canonical program `A167359.P16411272990790649797` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167359 has offset 1).

The definition of A167359 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166589, A166590, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167359.P16411272990790649797

`A166590(n+1)*A166589(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167359

/-- `A166590(n+1)*A166589(n+1)` -/
def P16411272990790649797.Spec : Prop :=
  ∀ n, P16411272990790649797.a n = A167359 (n + 1)

theorem P16411272990790649797.correct : P16411272990790649797.Spec := by
  intro n
  simp only [A167359, Nat.add_sub_cancel]

end A167359

/-! ## A167359.P548890179219831061

`A167341(n+1)/(n+1)*A166590(n+1)`
-/

namespace A167359.P548890179219831061
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167341 (n + 1) : ℚ) / (n + 1 : ℚ) * (A166590 (n + 1) : ℚ)

end

end A167359.P548890179219831061

namespace A167359

/-- `A167341(n+1)/(n+1)*A166590(n+1)` -/
def P548890179219831061.Spec : Prop :=
  ∀ n, P548890179219831061.a n = (A167359 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P548890179219831061.correct : P548890179219831061.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A167359] [A167359.P548890179219831061.a, A167359.P16411272990790649797.a] [A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A166590, A166590.P9721562619516484489.a, A167341, A167341.P9615713007832461623.a, A003958, A003958.P196685604458257440.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A080304, A080304.P9910366703239988167.a, A120007, A120007.P17212889191585270917.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a]

end A167359

/-! ## A167359.P18373263271853039539

`∏{d}[1+n, A007432(A014963(#))]*A166590(n+1)`
-/

namespace A167359.P18373263271853039539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ d ∈ Nat.divisors (f1 n), A007432 (A014963 d).toNat) * A166590 (n + 1)

end

end A167359.P18373263271853039539

namespace A167359

/-- `∏{d}[1+n, A007432(A014963(#))]*A166590(n+1)` -/
def P18373263271853039539.Spec : Prop :=
  ∀ n, P18373263271853039539.a n = A167359 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18373263271853039539.correct : P18373263271853039539.Spec := by
  sequence_tactic Tactics.unfold_references [A167359] [A167359.P18373263271853039539.f1, A167359.P18373263271853039539.a, A167359.P16411272990790649797.a] [A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A166590, A166590.P9721562619516484489.a, A003958, A003958.P196685604458257440.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A167346, A167346.P12294668138433369996.f1, A167346.P12294668138433369996.a, A080304, A080304.P9910366703239988167.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a, A341772, A341772.P16346253428948690978.f1, A341772.P16346253428948690978.a, A007427, A007427.P16363569186413612215.f1, A007427.P16363569186413612215.a, A055615, A055615.P8993130195977213181.a, A120007, A120007.P17212889191585270917.a, A321322, A321322.P14680156201706380527.f1, A321322.P14680156201706380527.a] {features := []}

end A167359

/-! ## A167359.P14604111861200564231

`A166589(n+1)/A003958(n+1)*A167346(n+1)`
-/

namespace A167359.P14604111861200564231
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A167346 (n + 1) : ℚ)

end

end A167359.P14604111861200564231

namespace A167359

/-- `A166589(n+1)/A003958(n+1)*A167346(n+1)` -/
def P14604111861200564231.Spec : Prop :=
  ∀ n, P14604111861200564231.a n = (A167359 (n + 1) : ℚ)

end A167359

/-! ## A167359.P6163549385066605758

`A166590(n+1)/A003958(n+1)*A167347(n+1)`
-/

namespace A167359.P6163549385066605758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A167347 (n + 1) : ℚ)

end

end A167359.P6163549385066605758

namespace A167359

/-- `A166590(n+1)/A003958(n+1)*A167347(n+1)` -/
def P6163549385066605758.Spec : Prop :=
  ∀ n, P6163549385066605758.a n = (A167359 (n + 1) : ℚ)

end A167359

/-! ## A167359.P8151525279975333571

`A166590(n+1)/A003959(n+1)*A167352(n+1)`
-/

namespace A167359.P8151525279975333571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167352 (n + 1) : ℚ)

end

end A167359.P8151525279975333571

namespace A167359

/-- `A166590(n+1)/A003959(n+1)*A167352(n+1)` -/
def P8151525279975333571.Spec : Prop :=
  ∀ n, P8151525279975333571.a n = (A167359 (n + 1) : ℚ)

end A167359

/-! ## A167359.P12623622920348867637

`A166590(n+1)/A061142(n+1)*A167312(n+1)`
-/

namespace A167359.P12623622920348867637
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167312 (n + 1) : ℚ)

end

end A167359.P12623622920348867637

namespace A167359

/-- `A166590(n+1)/A061142(n+1)*A167312(n+1)` -/
def P12623622920348867637.Spec : Prop :=
  ∀ n, P12623622920348867637.a n = (A167359 (n + 1) : ℚ)

end A167359

/-! ## A167359.P7750636722882570771

`A166590(n+1)/A165824(n+1)*A167313(n+1)`
-/

namespace A167359.P7750636722882570771
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ) * (A167313 (n + 1) : ℚ)

end

end A167359.P7750636722882570771

namespace A167359

/-- `A166590(n+1)/A165824(n+1)*A167313(n+1)` -/
def P7750636722882570771.Spec : Prop :=
  ∀ n, P7750636722882570771.a n = (A167359 (n + 1) : ℚ)

end A167359

/-! ## A167359.P11041571277241372081

`A166590(n+1)/A165825(n+1)*A167314(n+1)`
-/

namespace A167359.P11041571277241372081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167314 (n + 1) : ℚ)

end

end A167359.P11041571277241372081

namespace A167359

/-- `A166590(n+1)/A165825(n+1)*A167314(n+1)` -/
def P11041571277241372081.Spec : Prop :=
  ∀ n, P11041571277241372081.a n = (A167359 (n + 1) : ℚ)

end A167359

/-! ## A167359.P9711195205484016727

`A166590(n+1)/A165826(n+1)*A167315(n+1)`
-/

namespace A167359.P9711195205484016727
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167315 (n + 1) : ℚ)

end

end A167359.P9711195205484016727

namespace A167359

/-- `A166590(n+1)/A165826(n+1)*A167315(n+1)` -/
def P9711195205484016727.Spec : Prop :=
  ∀ n, P9711195205484016727.a n = (A167359 (n + 1) : ℚ)

end A167359

/-! ## A167359.P9715318707410422754

`A166590(n+1)/A165828(n+1)*A167317(n+1)`
-/

namespace A167359.P9715318707410422754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ) * (A167317 (n + 1) : ℚ)

end

end A167359.P9715318707410422754

namespace A167359

/-- `A166590(n+1)/A165828(n+1)*A167317(n+1)` -/
def P9715318707410422754.Spec : Prop :=
  ∀ n, P9715318707410422754.a n = (A167359 (n + 1) : ℚ)

end A167359

/-! ## A167359.P8644382333510949749

`A166590(n+1)²/A167346(n+1)*A167347(n+1)`
-/

namespace A167359.P8644382333510949749
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) ^ 2 : ℚ) / (A167346 (n + 1) : ℚ) * (A167347 (n + 1) : ℚ)

end

end A167359.P8644382333510949749

namespace A167359

/-- `A166590(n+1)²/A167346(n+1)*A167347(n+1)` -/
def P8644382333510949749.Spec : Prop :=
  ∀ n, P8644382333510949749.a n = (A167359 (n + 1) : ℚ)

end A167359

/-! ## A167359.P13380521480531164581

`A166590((n+1)²)/A167346(n+1)*A167347(n+1)`
-/

namespace A167359.P13380521480531164581
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 ((n + 1) ^ 2) : ℚ) / (A167346 (n + 1) : ℚ) * (A167347 (n + 1) : ℚ)

end

end A167359.P13380521480531164581

namespace A167359

/-- `A166590((n+1)²)/A167346(n+1)*A167347(n+1)` -/
def P13380521480531164581.Spec : Prop :=
  ∀ n, P13380521480531164581.a n = (A167359 (n + 1) : ℚ)

end A167359

/-!
# A167360: Totally multiplicative sequence with a(p) = (p+2)*(p+3) = p^2+5p+6 for prime p.

The programs for A167360, there is no canonical definition to state claims against.
-/

/-! ## A167360.P9564156566843823253

`A166590(n+1)*A166591(n+1)`
-/

namespace A167360.P9564156566843823253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166590 (n + 1) * A166591 (n + 1)

end

end A167360.P9564156566843823253

/-! ## A167360.P3273503578361851997

`sqrt(A167363(1+n))*A166590(n+1)`
-/

namespace A167360.P3273503578361851997
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167363 (1 + n) : ℝ) * (A166590 (n + 1) : ℝ)

end

end A167360.P3273503578361851997

/-! ## A167360.P10639849628324187485

`sqrt(A167358(n+1)*A167363(n+1))`
-/

namespace A167360.P10639849628324187485
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167358 (n + 1) * A167363 (n + 1) : ℝ)

end

end A167360.P10639849628324187485

/-! ## A167360.P7460720482841803533

`A167340(n+1)/(n+1)*A166591(n+1)`
-/

namespace A167360.P7460720482841803533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167340 (n + 1) : ℚ) / (n + 1 : ℚ) * (A166591 (n + 1) : ℚ)

end

end A167360.P7460720482841803533

/-! ## A167360.P688575728764662869

`A166590(n+1)/(n+1)*A167342(n+1)`
-/

namespace A167360.P688575728764662869
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (n + 1 : ℚ) * (A167342 (n + 1) : ℚ)

end

end A167360.P688575728764662869

/-! ## A167360.P14273245547215542065

`root(A167363(C(n+1, n)), 2)*A166590(n+1)`
-/

namespace A167360.P14273245547215542065
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A167363 (Nat.choose (n + 1) n) : ℝ) ^ (1 / (2 : ℝ)) * (A166590 (n + 1) : ℝ)

end

end A167360.P14273245547215542065

/-! ## A167360.P6243589094883349065

`A109624(n+1)/A003958(n+1)*A166590(n+1)`
-/

namespace A167360.P6243589094883349065
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109624 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A166590 (n + 1) : ℚ)

end

end A167360.P6243589094883349065

/-! ## A167360.P7705011918894527134

`A166590(n+1)/A003959(n+1)*A167353(n+1)`
-/

namespace A167360.P7705011918894527134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167353 (n + 1) : ℚ)

end

end A167360.P7705011918894527134

/-! ## A167360.P177765596244830121

`A166590(n+1)/A061142(n+1)*A167321(n+1)`
-/

namespace A167360.P177765596244830121
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ) * (A167321 (n + 1) : ℚ)

end

end A167360.P177765596244830121

/-! ## A167360.P3588973997765148341

`A109624(n+1)/A167346(n+1)*A167358(n+1)`
-/

namespace A167360.P3588973997765148341
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109624 (n + 1) : ℚ) / (A167346 (n + 1) : ℚ) * (A167358 (n + 1) : ℚ)

end

end A167360.P3588973997765148341

/-! ## A167360.P14699850219363418522

`A167346(n+1)/A109624(n+1)*A167363(n+1)`
-/

namespace A167360.P14699850219363418522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167346 (n + 1) : ℚ) / (A109624 (n + 1) : ℚ) * (A167363 (n + 1) : ℚ)

end

end A167360.P14699850219363418522

/-! ## A167360.P6591481710030673132

`A166590(n+1)/A165826(n+1)*A167324(n+1)`
-/

namespace A167360.P6591481710030673132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ) * (A167324 (n + 1) : ℚ)

end

end A167360.P6591481710030673132

/-! ## A167360.P12595328462369219202

`A166590(n+1)/A165828(n+1)*A167326(n+1)`
-/

namespace A167360.P12595328462369219202
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ) * (A167326 (n + 1) : ℚ)

end

end A167360.P12595328462369219202

/-! ## A167360.P17727424963156803632

`A166590(n+1)/A165830(n+1)*A167328(n+1)`
-/

namespace A167360.P17727424963156803632
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166590 (n + 1) : ℚ) / (A165830 (n + 1) : ℚ) * (A167328 (n + 1) : ℚ)

end

end A167360.P17727424963156803632

/-! ## A167360.P4824049335583662464

`A167305(n+1)/A167323(n+1)*A167363(n+1)`
-/

namespace A167360.P4824049335583662464
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167305 (n + 1) : ℚ) / (A167323 (n + 1) : ℚ) * (A167363 (n + 1) : ℚ)

end

end A167360.P4824049335583662464

/-! ## A167360.P6085274048553536975

`A167306(n+1)/A167324(n+1)*A167363(n+1)`
-/

namespace A167360.P6085274048553536975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167306 (n + 1) : ℚ) / (A167324 (n + 1) : ℚ) * (A167363 (n + 1) : ℚ)

end

end A167360.P6085274048553536975

/-!
# A167361: Totally multiplicative sequence with a(p) = (p-3)^2 = p^2-6p+9 for prime p.

The programs for A167361, the canonical program `A167361.P8077212222090649816` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167361 has offset 1).

The definition of A167361 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A166589, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167361.P8077212222090649816

`A166589(n+1)²`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A167361

/-- `A166589(n+1)²` -/
def P8077212222090649816.Spec : Prop :=
  ∀ n, P8077212222090649816.a n = A167361 (n + 1)

theorem P8077212222090649816.correct : P8077212222090649816.Spec := by
  intro n
  simp only [A167361, Nat.add_sub_cancel]

end A167361

/-! ## A167361.P12939470855568163298

`(A167341(1+n)/(n+1))²`
-/

namespace A167361.P12939470855568163298
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167341 (1 + n) : ℚ) / (n + 1 : ℚ)) ^ 2

end

end A167361.P12939470855568163298

namespace A167361

/-- `(A167341(1+n)/(n+1))²` -/
def P12939470855568163298.Spec : Prop :=
  ∀ n, P12939470855568163298.a n = (A167361 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P12939470855568163298.correct : P12939470855568163298.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A167361] [A167361.P12939470855568163298.a, A167361.P8077212222090649816.a] [A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A167341, A167341.P9615713007832461623.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167361

/-! ## A167361.P10632915916047339099

`A000290(abs(A166589(n+1)))`
-/

namespace A167361.P10632915916047339099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 |A166589 (n + 1)|.toNat

end

end A167361.P10632915916047339099

namespace A167361

/-- `A000290(abs(A166589(n+1)))` -/
def P10632915916047339099.Spec : Prop :=
  ∀ n, P10632915916047339099.a n = A167361 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10632915916047339099.correct : P10632915916047339099.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167361] [A167361.P10632915916047339099.a, A167361.P8077212222090649816.a] [A000290, A000290.P12206242496348924484.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167361

/-! ## A167361.P7693866748314162068

`A166589(A000027(n+1))^2`
-/

namespace A167361.P7693866748314162068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166589 (A000027 (n + 1)).toNat ^ 2

end

end A167361.P7693866748314162068

namespace A167361

/-- `A166589(A000027(n+1))^2` -/
def P7693866748314162068.Spec : Prop :=
  ∀ n, P7693866748314162068.a n = A167361 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7693866748314162068.correct : P7693866748314162068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167361] [A167361.P7693866748314162068.a, A167361.P8077212222090649816.a] [A000027, A000027.P10331202704469894836.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167361

/-! ## A167361.P7750975511183696950

`∏{d}[1+n, A007432(A014963(#))]²`
-/

namespace A167361.P7750975511183696950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ d ∈ Nat.divisors (f1 n), A007432 (A014963 d).toNat) ^ 2

end

end A167361.P7750975511183696950

namespace A167361

/-- `∏{d}[1+n, A007432(A014963(#))]²` -/
def P7750975511183696950.Spec : Prop :=
  ∀ n, P7750975511183696950.a n = A167361 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P7750975511183696950.correct : P7750975511183696950.Spec := by
  sequence_tactic Tactics.offset_window_closers [A167361] [A167361.P7750975511183696950.f1, A167361.P7750975511183696950.a, A167361.P8077212222090649816.a] []

end A167361

/-! ## A167361.P17981036085731899572

`(A167347(n+1)/A003958(n+1))²`
-/

namespace A167361.P17981036085731899572
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167347 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ)) ^ 2

end

end A167361.P17981036085731899572

namespace A167361

/-- `(A167347(n+1)/A003958(n+1))²` -/
def P17981036085731899572.Spec : Prop :=
  ∀ n, P17981036085731899572.a n = (A167361 (n + 1) : ℚ)

end A167361

/-! ## A167361.P4879957302678743810

`(A167352(n+1)/A003959(n+1))²`
-/

namespace A167361.P4879957302678743810
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167352 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ)) ^ 2

end

end A167361.P4879957302678743810

namespace A167361

/-- `(A167352(n+1)/A003959(n+1))²` -/
def P4879957302678743810.Spec : Prop :=
  ∀ n, P4879957302678743810.a n = (A167361 (n + 1) : ℚ)

end A167361

/-! ## A167361.P3577426316322178344

`(A167312(n+1)/A061142(n+1))²`
-/

namespace A167361.P3577426316322178344
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167312 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)) ^ 2

end

end A167361.P3577426316322178344

namespace A167361

/-- `(A167312(n+1)/A061142(n+1))²` -/
def P3577426316322178344.Spec : Prop :=
  ∀ n, P3577426316322178344.a n = (A167361 (n + 1) : ℚ)

end A167361

/-! ## A167361.P1754330199431265083

`A167312(n+1)²/A165825(n+1)`
-/

namespace A167361.P1754330199431265083
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167312 (n + 1) ^ 2 : ℚ) / (A165825 (n + 1) : ℚ)

end

end A167361.P1754330199431265083

namespace A167361

/-- `A167312(n+1)²/A165825(n+1)` -/
def P1754330199431265083.Spec : Prop :=
  ∀ n, P1754330199431265083.a n = (A167361 (n + 1) : ℚ)

end A167361

/-! ## A167361.P3125753232276772927

`(A167313(n+1)/A165824(n+1))²`
-/

namespace A167361.P3125753232276772927
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167313 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ)) ^ 2

end

end A167361.P3125753232276772927

namespace A167361

/-- `(A167313(n+1)/A165824(n+1))²` -/
def P3125753232276772927.Spec : Prop :=
  ∀ n, P3125753232276772927.a n = (A167361 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3125753232276772927.correct : P3125753232276772927.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167361] [A167361.P3125753232276772927.a, A167361.P8077212222090649816.a] [A165824, A165824.P4759849129403630457.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A167313, A167313.P15207471418219056829.a, A000244, A000244.P17162167222172810417.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167361

/-! ## A167361.P5452880787001760257

`(A167314(n+1)/A165825(n+1))²`
-/

namespace A167361.P5452880787001760257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167314 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ)) ^ 2

end

end A167361.P5452880787001760257

namespace A167361

/-- `(A167314(n+1)/A165825(n+1))²` -/
def P5452880787001760257.Spec : Prop :=
  ∀ n, P5452880787001760257.a n = (A167361 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5452880787001760257.correct : P5452880787001760257.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167361] [A167361.P5452880787001760257.a, A167361.P8077212222090649816.a] [A165825, A165825.P13849165785140245908.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A167314, A167314.P3635504864313680750.a, A000302, A000302.P5166485833484575275.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167361

/-! ## A167361.P17989473927081637964

`(A167315(n+1)/A165826(n+1))²`
-/

namespace A167361.P17989473927081637964
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167315 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ)) ^ 2

end

end A167361.P17989473927081637964

namespace A167361

/-- `(A167315(n+1)/A165826(n+1))²` -/
def P17989473927081637964.Spec : Prop :=
  ∀ n, P17989473927081637964.a n = (A167361 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17989473927081637964.correct : P17989473927081637964.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167361] [A167361.P17989473927081637964.a, A167361.P8077212222090649816.a] [A165826, A165826.P17731145702728149685.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A167315, A167315.P14894891535969345852.a, A000351, A000351.P3157381177678935815.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167361

/-! ## A167361.P18200172201045581129

`A167313(n+1)²/A165830(n+1)`
-/

namespace A167361.P18200172201045581129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167313 (n + 1) ^ 2 : ℚ) / (A165830 (n + 1) : ℚ)

end

end A167361.P18200172201045581129

namespace A167361

/-- `A167313(n+1)²/A165830(n+1)` -/
def P18200172201045581129.Spec : Prop :=
  ∀ n, P18200172201045581129.a n = (A167361 (n + 1) : ℚ)

end A167361

/-! ## A167361.P1340000362800122268

`(A167316(n+1)/A165827(n+1))²`
-/

namespace A167361.P1340000362800122268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167316 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ)) ^ 2

end

end A167361.P1340000362800122268

namespace A167361

/-- `(A167316(n+1)/A165827(n+1))²` -/
def P1340000362800122268.Spec : Prop :=
  ∀ n, P1340000362800122268.a n = (A167361 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1340000362800122268.correct : P1340000362800122268.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167361] [A167361.P1340000362800122268.a, A167361.P8077212222090649816.a] [A165827, A165827.P4021865755216149742.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A167316, A167316.P4064799571655654239.a, A000400, A000400.P10889281521385558416.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167361

/-! ## A167361.P13834582635866867147

`(A167317(n+1)/A165828(n+1))²`
-/

namespace A167361.P13834582635866867147
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167317 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ)) ^ 2

end

end A167361.P13834582635866867147

namespace A167361

/-- `(A167317(n+1)/A165828(n+1))²` -/
def P13834582635866867147.Spec : Prop :=
  ∀ n, P13834582635866867147.a n = (A167361 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13834582635866867147.correct : P13834582635866867147.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167361] [A167361.P13834582635866867147.a, A167361.P8077212222090649816.a] [A165828, A165828.P4152720861513737696.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A167317, A167317.P1896838416020808552.a, A000420, A000420.P3695589171832359676.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167361

/-! ## A167361.P10386582091886106529

`(A167318(n+1)/A165829(n+1))²`
-/

namespace A167361.P10386582091886106529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167318 (n + 1) : ℚ) / (A165829 (n + 1) : ℚ)) ^ 2

end

end A167361.P10386582091886106529

namespace A167361

/-- `(A167318(n+1)/A165829(n+1))²` -/
def P10386582091886106529.Spec : Prop :=
  ∀ n, P10386582091886106529.a n = (A167361 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10386582091886106529.correct : P10386582091886106529.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167361] [A167361.P10386582091886106529.a, A167361.P8077212222090649816.a] [A165829, A165829.P9254517341196850222.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A167318, A167318.P7293545725422339137.a, A001018, A001018.P5588564631493008987.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167361

/-! ## A167361.P3276097605718128579

`(A167319(n+1)/A165830(n+1))²`
-/

namespace A167361.P3276097605718128579
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167319 (n + 1) : ℚ) / (A165830 (n + 1) : ℚ)) ^ 2

end

end A167361.P3276097605718128579

namespace A167361

/-- `(A167319(n+1)/A165830(n+1))²` -/
def P3276097605718128579.Spec : Prop :=
  ∀ n, P3276097605718128579.a n = (A167361 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3276097605718128579.correct : P3276097605718128579.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167361] [A167361.P3276097605718128579.a, A167361.P8077212222090649816.a] [A165830, A165830.P8080473799805907904.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A167319, A167319.P6886657443246084551.a, A001019, A001019.P4632907595368420400.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167361

/-! ## A167361.P14080227775571425839

`(A167320(n+1)/A165831(n+1))²`
-/

namespace A167361.P14080227775571425839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167320 (n + 1) : ℚ) / (A165831 (n + 1) : ℚ)) ^ 2

end

end A167361.P14080227775571425839

namespace A167361

/-- `(A167320(n+1)/A165831(n+1))²` -/
def P14080227775571425839.Spec : Prop :=
  ∀ n, P14080227775571425839.a n = (A167361 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14080227775571425839.correct : P14080227775571425839.Spec := by
  sequence_tactic Tactics.window7_closers_references [A167361] [A167361.P14080227775571425839.a, A167361.P8077212222090649816.a] [A165831, A165831.P18296274249843642018.a, A166589, A166589.P16013335982350753029.f1, A166589.P16013335982350753029.a, A167320, A167320.P15726980127679535390.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007432, A007432.P16663120023730915232.f1, A007432.P16663120023730915232.a, A011557, A011557.P11220211478167790856.a, A014963, A014963.P5975177236000282614.a, A007428, A007428.P12532017655611739201.f1, A007428.P12532017655611739201.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A080304, A080304.P9910366703239988167.a, A247343, A247343.P16054937885260863727.f1, A247343.P16054937885260863727.a]

end A167361

/-! ## A167361.P8504326646396297557

`(A167359(n+1)/A166590(n+1))²`
-/

namespace A167361.P8504326646396297557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167359 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ)) ^ 2

end

end A167361.P8504326646396297557

namespace A167361

/-- `(A167359(n+1)/A166590(n+1))²` -/
def P8504326646396297557.Spec : Prop :=
  ∀ n, P8504326646396297557.a n = (A167361 (n + 1) : ℚ)

end A167361

/-! ## A167361.P4640710775102997734

`(A167362(n+1)/A166591(n+1))²`
-/

namespace A167361.P4640710775102997734
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167362 (n + 1) : ℚ) / (A166591 (n + 1) : ℚ)) ^ 2

end

end A167361.P4640710775102997734

namespace A167361

/-- `(A167362(n+1)/A166591(n+1))²` -/
def P4640710775102997734.Spec : Prop :=
  ∀ n, P4640710775102997734.a n = (A167361 (n + 1) : ℚ)

end A167361

/-!
# A167362: Totally multiplicative sequence with a(p) = (p-3)*(p+3) = p^2-9 for prime p.

The programs for A167362, there is no canonical definition to state claims against.
-/

/-! ## A167362.P7614152368525153640

`A166589(n+1)*A166591(n+1)`
-/

namespace A167362.P7614152368525153640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166589 (n + 1) * A166591 (n + 1)

end

end A167362.P7614152368525153640

/-! ## A167362.P14731364914755811408

`sqrt(A167363(n+1))*A166589(n+1)`
-/

namespace A167362.P14731364914755811408
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A167363 (n + 1) : ℝ) * (A166589 (n + 1) : ℝ)

end

end A167362.P14731364914755811408

/-! ## A167362.P1968527688749251369

`A167341(n+1)/(n+1)*A166591(n+1)`
-/

namespace A167362.P1968527688749251369
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167341 (n + 1) : ℚ) / (n + 1 : ℚ) * (A166591 (n + 1) : ℚ)

end

end A167362.P1968527688749251369

/-! ## A167362.P14283927159370017934

`root(A167363(C(n+1, n)), 2)*A166589(n+1)`
-/

namespace A167362.P14283927159370017934
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A167363 (Nat.choose (n + 1) n) : ℝ) ^ (1 / (2 : ℝ)) * (A166589 (n + 1) : ℝ)

end

end A167362.P14283927159370017934

/-! ## A167362.P6288299809803124945

`A167341(n+1)/(n+1)*sqrt(A167363(n+1))`
-/

namespace A167362.P6288299809803124945
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((A167341 (n + 1) : ℚ) / (n + 1 : ℚ) : ℝ) * Real.sqrt (A167363 (n + 1) : ℝ)

end

end A167362.P6288299809803124945

/-! ## A167362.P18093738822581553774

`A166591(n+1)/A003958(n+1)*A167347(n+1)`
-/

namespace A167362.P18093738822581553774
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A003958 (n + 1) : ℚ) * (A167347 (n + 1) : ℚ)

end

end A167362.P18093738822581553774

/-! ## A167362.P9154398621742258871

`A166589(n+1)/A003959(n+1)*A167353(n+1)`
-/

namespace A167362.P9154398621742258871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166589 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ) * (A167353 (n + 1) : ℚ)

end

end A167362.P9154398621742258871

/-! ## A167362.P1944679255580953520

`A167342(n+1)/A079579(n+1)*A167347(n+1)`
-/

namespace A167362.P1944679255580953520
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167342 (n + 1) : ℚ) / (A079579 (n + 1) : ℚ) * (A167347 (n + 1) : ℚ)

end

end A167362.P1944679255580953520

/-! ## A167362.P15271529219683867299

`A167312(n+1)/A165825(n+1)*A167321(n+1)`
-/

namespace A167362.P15271529219683867299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167312 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ) * (A167321 (n + 1) : ℚ)

end

end A167362.P15271529219683867299

/-! ## A167362.P15846648329578945480

`A167312(n+1)/A165827(n+1)*A167322(n+1)`
-/

namespace A167362.P15846648329578945480
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167312 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A167322 (n + 1) : ℚ)

end

end A167362.P15846648329578945480

/-! ## A167362.P2356776310768247301

`A167313(n+1)/A165827(n+1)*A167321(n+1)`
-/

namespace A167362.P2356776310768247301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167313 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ) * (A167321 (n + 1) : ℚ)

end

end A167362.P2356776310768247301

/-! ## A167362.P9464307902168380634

`A166591(n+1)/A166590(n+1)*A167359(n+1)`
-/

namespace A167362.P9464307902168380634
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ) * (A167359 (n + 1) : ℚ)

end

end A167362.P9464307902168380634

/-! ## A167362.P7542997528905061509

`A167312(n+1)/A167321(n+1)*A167363(n+1)`
-/

namespace A167362.P7542997528905061509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167312 (n + 1) : ℚ) / (A167321 (n + 1) : ℚ) * (A167363 (n + 1) : ℚ)

end

end A167362.P7542997528905061509

/-! ## A167362.P7764803436771340940

`A167317(n+1)/A167326(n+1)*A167363(n+1)`
-/

namespace A167362.P7764803436771340940
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167317 (n + 1) : ℚ) / (A167326 (n + 1) : ℚ) * (A167363 (n + 1) : ℚ)

end

end A167362.P7764803436771340940

/-! ## A167362.P18279501860650288245

`A166591(n+1)²/A109624(n+1)*A167347(n+1)`
-/

namespace A167362.P18279501860650288245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 (n + 1) ^ 2 : ℚ) / (A109624 (n + 1) : ℚ) * (A167347 (n + 1) : ℚ)

end

end A167362.P18279501860650288245

/-! ## A167362.P9807707430136469069

`A166591((n+1)²)/A109624(n+1)*A167347(n+1)`
-/

namespace A167362.P9807707430136469069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166591 ((n + 1) ^ 2) : ℚ) / (A109624 (n + 1) : ℚ) * (A167347 (n + 1) : ℚ)

end

end A167362.P9807707430136469069

/-!
# A167363: Totally multiplicative sequence with a(p) = (p+3)^2 = p^2+6p+9 for prime p.

The programs for A167363, there is no canonical definition to state claims against.
-/

/-! ## A167363.P8795302726234878835

`A166591(n+1)²`
-/

namespace A167363.P8795302726234878835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166591 (n + 1) ^ 2

end

end A167363.P8795302726234878835

/-! ## A167363.P768016294953772614

`(A167342(1+n)/(n+1))²`
-/

namespace A167363.P768016294953772614
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167342 (1 + n) : ℚ) / (n + 1 : ℚ)) ^ 2

end

end A167363.P768016294953772614

/-! ## A167363.P17193402763152259653

`A166591(A000027(n+1))^2`
-/

namespace A167363.P17193402763152259653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166591 (A000027 (n + 1)).toNat ^ 2

end

end A167363.P17193402763152259653

/-! ## A167363.P9337234610303378804

`(A097807(n)*A166591(n+1))^2`
-/

namespace A167363.P9337234610303378804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A097807 n * A166591 (n + 1)) ^ 2

end

end A167363.P9337234610303378804

/-! ## A167363.P11244985763743176553

`(A109624(1+n)/A003958(n+1))²`
-/

namespace A167363.P11244985763743176553
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A109624 (1 + n) : ℚ) / (A003958 (n + 1) : ℚ)) ^ 2

end

end A167363.P11244985763743176553

/-! ## A167363.P7236222959609226258

`(A167353(n+1)/A003959(n+1))²`
-/

namespace A167363.P7236222959609226258
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167353 (n + 1) : ℚ) / (A003959 (n + 1) : ℚ)) ^ 2

end

end A167363.P7236222959609226258

/-! ## A167363.P18219236653705985717

`(A167321(n+1)/A061142(n+1))²`
-/

namespace A167363.P18219236653705985717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167321 (n + 1) : ℚ) / (A061142 (n + 1) : ℚ)) ^ 2

end

end A167363.P18219236653705985717

/-! ## A167363.P4243793674928689151

`A167321(n+1)²/A165825(n+1)`
-/

namespace A167363.P4243793674928689151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167321 (n + 1) ^ 2 : ℚ) / (A165825 (n + 1) : ℚ)

end

end A167363.P4243793674928689151

/-! ## A167363.P4686462957068266853

`(A167322(n+1)/A165824(n+1))²`
-/

namespace A167363.P4686462957068266853
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167322 (n + 1) : ℚ) / (A165824 (n + 1) : ℚ)) ^ 2

end

end A167363.P4686462957068266853

/-! ## A167363.P16118589913811987517

`(A167323(n+1)/A165825(n+1))²`
-/

namespace A167363.P16118589913811987517
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167323 (n + 1) : ℚ) / (A165825 (n + 1) : ℚ)) ^ 2

end

end A167363.P16118589913811987517

/-! ## A167363.P4584046539644718947

`(A167324(n+1)/A165826(n+1))²`
-/

namespace A167363.P4584046539644718947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167324 (n + 1) : ℚ) / (A165826 (n + 1) : ℚ)) ^ 2

end

end A167363.P4584046539644718947

/-! ## A167363.P704724651083179918

`A167322(n+1)²/A165830(n+1)`
-/

namespace A167363.P704724651083179918
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167322 (n + 1) ^ 2 : ℚ) / (A165830 (n + 1) : ℚ)

end

end A167363.P704724651083179918

/-! ## A167363.P5999108843173618544

`(A167325(n+1)/A165827(n+1))²`
-/

namespace A167363.P5999108843173618544
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167325 (n + 1) : ℚ) / (A165827 (n + 1) : ℚ)) ^ 2

end

end A167363.P5999108843173618544

/-! ## A167363.P5155055605771858043

`(A167326(n+1)/A165828(n+1))²`
-/

namespace A167363.P5155055605771858043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167326 (n + 1) : ℚ) / (A165828 (n + 1) : ℚ)) ^ 2

end

end A167363.P5155055605771858043

/-! ## A167363.P13155397192505200629

`(A167327(n+1)/A165829(n+1))²`
-/

namespace A167363.P13155397192505200629
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167327 (n + 1) : ℚ) / (A165829 (n + 1) : ℚ)) ^ 2

end

end A167363.P13155397192505200629

/-! ## A167363.P6440755872291779628

`(A167328(n+1)/A165830(n+1))²`
-/

namespace A167363.P6440755872291779628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167328 (n + 1) : ℚ) / (A165830 (n + 1) : ℚ)) ^ 2

end

end A167363.P6440755872291779628

/-! ## A167363.P12870905990385743410

`(A167329(n+1)/A165831(n+1))²`
-/

namespace A167363.P12870905990385743410
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167329 (n + 1) : ℚ) / (A165831 (n + 1) : ℚ)) ^ 2

end

end A167363.P12870905990385743410

/-! ## A167363.P7433213199052066470

`(A167360(n+1)/A166590(n+1))²`
-/

namespace A167363.P7433213199052066470
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A167360 (n + 1) : ℚ) / (A166590 (n + 1) : ℚ)) ^ 2

end

end A167363.P7433213199052066470

/-! ## A167363.P15353901618401931673

`gcd(A167321(n+1), A167322(n+1))²`
-/

namespace A167363.P15353901618401931673
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A167321 (n + 1)) (A167322 (n + 1)) ^ 2

end

end A167363.P15353901618401931673

/-! ## A167363.P16508901695183696879

`gcd(A167323(n+1), A167324(n+1))²`
-/

namespace A167363.P16508901695183696879
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A167323 (n + 1)) (A167324 (n + 1)) ^ 2

end

end A167363.P16508901695183696879

/-!
# A167364: Triangle read by rows, A047999 * A010060 (diagonalized); as infinite lower triangular matrices.

The programs for A167364, the canonical program `A167364.P16856278631716748876` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167364 has offset 1).

The definition of A167364 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A167364.P8800767166950515664

`A134081(n)%A001285(A002260(n+1))`
-/

namespace A167364.P8800767166950515664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A134081 n) (A001285 (A002260 (n + 1)).toNat)

end

end A167364.P8800767166950515664

namespace A167364

/-- `A134081(n)%A001285(A002260(n+1))` -/
def P8800767166950515664.Spec : Prop :=
  ∀ n, P8800767166950515664.a n = A167364 (n + 1)

end A167364

/-! ## A167364.P16856278631716748876

`A164981(n+1)%A001285(A002260(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A167364

/-- `A164981(n+1)%A001285(A002260(n+1))` -/
def P16856278631716748876.Spec : Prop :=
  ∀ n, P16856278631716748876.a n = A167364 (n + 1)

theorem P16856278631716748876.correct : P16856278631716748876.Spec := by
  intro n
  simp only [A167364, Nat.add_sub_cancel]

end A167364

/-! ## A167364.P1527217854044562175

`and(A010060(A002260(n+1)), A210225(n+1))`
-/

namespace A167364.P1527217854044562175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010060 (A002260 (n + 1)).toNat) (A210225 (n + 1))

end

end A167364.P1527217854044562175

namespace A167364

/-- `and(A010060(A002260(n+1)), A210225(n+1))` -/
def P1527217854044562175.Spec : Prop :=
  ∀ n, P1527217854044562175.a n = A167364 (n + 1)

end A167364

/-! ## A167364.P225029051395998245

`and(A010060(A002260(n+1)), A248727(n))`
-/

namespace A167364.P225029051395998245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010060 (A002260 (n + 1)).toNat) (A248727 n)

end

end A167364.P225029051395998245

namespace A167364

/-- `and(A010060(A002260(n+1)), A248727(n))` -/
def P225029051395998245.Spec : Prop :=
  ∀ n, P225029051395998245.a n = A167364 (n + 1)

end A167364

/-! ## A167364.P16052065385101661646

`dr(and(64, A158810(n+1)))`
-/

namespace A167364.P16052065385101661646
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (Int.land 64 (A158810 (n + 1)))

end

end A167364.P16052065385101661646

namespace A167364

/-- `dr(and(64, A158810(n+1)))` -/
def P16052065385101661646.Spec : Prop :=
  ∀ n, (P16052065385101661646.a n : ℤ) = A167364 (n + 1)

end A167364

/-!
# A167366: Triangle read by rows, 2*A047999 - A097806 (signed) = twice Sierpinski's gasket - the signed pair sum operator.

The programs for A167366, the canonical program `A167366.P4537059373881404542` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167366 has offset 0).

The definition of A167366 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A167366.P4537059373881404542

`A131127(n)%4`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A167366

/-- `A131127(n)%4` -/
def P4537059373881404542.Spec : Prop :=
  ∀ n, P4537059373881404542.a n = A167366 n

theorem P4537059373881404542.correct : P4537059373881404542.Spec := by
  intro n
  simp only [A167366]

end A167366

/-! ## A167366.P9828369196417790653

`and(A122553(n), A131127(n))`
-/

namespace A167366.P9828369196417790653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A122553 n) (A131127 n)

end

end A167366.P9828369196417790653

namespace A167366

/-- `and(A122553(n), A131127(n))` -/
def P9828369196417790653.Spec : Prop :=
  ∀ n, P9828369196417790653.a n = A167366 n

end A167366

/-! ## A167366.P1574594751408177471

`(A028326(n)-A167374(n))%4`
-/

namespace A167366.P1574594751408177471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028326 n - A167374 n) 4

end

end A167366.P1574594751408177471

namespace A167366

/-- `(A028326(n)-A167374(n))%4` -/
def P1574594751408177471.Spec : Prop :=
  ∀ n, P1574594751408177471.a n = A167366 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1574594751408177471.correct : P1574594751408177471.Spec := by
  sequence_tactic Tactics.offset_window_closers [A167366] [A167366.P1574594751408177471.a, A167366.P4537059373881404542.a] []

end A167366

/-! ## A167366.P15701785693415285019

`and(A131127(n), A147595(n+1))`
-/

namespace A167366.P15701785693415285019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A131127 n) (A147595 (n + 1))

end

end A167366.P15701785693415285019

namespace A167366

/-- `and(A131127(n), A147595(n+1))` -/
def P15701785693415285019.Spec : Prop :=
  ∀ n, P15701785693415285019.a n = A167366 n

end A167366

/-! ## A167366.P15034579000269258383

`and(A088578(n), A131127(n))`
-/

namespace A167366.P15034579000269258383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A088578 n) (A131127 n)

end

end A167366.P15034579000269258383

namespace A167366

/-- `and(A088578(n), A131127(n))` -/
def P15034579000269258383.Spec : Prop :=
  ∀ n, P15034579000269258383.a n = A167366 n

end A167366

/-! ## A167366.P486754258285462558

`and(A131127(n), A339771(n))`
-/

namespace A167366.P486754258285462558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A131127 n) (A339771 n)

end

end A167366.P486754258285462558

namespace A167366

/-- `and(A131127(n), A339771(n))` -/
def P486754258285462558.Spec : Prop :=
  ∀ n, P486754258285462558.a n = A167366 n

end A167366

/-! ## A167366.P3650177672762036010

`A010873(A131127(n))`
-/

namespace A167366.P3650177672762036010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A131127 n).toNat

end

end A167366.P3650177672762036010

namespace A167366

/-- `A010873(A131127(n))` -/
def P3650177672762036010.Spec : Prop :=
  ∀ n, P3650177672762036010.a n = A167366 n

end A167366

/-! ## A167366.P8492761290598454778

`and(A131127(n), A188161(n))`
-/

namespace A167366.P8492761290598454778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A131127 n) (A188161 n)

end

end A167366.P8492761290598454778

namespace A167366

/-- `and(A131127(n), A188161(n))` -/
def P8492761290598454778.Spec : Prop :=
  ∀ n, P8492761290598454778.a n = A167366 n

end A167366

/-! ## A167366.P9396708856573193355

`and(A131127(n), A191341(n+1))`
-/

namespace A167366.P9396708856573193355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A131127 n) (A191341 (n + 1))

end

end A167366.P9396708856573193355

namespace A167366

/-- `and(A131127(n), A191341(n+1))` -/
def P9396708856573193355.Spec : Prop :=
  ∀ n, P9396708856573193355.a n = A167366 n

end A167366

/-! ## A167366.P4533191892353001129

`and(A092841(n), A131127(n))`
-/

namespace A167366.P4533191892353001129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A092841 n) (A131127 n)

end

end A167366.P4533191892353001129

namespace A167366

/-- `and(A092841(n), A131127(n))` -/
def P4533191892353001129.Spec : Prop :=
  ∀ n, P4533191892353001129.a n = A167366 n

end A167366

/-! ## A167366.P10821933400971640135

`and(A127509(n+1), A131127(n))`
-/

namespace A167366.P10821933400971640135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127509 (n + 1)) (A131127 n)

end

end A167366.P10821933400971640135

namespace A167366

/-- `and(A127509(n+1), A131127(n))` -/
def P10821933400971640135.Spec : Prop :=
  ∀ n, P10821933400971640135.a n = A167366 n

end A167366

/-! ## A167366.P8193040108220484762

`and(A131127(n), A157831(n+1))`
-/

namespace A167366.P8193040108220484762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A131127 n) (A157831 (n + 1))

end

end A167366.P8193040108220484762

namespace A167366

/-- `and(A131127(n), A157831(n+1))` -/
def P8193040108220484762.Spec : Prop :=
  ∀ n, P8193040108220484762.a n = A167366 n

end A167366

/-!
# A167367: a(n) = sigma(n!!) where n!! is A006882(n).

The programs for A167367, the canonical program `A167367.P12696573703430145409` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167367 has offset 0).

The definition of A167367 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A167367.P12696573703430145409

`A000203(A006882(n))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A167367

/-- `A000203(A006882(n))` -/
def P12696573703430145409.Spec : Prop :=
  ∀ n, P12696573703430145409.a n = A167367 n

theorem P12696573703430145409.correct : P12696573703430145409.Spec := by
  intro n
  simp only [A167367]

end A167367

/-! ## A167367.P17565753910581604745

`∑{d}[a(n-2)*n, #]` with `a(0)=1, a(1)=1`
-/

namespace A167367.P17565753910581604745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A167367.P17565753910581604745

namespace A167367

/-- `∑{d}[a(n-2)*n, #]` -/
def P17565753910581604745.Spec : Prop :=
  ∀ n, (P17565753910581604745.a n : ℤ) = A167367 n

end A167367

/-! ## A167367.P7657066140631326968

`∑{d}[n!/a(n-1), #]` with `a(0)=1`
-/

namespace A167367.P7657066140631326968
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (Nat.factorial n : ℚ) / f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A167367.P7657066140631326968

namespace A167367

/-- `∑{d}[n!/a(n-1), #]` -/
def P7657066140631326968.Spec : Prop :=
  ∀ n, (P7657066140631326968.a n : ℤ) = A167367 n

end A167367

/-! ## A167367.P16234208848160569129

`∑{d}[∏[n/a(n-1)], #]` with `a(0)=1`
-/

namespace A167367.P16234208848160569129
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f2 =>
  (n : ℚ) / f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A167367.P16234208848160569129

namespace A167367

/-- `∑{d}[∏[n/a(n-1)], #]` -/
def P16234208848160569129.Spec : Prop :=
  ∀ n, (P16234208848160569129.a n : ℤ) = A167367 n

end A167367

/-! ## A167367.P12078214585583344466

`∑{d}[floor(n*a(floor(n/(2/n+1)))), #]` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A167367.P12078214585583344466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  n * f1 ⌊(n : ℚ) / (2 / (n : ℚ) + 1)⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A167367.P12078214585583344466

namespace A167367

/-- `∑{d}[floor(n*a(floor(n/(2/n+1)))), #]` -/
def P12078214585583344466.Spec : Prop :=
  ∀ n, (P12078214585583344466.a n : ℤ) = A167367 n

end A167367

/-!
# A167368: a(n) = sigma((n!!)!).

The programs for A167368, there is no canonical definition to state claims against.
-/

/-! ## A167368.P15126293500067571145

`A000203(A161563(n))`
-/

namespace A167368.P15126293500067571145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A161563 n).toNat

end

end A167368.P15126293500067571145

/-! ## A167368.P2386805217189898274

`A062569(A006882(n))`
-/

namespace A167368.P2386805217189898274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062569 (A006882 n).toNat

end

end A167368.P2386805217189898274

/-!
# A167371: Triangle, read by rows, given by [0,1,-1,0,0,0,0,0,0,0,0,...] DELTA [1,0,-1,1,0,0,0,0,0,0,0,...] where DELTA is the operator defined in A084938.

The programs for A167371, the canonical program `A167371.P6718491124523193789` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167371 has offset 0).

The definition of A167371 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A167371.P4841078989057851480

`char[4]+T(n-1,k-1)` with `a(0)=1`
-/

namespace A167371.P4841078989057851480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + SequenceMachineLib.triUpLeft a n

end

end A167371.P4841078989057851480

namespace A167371

/-- `char[4]+T(n-1,k-1)` -/
def P4841078989057851480.Spec : Prop :=
  ∀ n, (P4841078989057851480.a n : ℤ) = A167371 n

end A167371

/-! ## A167371.P13879767992296604170

`or(char[4], T(n-1,k-1))` with `a(0)=1`
-/

namespace A167371.P13879767992296604170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (if ∃ j, f1 j = n then 1 else 0) (SequenceMachineLib.triUpLeft a n)

end

end A167371.P13879767992296604170

namespace A167371

/-- `or(char[4], T(n-1,k-1))` -/
def P13879767992296604170.Spec : Prop :=
  ∀ n, (P13879767992296604170.a n : ℤ) = A167371 n

end A167371

/-! ## A167371.P15737852284659817488

`xor(char[4], T(n-1,k-1))` with `a(0)=1`
-/

namespace A167371.P15737852284659817488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (if ∃ j, f1 j = n then 1 else 0) (SequenceMachineLib.triUpLeft a n)

end

end A167371.P15737852284659817488

namespace A167371

/-- `xor(char[4], T(n-1,k-1))` -/
def P15737852284659817488.Spec : Prop :=
  ∀ n, (P15737852284659817488.a n : ℤ) = A167371 n

end A167371

/-! ## A167371.P6718491124523193789

`T(n-1,k-1)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=1`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A167371

/-- `T(n-1,k-1)` -/
def P6718491124523193789.Spec : Prop :=
  ∀ n, (P6718491124523193789.a n : ℤ) = A167371 n

theorem P6718491124523193789.correct : P6718491124523193789.Spec := by
  intro n
  simp only [A167371]

end A167371

/-! ## A167371.P3355127392845664969

`Δ[1+a(T(n-1,k))]²` with `a(0)=0`
-/

namespace A167371.P3355127392845664969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  1 + f1 (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A167371.P3355127392845664969

namespace A167371

/-- `Δ[1+a(T(n-1,k))]²` -/
def P3355127392845664969.Spec : Prop :=
  ∀ n, P3355127392845664969.a n = A167371 n

end A167371

/-! ## A167371.P5884757003286579368

`Δ[row(T(n-1,k))+1]²` with `a(0)=0`
-/

namespace A167371.P5884757003286579368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  SequenceMachineLib.triRow (SequenceMachineLib.triUp f1 n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A167371.P5884757003286579368

namespace A167371

/-- `Δ[row(T(n-1,k))+1]²` -/
def P5884757003286579368.Spec : Prop :=
  ∀ n, P5884757003286579368.a n = A167371 n

end A167371

/-! ## A167371.P2842780652713144162

`abs(Δ[row(T(n-1,k))+1])` with `a(0)=2, a(1)=1`
-/

namespace A167371.P2842780652713144162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  SequenceMachineLib.triRow (SequenceMachineLib.triUp f1 n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ)|

end

end A167371.P2842780652713144162

namespace A167371

/-- `abs(Δ[row(T(n-1,k))+1])` -/
def P2842780652713144162.Spec : Prop :=
  ∀ n, P2842780652713144162.a n = A167371 n

end A167371

/-! ## A167371.P8358126216849449106

`C(T(n-2,k-1), row(n)-col(n))` with `a(0)=1`
-/

namespace A167371.P8358126216849449106
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (SequenceMachineLib.triUp2Left a n) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A167371.P8358126216849449106

namespace A167371

/-- `C(T(n-2,k-1), row(n)-col(n))` -/
def P8358126216849449106.Spec : Prop :=
  ∀ n, (P8358126216849449106.a n : ℤ) = A167371 n

end A167371

/-! ## A167371.P11496120084664323865

`Δ[char[∑[n+1-char[1]]]]²`
-/

namespace A167371.P11496120084664323865
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ((if ∃ j, f4 j = n then 1 else 0 : ℕ) : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A167371.P11496120084664323865

namespace A167371

/-- `Δ[char[∑[n+1-char[1]]]]²` -/
def P11496120084664323865.Spec : Prop :=
  ∀ n, P11496120084664323865.a n = A167371 n

end A167371

/-! ## A167371.P7836259081456192974

`C(T(n-1,k), row(n)-col(n))` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A167371.P7836259081456192974
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  Nat.choose (SequenceMachineLib.triUp a n) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A167371.P7836259081456192974

namespace A167371

/-- `C(T(n-1,k), row(n)-col(n))` -/
def P7836259081456192974.Spec : Prop :=
  ∀ n, (P7836259081456192974.a n : ℤ) = A167371 n

end A167371

/-! ## A167371.P11569462140365712410

`char[C(ceil(n/2), 2)+n]-char[1]`
-/

namespace A167371.P11569462140365712410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈(n : ℚ) / 2⌉.toNat 2 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A167371.P11569462140365712410

namespace A167371

/-- `char[C(ceil(n/2), 2)+n]-char[1]` -/
def P11569462140365712410.Spec : Prop :=
  ∀ n, P11569462140365712410.a n = A167371 n

end A167371

/-! ## A167371.P9147329773554852006

`T(col(n)-1, row(n)-(T(n-1,k)+1))` with `a(0)=1`
-/

namespace A167371.P9147329773554852006
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - 1) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triUp a n + 1 : ℤ))

end

end A167371.P9147329773554852006

namespace A167371

/-- `T(col(n)-1, row(n)-(T(n-1,k)+1))` -/
def P9147329773554852006.Spec : Prop :=
  ∀ n, (P9147329773554852006.a n : ℤ) = A167371 n

end A167371

/-! ## A167371.P9100185521988779653

`char[∑[∑[n]%(n+1)-1]]-char[1]`
-/

namespace A167371.P9100185521988779653
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f3 j) % (n + 1) : ℕ) : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - ((if ∃ j, f4 j = n then 1 else 0 : ℕ) : ℤ)

end

end A167371.P9100185521988779653

namespace A167371

/-- `char[∑[∑[n]%(n+1)-1]]-char[1]` -/
def P9100185521988779653.Spec : Prop :=
  ∀ n, P9100185521988779653.a n = A167371 n

end A167371

/-! ## A167371.P11857695239431899858

`C(col(n)^C(2, row(n)), row(n)-col(n))`
-/

namespace A167371.P11857695239431899858
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol n ^ Nat.choose 2 (SequenceMachineLib.triRow n)) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A167371.P11857695239431899858

namespace A167371

/-- `C(col(n)^C(2, row(n)), row(n)-col(n))` -/
def P11857695239431899858.Spec : Prop :=
  ∀ n, (P11857695239431899858.a n : ℤ) = A167371 n

end A167371

/-! ## A167371.P1041741161145662271

`C(C(col(n), C(2, row(n))), row(n)-col(n))`
-/

namespace A167371.P1041741161145662271
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose (SequenceMachineLib.triCol n) (Nat.choose 2 (SequenceMachineLib.triRow n))) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A167371.P1041741161145662271

namespace A167371

/-- `C(C(col(n), C(2, row(n))), row(n)-col(n))` -/
def P1041741161145662271.Spec : Prop :=
  ∀ n, (P1041741161145662271.a n : ℤ) = A167371 n

end A167371

/-! ## A167371.P5641293102913037873

`a(char[C(ceil(n/2), 2)+n]+1)` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A167371.P5641293102913037873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈(n : ℚ) / 2⌉.toNat 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  a ((if ∃ j, f1 j = n then 1 else 0) + 1)

end

end A167371.P5641293102913037873

namespace A167371

/-- `a(char[C(ceil(n/2), 2)+n]+1)` -/
def P5641293102913037873.Spec : Prop :=
  ∀ n, (P5641293102913037873.a n : ℤ) = A167371 n

end A167371

/-! ## A167371.P7127933795626385609

`T(col(n)-T(col(n)*T(n-1,k), T(n-1,k+1)), row(n)-1)` with `a(0)=1`
-/

namespace A167371.P7127933795626385609
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - ((SequenceMachineLib.triAt a (SequenceMachineLib.triCol n * SequenceMachineLib.triUp a n : ℤ) ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) : ℕ) : ℤ)) ((SequenceMachineLib.triRow n : ℤ) - 1)

end

end A167371.P7127933795626385609

namespace A167371

/-- `T(col(n)-T(col(n)*T(n-1,k), T(n-1,k+1)), row(n)-1)` -/
def P7127933795626385609.Spec : Prop :=
  ∀ n, (P7127933795626385609.a n : ℤ) = A167371 n

end A167371

/-! ## A167371.P8517463600843263597

`A131034(n)%2`
-/

namespace A167371.P8517463600843263597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A131034 n) 2

end

end A167371.P8517463600843263597

namespace A167371

/-- `A131034(n)%2` -/
def P8517463600843263597.Spec : Prop :=
  ∀ n, P8517463600843263597.a n = A167371 n

end A167371

/-! ## A167371.P14146523864108420101

`A167684(n)%2`
-/

namespace A167371.P14146523864108420101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A167684 n) 2

end

end A167371.P14146523864108420101

namespace A167371

/-- `A167684(n)%2` -/
def P14146523864108420101.Spec : Prop :=
  ∀ n, P14146523864108420101.a n = A167371 n

end A167371

/-! ## A167371.P6214288231472522375

`A097806(n)-char[1]`
-/

namespace A167371.P6214288231472522375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097806 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A167371.P6214288231472522375

namespace A167371

/-- `A097806(n)-char[1]` -/
def P6214288231472522375.Spec : Prop :=
  ∀ n, P6214288231472522375.a n = A167371 n

end A167371

/-!
# A167372: a(n) = A120301(A123944(n))/A058313(A123944(n)).

The programs for A167372, there is no canonical definition to state claims against.
-/

/-! ## A167372.P2405518856645642327

`A176172(A001358(n+1)+A000244(n))`
-/

namespace A167372.P2405518856645642327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176172 (A001358 (n + 1) + A000244 n).toNat

end

end A167372.P2405518856645642327

/-! ## A167372.P15774230250694708827

`A007529(A286001(n+1)%A343433(n+5))`
-/

namespace A167372.P15774230250694708827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007529 (Int.tmod (A286001 (n + 1)) (A343433 (n + 5))).toNat

end

end A167372.P15774230250694708827

/-!
# A167373: Expansion of (1+x)*(3*x+1)/(1+x+x^2).

The programs for A167373, the canonical program `A167373.P10023045407253457833` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167373 has offset 0).

The definition of A167373 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+4x+3x^2)/(1+x+x^2))` (program `A167373.P10023045407253457833`, by `A167373.P10023045407253457833.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A167373.P10023045407253457833

`ogf((1+4x+3x^2)/(1+x+x^2))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A167373

/-- `ogf((1+4x+3x^2)/(1+x+x^2))` -/
def P10023045407253457833.Spec : Prop :=
  ∀ n, P10023045407253457833.a n = A167373 n

theorem P10023045407253457833.correct : P10023045407253457833.Spec := by
  intro n
  simp only [A167373]

end A167373

/-!
# A167374: Triangle, read by rows, given by [ -1,1,0,0,0,0,0,0,0,...] DELTA [1,0,0,0,0,0,0,0,0,...] where DELTA is the operator defined in A084938.

The programs for A167374, the canonical program `A167374.P10274264666879591430` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167374 has offset 0).

The definition of A167374 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A167374.P10274264666879591430

`floor((A002260(n+1)+2)/(A003056(n)+2))*(-1)^(A002260(n+1)+A003056(n)+1)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A167374

/-- `floor((A002260(n+1)+2)/(A003056(n)+2))*(-1)^(A002260(n+1)+A003056(n)+1)` -/
def P10274264666879591430.Spec : Prop :=
  ∀ n, P10274264666879591430.a n = (A167374 n : ℚ)

end A167374

/-! ## A167374.P11205926674346790161

`T(n-1,k-1)` with `a(0)=1, a(1)=-1`
-/

namespace A167374.P11205926674346790161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n a =>
  SequenceMachineLib.triUpLeft a n

end

end A167374.P11205926674346790161

namespace A167374

/-- `T(n-1,k-1)` -/
def P11205926674346790161.Spec : Prop :=
  ∀ n, P11205926674346790161.a n = A167374 n

end A167374

/-! ## A167374.P27925630399233725

`Δ[Δ[-row(n)]]`
-/

namespace A167374.P27925630399233725
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(SequenceMachineLib.triRow n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A167374.P27925630399233725

namespace A167374

/-- `Δ[Δ[-row(n)]]` -/
def P27925630399233725.Spec : Prop :=
  ∀ n, P27925630399233725.a n = A167374 n

end A167374

/-! ## A167374.P13342229891849416616

`Δ[Δ[-comp[∑[n]]]]`
-/

namespace A167374.P13342229891849416616
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A167374.P13342229891849416616

namespace A167374

/-- `Δ[Δ[-comp[∑[n]]]]` -/
def P13342229891849416616.Spec : Prop :=
  ∀ n, P13342229891849416616.a n = A167374 n

end A167374

/-! ## A167374.P9972910864551911779

`log2(ratio[acot(char[∑[n-1]])])`
-/

namespace A167374.P9972910864551911779
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) / f1 n)

end

end A167374.P9972910864551911779

namespace A167374

/-- `log2(ratio[acot(char[∑[n-1]])])` -/
def P9972910864551911779.Spec : Prop :=
  ∀ n, P9972910864551911779.a n = (A167374 n : ℝ)

end A167374

/-! ## A167374.P8612581470537347530

`(T(n,k-1)+T(n-1,k))*(T(n-1,k+1)-1)` with `a(0)=1`
-/

namespace A167374.P8612581470537347530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triLeft a n + SequenceMachineLib.triUp a n) * (SequenceMachineLib.triUpRight a n - 1)

end

end A167374.P8612581470537347530

namespace A167374

/-- `(T(n,k-1)+T(n-1,k))*(T(n-1,k+1)-1)` -/
def P8612581470537347530.Spec : Prop :=
  ∀ n, P8612581470537347530.a n = A167374 n

end A167374

/-! ## A167374.P2378420445260668440

`(T(n-1,k+1)-1)*T(n-1,k)-T(n,k-1)` with `a(0)=1`
-/

namespace A167374.P2378420445260668440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpRight a n - 1) * SequenceMachineLib.triUp a n - SequenceMachineLib.triLeft a n

end

end A167374.P2378420445260668440

namespace A167374

/-- `(T(n-1,k+1)-1)*T(n-1,k)-T(n,k-1)` -/
def P2378420445260668440.Spec : Prop :=
  ∀ n, P2378420445260668440.a n = A167374 n

end A167374

/-! ## A167374.P5609150051784265569

`(T(n,k-1)+T(n-1,k))*(T(n-2,k)-1)` with `a(0)=1`
-/

namespace A167374.P5609150051784265569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triLeft a n + SequenceMachineLib.triUp a n) * (SequenceMachineLib.triUp2 a n - 1)

end

end A167374.P5609150051784265569

namespace A167374

/-- `(T(n,k-1)+T(n-1,k))*(T(n-2,k)-1)` -/
def P5609150051784265569.Spec : Prop :=
  ∀ n, P5609150051784265569.a n = A167374 n

end A167374

/-! ## A167374.P10977897985224120806

`(T(n-2,k)-1)*T(n-1,k)-T(n,k-1)` with `a(0)=1`
-/

namespace A167374.P10977897985224120806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp2 a n - 1) * SequenceMachineLib.triUp a n - SequenceMachineLib.triLeft a n

end

end A167374.P10977897985224120806

namespace A167374

/-- `(T(n-2,k)-1)*T(n-1,k)-T(n,k-1)` -/
def P10977897985224120806.Spec : Prop :=
  ∀ n, P10977897985224120806.a n = A167374 n

end A167374

/-! ## A167374.P5138779201225604296

`T(T(n-1,k+1), 2)-T(col(n), row(n)-1)` with `a(0)=1`
-/

namespace A167374.P5138779201225604296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) 2 - SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triRow n : ℤ) - 1)

end

end A167374.P5138779201225604296

namespace A167374

/-- `T(T(n-1,k+1), 2)-T(col(n), row(n)-1)` -/
def P5138779201225604296.Spec : Prop :=
  ∀ n, P5138779201225604296.a n = A167374 n

end A167374

/-! ## A167374.P10405667434808354780

`T(T(n-1,k), 2)-T(col(n), row(n)-1)` with `a(0)=1`
-/

namespace A167374.P10405667434808354780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUp a n) 2 - SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triRow n : ℤ) - 1)

end

end A167374.P10405667434808354780

namespace A167374

/-- `T(T(n-1,k), 2)-T(col(n), row(n)-1)` -/
def P10405667434808354780.Spec : Prop :=
  ∀ n, P10405667434808354780.a n = A167374 n

end A167374

/-! ## A167374.P8406008185251511586

`A101038(n)%2`
-/

namespace A167374.P8406008185251511586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A101038 n) 2

end

end A167374.P8406008185251511586

namespace A167374

/-- `A101038(n)%2` -/
def P8406008185251511586.Spec : Prop :=
  ∀ n, P8406008185251511586.a n = A167374 n

end A167374

/-! ## A167374.P14091504855562048007

`A112295(n)%2`
-/

namespace A167374.P14091504855562048007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A112295 n) 2

end

end A167374.P14091504855562048007

namespace A167374

/-- `A112295(n)%2` -/
def P14091504855562048007.Spec : Prop :=
  ∀ n, P14091504855562048007.a n = A167374 n

end A167374

/-! ## A167374.P18193297847521441330

`A113141(n)%2`
-/

namespace A167374.P18193297847521441330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113141 n) 2

end

end A167374.P18193297847521441330

namespace A167374

/-- `A113141(n)%2` -/
def P18193297847521441330.Spec : Prop :=
  ∀ n, P18193297847521441330.a n = A167374 n

end A167374

/-! ## A167374.P4905987954133904996

`A186827(n)%2`
-/

namespace A167374.P4905987954133904996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A186827 n) 2

end

end A167374.P4905987954133904996

namespace A167374

/-- `A186827(n)%2` -/
def P4905987954133904996.Spec : Prop :=
  ∀ n, P4905987954133904996.a n = A167374 n

end A167374

/-! ## A167374.P382926096643215638

`-Δ[A023531(n)]`
-/

namespace A167374.P382926096643215638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A167374.P382926096643215638

namespace A167374

/-- `-Δ[A023531(n)]` -/
def P382926096643215638.Spec : Prop :=
  ∀ n, P382926096643215638.a n = A167374 n

end A167374

/-! ## A167374.P8318729733409434604

`-A103452(n+1)`
-/

namespace A167374.P8318729733409434604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A103452 (n + 1)

end

end A167374.P8318729733409434604

namespace A167374

/-- `-A103452(n+1)` -/
def P8318729733409434604.Spec : Prop :=
  ∀ n, P8318729733409434604.a n = A167374 n

end A167374

/-! ## A167374.P15884149642881593050

`A378931(n+1)%2`
-/

namespace A167374.P15884149642881593050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A378931 (n + 1)) 2

end

end A167374.P15884149642881593050

namespace A167374

/-- `A378931(n+1)%2` -/
def P15884149642881593050.Spec : Prop :=
  ∀ n, P15884149642881593050.a n = A167374 n

end A167374

/-! ## A167374.P2721896653584672859

`-Δ[A073423(n+1)]`
-/

namespace A167374.P2721896653584672859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073423 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A167374.P2721896653584672859

namespace A167374

/-- `-Δ[A073423(n+1)]` -/
def P2721896653584672859.Spec : Prop :=
  ∀ n, P2721896653584672859.a n = A167374 n

end A167374

/-! ## A167374.P1126687499248752184

`A062157(A134082(n))`
-/

namespace A167374.P1126687499248752184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A134082 n).toNat

end

end A167374.P1126687499248752184

namespace A167374

/-- `A062157(A134082(n))` -/
def P1126687499248752184.Spec : Prop :=
  ∀ n, P1126687499248752184.a n = A167374 n

end A167374

/-!
# A167375: a(n)=3*a(n-1)-a(n-2) with a(0)=1, a(1)=3, a(2)=11.

The programs for A167375, the canonical program `A167375.P17977076192969846111` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167375 has offset 0).

The definition of A167375 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-a(n-2)` (program `A167375.P17977076192969846111`, by `A167375.P17977076192969846111.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A167375.P3624163569233167208

`ogf((1+3x^2)/(1-3x+x^2))`
-/

namespace A167375.P3624163569233167208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 3] [1, -3, 1] n

end

end A167375.P3624163569233167208

namespace A167375

/-- `ogf((1+3x^2)/(1-3x+x^2))` -/
def P3624163569233167208.Spec : Prop :=
  ∀ n, P3624163569233167208.a n = A167375 n

/-- Found by the tactic `generating_function`. -/
theorem P3624163569233167208.correct : P3624163569233167208.Spec := by
  sequence_tactic Tactics.generating_function [A167375] [A167375.P3624163569233167208.a, A167375.P17977076192969846111.a] [] {numerator := [1, 0, 3], denominator := [1, -3, 1], expansion := "program", seeds := 3, shifts := [1, 2], features := []}

end A167375

/-! ## A167375.P17977076192969846111

`3*a(n-1)-a(n-2)` with `a(0)=1, a(1)=3, a(2)=11`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A167375

/-- `3*a(n-1)-a(n-2)` -/
def P17977076192969846111.Spec : Prop :=
  ∀ n, P17977076192969846111.a n = A167375 n

theorem P17977076192969846111.correct : P17977076192969846111.Spec := by
  intro n
  simp only [A167375]

end A167375

/-! ## A167375.P7539442388548988468

`record[a(n-2)-a(n-1)]` with `a(0)=1, a(1)=-5, a(2)=3`
-/

namespace A167375.P7539442388548988468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -5, 3] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A167375.P7539442388548988468

namespace A167375

/-- `record[a(n-2)-a(n-1)]` -/
def P7539442388548988468.Spec : Prop :=
  ∀ n, P7539442388548988468.a n = A167375 n

end A167375

/-! ## A167375.P8211432719341068894

`a(n-1)+a(n-1)+a(n-1)-a(n-2)` with `a(0)=1, a(1)=3, a(2)=11`
-/

namespace A167375.P8211432719341068894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 11] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - a (n - 2)))

end

end A167375.P8211432719341068894

namespace A167375

/-- `a(n-1)+a(n-1)+a(n-1)-a(n-2)` -/
def P8211432719341068894.Spec : Prop :=
  ∀ n, P8211432719341068894.a n = A167375 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8211432719341068894.correct : P8211432719341068894.Spec := by
  sequence_tactic Tactics.unfold_ring [A167375] [A167375.P8211432719341068894.a, A167375.P17977076192969846111.a] []

end A167375

/-! ## A167375.P13774689960724001758

`a(n-1)-(a(n-2)-a(n-1)-a(n-1))` with `a(0)=1, a(1)=3, a(2)=11`
-/

namespace A167375.P13774689960724001758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 11] fun n a =>
  a (n - 1) - (a (n - 2) - a (n - 1) - a (n - 1))

end

end A167375.P13774689960724001758

namespace A167375

/-- `a(n-1)-(a(n-2)-a(n-1)-a(n-1))` -/
def P13774689960724001758.Spec : Prop :=
  ∀ n, P13774689960724001758.a n = A167375 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13774689960724001758.correct : P13774689960724001758.Spec := by
  sequence_tactic Tactics.unfold_ring [A167375] [A167375.P13774689960724001758.a, A167375.P17977076192969846111.a] []

end A167375

/-! ## A167375.P18076545268375085171

`A054888(n)-A052995(n)`
-/

namespace A167375.P18076545268375085171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054888 n - A052995 n

end

end A167375.P18076545268375085171

namespace A167375

/-- `A054888(n)-A052995(n)` -/
def P18076545268375085171.Spec : Prop :=
  ∀ n, P18076545268375085171.a n = A167375 n

end A167375

/-! ## A167375.P716092723108613990

`A097134(n)+A192908(n)-1`
-/

namespace A167375.P716092723108613990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097134 n + (A192908 n - 1)

end

end A167375.P716092723108613990

namespace A167375

/-- `A097134(n)+A192908(n)-1` -/
def P716092723108613990.Spec : Prop :=
  ∀ n, P716092723108613990.a n = A167375 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P716092723108613990.correct : P716092723108613990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167375] [A167375.P716092723108613990.a, A167375.P17977076192969846111.a] [A097134, A097134.P3214108059133272328.a, A192908, A192908.P4007311795250061469.a, A000045, A000045.P1633355882836688186.a]

end A167375

/-! ## A167375.P3189092127723611224

`A001354(n)-A006355(A103517(n))`
-/

namespace A167375.P3189092127723611224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001354 n - A006355 (A103517 n).toNat

end

end A167375.P3189092127723611224

namespace A167375

/-- `A001354(n)-A006355(A103517(n))` -/
def P3189092127723611224.Spec : Prop :=
  ∀ n, P3189092127723611224.a n = A167375 n

end A167375

/-! ## A167375.P1510260586727255031

`A229339(A008574(n))-A052995(n)`
-/

namespace A167375.P1510260586727255031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229339 (A008574 n).toNat - A052995 n

end

end A167375.P1510260586727255031

namespace A167375

/-- `A229339(A008574(n))-A052995(n)` -/
def P1510260586727255031.Spec : Prop :=
  ∀ n, P1510260586727255031.a n = A167375 n

end A167375

/-! ## A167375.P6940519774930884215

`A099857(n)-A303427(A008574(n))`
-/

namespace A167375.P6940519774930884215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099857 n - A303427 (A008574 n).toNat

end

end A167375.P6940519774930884215

namespace A167375

/-- `A099857(n)-A303427(A008574(n))` -/
def P6940519774930884215.Spec : Prop :=
  ∀ n, P6940519774930884215.a n = A167375 n

end A167375

/-! ## A167375.P15079900579063161476

`record[A022095(A014681(n))-A022086(n)]`
-/

namespace A167375.P15079900579063161476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 (A014681 n).toNat - A022086 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A167375.P15079900579063161476

namespace A167375

/-- `record[A022095(A014681(n))-A022086(n)]` -/
def P15079900579063161476.Spec : Prop :=
  ∀ n, P15079900579063161476.a n = A167375 n

end A167375

/-! ## A167375.P17274083107077949565

`A022095(2*n)-A022086(A014681(2*n))`
-/

namespace A167375.P17274083107077949565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 (2 * n) - A022086 (A014681 (2 * n)).toNat

end

end A167375.P17274083107077949565

namespace A167375

/-- `A022095(2*n)-A022086(A014681(2*n))` -/
def P17274083107077949565.Spec : Prop :=
  ∀ n, P17274083107077949565.a n = A167375 n

end A167375

/-! ## A167375.P10860129858189861640

`A055850(n)%Δ[A002878(n)]`
-/

namespace A167375.P10860129858189861640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002878 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055850 n) (f1 (n + 1) - f1 n)

end

end A167375.P10860129858189861640

namespace A167375

/-- `A055850(n)%Δ[A002878(n)]` -/
def P10860129858189861640.Spec : Prop :=
  ∀ n, P10860129858189861640.a n = A167375 n

end A167375

/-! ## A167375.P9629340950225013709

`A022130(2*n)%A013655(2*n)`
-/

namespace A167375.P9629340950225013709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022130 (2 * n)) (A013655 (2 * n))

end

end A167375.P9629340950225013709

namespace A167375

/-- `A022130(2*n)%A013655(2*n)` -/
def P9629340950225013709.Spec : Prop :=
  ∀ n, P9629340950225013709.a n = A167375 n

end A167375

/-! ## A167375.P18128378598615800387

`A022098(2*n)%A022086(2*n+1)`
-/

namespace A167375.P18128378598615800387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022098 (2 * n)) (A022086 (2 * n + 1))

end

end A167375.P18128378598615800387

namespace A167375

/-- `A022098(2*n)%A022086(2*n+1)` -/
def P18128378598615800387.Spec : Prop :=
  ∀ n, P18128378598615800387.a n = A167375 n

end A167375

/-! ## A167375.P3877110351096628481

`A022323(2*n)%A022308(2*n+1)`
-/

namespace A167375.P3877110351096628481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022323 (2 * n)) (A022308 (2 * n + 1))

end

end A167375.P3877110351096628481

namespace A167375

/-- `A022323(2*n)%A022308(2*n+1)` -/
def P3877110351096628481.Spec : Prop :=
  ∀ n, P3877110351096628481.a n = A167375 n

end A167375

/-! ## A167375.P1295540793084611937

`A022100(A005843(n))%A052952(2*(n+1))`
-/

namespace A167375.P1295540793084611937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022100 (A005843 n).toNat) (A052952 (2 * (n + 1)))

end

end A167375.P1295540793084611937

namespace A167375

/-- `A022100(A005843(n))%A052952(2*(n+1))` -/
def P1295540793084611937.Spec : Prop :=
  ∀ n, P1295540793084611937.a n = A167375 n

end A167375

/-! ## A167375.P8306045529208842609

`A022106(2*n+1)%A013655(2*n)`
-/

namespace A167375.P8306045529208842609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022106 (2 * n + 1)) (A013655 (2 * n))

end

end A167375.P8306045529208842609

namespace A167375

/-- `A022106(2*n+1)%A013655(2*n)` -/
def P8306045529208842609.Spec : Prop :=
  ∀ n, P8306045529208842609.a n = A167375 n

end A167375

/-! ## A167375.P8421410722313774506

`A185691(2*n)%A000204(2*(n+1))`
-/

namespace A167375.P8421410722313774506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A185691 (2 * n)) (A000204 (2 * (n + 1)))

end

end A167375.P8421410722313774506

namespace A167375

/-- `A185691(2*n)%A000204(2*(n+1))` -/
def P8421410722313774506.Spec : Prop :=
  ∀ n, P8421410722313774506.a n = A167375 n

end A167375

/-!
# A167376: Complement of the partition numbers.

The programs for A167376, the canonical program `A167376.P6082954260689615878` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167376 has offset 1).

The definition of A167376 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A167376.P2603991274837965886

`comp[A000041(n)]`
-/

namespace A167376.P2603991274837965886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P2603991274837965886

namespace A167376

/-- `comp[A000041(n)]` -/
def P2603991274837965886.Spec : Prop :=
  ∀ n, (P2603991274837965886.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P13834243847759757277

`comp[A059982(n)]`
-/

namespace A167376.P13834243847759757277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059982 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P13834243847759757277

namespace A167376

/-- `comp[A059982(n)]` -/
def P13834243847759757277.Spec : Prop :=
  ∀ n, (P13834243847759757277.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P2743525121705920292

`comp[A119620(n)]`
-/

namespace A167376.P2743525121705920292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119620 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P2743525121705920292

namespace A167376

/-- `comp[A119620(n)]` -/
def P2743525121705920292.Spec : Prop :=
  ∀ n, (P2743525121705920292.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P5731909417437828222

`comp[A140207(n)]`
-/

namespace A167376.P5731909417437828222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140207 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P5731909417437828222

namespace A167376

/-- `comp[A140207(n)]` -/
def P5731909417437828222.Spec : Prop :=
  ∀ n, (P5731909417437828222.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P5602909578054917091

`comp[A173238(n)]`
-/

namespace A167376.P5602909578054917091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173238 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P5602909578054917091

namespace A167376

/-- `comp[A173238(n)]` -/
def P5602909578054917091.Spec : Prop :=
  ∀ n, (P5602909578054917091.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P219438227786292213

`comp[A213598(n)]`
-/

namespace A167376.P219438227786292213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213598 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P219438227786292213

namespace A167376

/-- `comp[A213598(n)]` -/
def P219438227786292213.Spec : Prop :=
  ∀ n, (P219438227786292213.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P15446316124231911965

`comp[∑[A002865(n)]]`
-/

namespace A167376.P15446316124231911965
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P15446316124231911965

namespace A167376

/-- `comp[∑[A002865(n)]]` -/
def P15446316124231911965.Spec : Prop :=
  ∀ n, (P15446316124231911965.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P13634386692291992648

`comp[A238343(∑[n])]`
-/

namespace A167376.P13634386692291992648
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238343 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P13634386692291992648

namespace A167376

/-- `comp[A238343(∑[n])]` -/
def P13634386692291992648.Spec : Prop :=
  ∀ n, (P13634386692291992648.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P10336348782672690034

`comp[record[A035363(n)]]`
-/

namespace A167376.P10336348782672690034
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P10336348782672690034

namespace A167376

/-- `comp[record[A035363(n)]]` -/
def P10336348782672690034.Spec : Prop :=
  ∀ n, (P10336348782672690034.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P2975213590215341635

`comp[record[A035377(n)]]`
-/

namespace A167376.P2975213590215341635
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P2975213590215341635

namespace A167376

/-- `comp[record[A035377(n)]]` -/
def P2975213590215341635.Spec : Prop :=
  ∀ n, (P2975213590215341635.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P13798955685587888674

`comp[A000065(n)+1]`
-/

namespace A167376.P13798955685587888674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P13798955685587888674

namespace A167376

/-- `comp[A000065(n)+1]` -/
def P13798955685587888674.Spec : Prop :=
  ∀ n, (P13798955685587888674.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P10311046920486335737

`comp[A027293(n+1)]`
-/

namespace A167376.P10311046920486335737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027293 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P10311046920486335737

namespace A167376

/-- `comp[A027293(n+1)]` -/
def P10311046920486335737.Spec : Prop :=
  ∀ n, (P10311046920486335737.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P12627887589612086407

`comp[A072871(n+1)]`
-/

namespace A167376.P12627887589612086407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072871 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P12627887589612086407

namespace A167376

/-- `comp[A072871(n+1)]` -/
def P12627887589612086407.Spec : Prop :=
  ∀ n, (P12627887589612086407.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P6082954260689615878

`comp[A092080(n+1)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A167376

/-- `comp[A092080(n+1)]` -/
def P6082954260689615878.Spec : Prop :=
  ∀ n, (P6082954260689615878.a n : ℤ) = A167376 (n + 1)

theorem P6082954260689615878.correct : P6082954260689615878.Spec := by
  intro n
  simp only [A167376, Nat.add_sub_cancel]

end A167376

/-! ## A167376.P10828279455682371604

`comp[A168017(n+1)]`
-/

namespace A167376.P10828279455682371604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168017 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P10828279455682371604

namespace A167376

/-- `comp[A168017(n+1)]` -/
def P10828279455682371604.Spec : Prop :=
  ∀ n, (P10828279455682371604.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P14708613250271179975

`comp[A035363(2*n)]`
-/

namespace A167376.P14708613250271179975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P14708613250271179975

namespace A167376

/-- `comp[A035363(2*n)]` -/
def P14708613250271179975.Spec : Prop :=
  ∀ n, (P14708613250271179975.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P5012051179206792167

`comp[A035444(4*n)]`
-/

namespace A167376.P5012051179206792167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 (4 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P5012051179206792167

namespace A167376

/-- `comp[A035444(4*n)]` -/
def P5012051179206792167.Spec : Prop :=
  ∀ n, (P5012051179206792167.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P7489542034468006232

`comp[A072233(2*n²)]`
-/

namespace A167376.P7489542034468006232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072233 (2 * n ^ 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P7489542034468006232

namespace A167376

/-- `comp[A072233(2*n²)]` -/
def P7489542034468006232.Spec : Prop :=
  ∀ n, (P7489542034468006232.a n : ℤ) = A167376 (n + 1)

end A167376

/-! ## A167376.P1297788234505537012

`comp[A058399(∑[n]+1)]`
-/

namespace A167376.P1297788234505537012
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058399 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167376.P1297788234505537012

namespace A167376

/-- `comp[A058399(∑[n]+1)]` -/
def P1297788234505537012.Spec : Prop :=
  ∀ n, (P1297788234505537012.a n : ℤ) = A167376 (n + 1)

end A167376

/-!
# A167377: Complement of the range of A000009.

The programs for A167377, the canonical program `A167377.P6654953178493060442` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167377 has offset 1).

The definition of A167377 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A167377.P3054038640182909641

`comp[A000009(n)]`
-/

namespace A167377.P3054038640182909641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P3054038640182909641

namespace A167377

/-- `comp[A000009(n)]` -/
def P3054038640182909641.Spec : Prop :=
  ∀ n, (P3054038640182909641.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P13327378006295220324

`comp[A172033(n)]`
-/

namespace A167377.P13327378006295220324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172033 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P13327378006295220324

namespace A167377

/-- `comp[A172033(n)]` -/
def P13327378006295220324.Spec : Prop :=
  ∀ n, (P13327378006295220324.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P17485370365133076088

`comp[A173305(n)]`
-/

namespace A167377.P17485370365133076088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173305 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P17485370365133076088

namespace A167377

/-- `comp[A173305(n)]` -/
def P17485370365133076088.Spec : Prop :=
  ∀ n, (P17485370365133076088.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P7570159066720729710

`comp[A219347(n)]`
-/

namespace A167377.P7570159066720729710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P7570159066720729710

namespace A167377

/-- `comp[A219347(n)]` -/
def P7570159066720729710.Spec : Prop :=
  ∀ n, (P7570159066720729710.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P14386851947111500024

`comp[abs(A081360(n))]`
-/

namespace A167377.P14386851947111500024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A081360 n|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P14386851947111500024

namespace A167377

/-- `comp[abs(A081360(n))]` -/
def P14386851947111500024.Spec : Prop :=
  ∀ n, (P14386851947111500024.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P15095140414986750288

`comp[A054242(∑[n])]`
-/

namespace A167377.P15095140414986750288
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054242 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P15095140414986750288

namespace A167377

/-- `comp[A054242(∑[n])]` -/
def P15095140414986750288.Spec : Prop :=
  ∀ n, (P15095140414986750288.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P13064597042486423051

`comp[∑[A087897(n)]]`
-/

namespace A167377.P13064597042486423051
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P13064597042486423051

namespace A167377

/-- `comp[∑[A087897(n)]]` -/
def P13064597042486423051.Spec : Prop :=
  ∀ n, (P13064597042486423051.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P2631596303804063727

`comp[A284593(∑[n])]`
-/

namespace A167377.P2631596303804063727
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284593 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P2631596303804063727

namespace A167377

/-- `comp[A284593(∑[n])]` -/
def P2631596303804063727.Spec : Prop :=
  ∀ n, (P2631596303804063727.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P12470751660116531032

`comp[A364916(∑[n])]`
-/

namespace A167377.P12470751660116531032
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364916 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P12470751660116531032

namespace A167377

/-- `comp[A364916(∑[n])]` -/
def P12470751660116531032.Spec : Prop :=
  ∀ n, (P12470751660116531032.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P15093730037610674277

`comp[Δ[A035457(n)]]`
-/

namespace A167377.P15093730037610674277
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P15093730037610674277

namespace A167377

/-- `comp[Δ[A035457(n)]]` -/
def P15093730037610674277.Spec : Prop :=
  ∀ n, (P15093730037610674277.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P141884133594738747

`comp[A111133(n)+1]`
-/

namespace A167377.P141884133594738747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111133 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P141884133594738747

namespace A167377

/-- `comp[A111133(n)+1]` -/
def P141884133594738747.Spec : Prop :=
  ∀ n, (P141884133594738747.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P9513458163143614025

`comp[A117409(n+3)]`
-/

namespace A167377.P9513458163143614025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117409 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P9513458163143614025

namespace A167377

/-- `comp[A117409(n+3)]` -/
def P9513458163143614025.Spec : Prop :=
  ∀ n, (P9513458163143614025.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P3631668112610443110

`comp[A035457(2*n)]`
-/

namespace A167377.P3631668112610443110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P3631668112610443110

namespace A167377

/-- `comp[A035457(2*n)]` -/
def P3631668112610443110.Spec : Prop :=
  ∀ n, (P3631668112610443110.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P320860983615747488

`comp[A059607(2*n²)]`
-/

namespace A167377.P320860983615747488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059607 (2 * n ^ 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P320860983615747488

namespace A167377

/-- `comp[A059607(2*n²)]` -/
def P320860983615747488.Spec : Prop :=
  ∀ n, (P320860983615747488.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P6654953178493060442

`comp[A079126(∑[n+2])]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A167377

/-- `comp[A079126(∑[n+2])]` -/
def P6654953178493060442.Spec : Prop :=
  ∀ n, (P6654953178493060442.a n : ℤ) = A167377 (n + 1)

theorem P6654953178493060442.correct : P6654953178493060442.Spec := by
  intro n
  simp only [A167377, Nat.add_sub_cancel]

end A167377

/-! ## A167377.P14844234405321098183

`comp[record[A261554(n+1)]]`
-/

namespace A167377.P14844234405321098183
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261554 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P14844234405321098183

namespace A167377

/-- `comp[record[A261554(n+1)]]` -/
def P14844234405321098183.Spec : Prop :=
  ∀ n, (P14844234405321098183.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P17762168295794656780

`comp[A052839(n+1)-1]`
-/

namespace A167377.P17762168295794656780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052839 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P17762168295794656780

namespace A167377

/-- `comp[A052839(n+1)-1]` -/
def P17762168295794656780.Spec : Prop :=
  ∀ n, (P17762168295794656780.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P14000777462400683224

`comp[A318286(A000040(n+1))]`
-/

namespace A167377.P14000777462400683224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318286 (A000040 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P14000777462400683224

namespace A167377

/-- `comp[A318286(A000040(n+1))]` -/
def P14000777462400683224.Spec : Prop :=
  ∀ n, (P14000777462400683224.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P12497581554038645442

`comp[A000041(n)-A047967(n)]`
-/

namespace A167377.P12497581554038645442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A047967 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P12497581554038645442

namespace A167377

/-- `comp[A000041(n)-A047967(n)]` -/
def P12497581554038645442.Spec : Prop :=
  ∀ n, (P12497581554038645442.a n : ℤ) = A167377 (n + 1)

end A167377

/-! ## A167377.P11543823799391731570

`comp[∑[A002865(n)]-A047967(n)]`
-/

namespace A167377.P11543823799391731570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A047967 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A167377.P11543823799391731570

namespace A167377

/-- `comp[∑[A002865(n)]-A047967(n)]` -/
def P11543823799391731570.Spec : Prop :=
  ∀ n, (P11543823799391731570.a n : ℤ) = A167377 (n + 1)

end A167377

/-!
# A167379: Let p and q be twin primes, excluding the pair (3,5). Then p+q is always divisible by 6 and we set a(n) = (p+q)/6.

The programs for A167379, the canonical program `A167379.P16470544176518882026` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167379 has offset 1).

The definition of A167379 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A002822, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167379.P16470544176518882026

`2*A002822(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A167379

/-- `2*A002822(n+1)` -/
def P16470544176518882026.Spec : Prop :=
  ∀ n, P16470544176518882026.a n = A167379 (n + 1)

theorem P16470544176518882026.correct : P16470544176518882026.Spec := by
  intro n
  simp only [A167379, Nat.add_sub_cancel]

end A167379

/-! ## A167379.P16910252261506398918

`(1+A001359(n+2))/3`
-/

namespace A167379.P16910252261506398918
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + A001359 (n + 2) : ℚ) / 3

end

end A167379.P16910252261506398918

namespace A167379

/-- `(1+A001359(n+2))/3` -/
def P16910252261506398918.Spec : Prop :=
  ∀ n, P16910252261506398918.a n = (A167379 (n + 1) : ℚ)

end A167379

/-! ## A167379.P6615413976352616177

`A177139(1+n)-1`
-/

namespace A167379.P6615413976352616177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177139 (1 + n) - 1

end

end A167379.P6615413976352616177

namespace A167379

/-- `A177139(1+n)-1` -/
def P6615413976352616177.Spec : Prop :=
  ∀ n, P6615413976352616177.a n = A167379 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6615413976352616177.correct : P6615413976352616177.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167379] [A167379.P6615413976352616177.a, A167379.P16470544176518882026.a] [A002822, A002822.P1649574763564528316.a, A177139, A177139.P7505367858712148291.a, A014574, A014574.P4587706211531852143.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A000010, A000010.P4673923239450215316.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a]

end A167379

/-! ## A167379.P4324183874552683624

`sqrt(A165280(n+1)/3)`
-/

namespace A167379.P4324183874552683624
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A165280 (n + 1) : ℚ) / 3 : ℝ)

end

end A167379.P4324183874552683624

namespace A167379

/-- `sqrt(A165280(n+1)/3)` -/
def P4324183874552683624.Spec : Prop :=
  ∀ n, P4324183874552683624.a n = (A167379 (n + 1) : ℝ)

end A167379

/-! ## A167379.P6710281298757576872

`ceil(A001359(n+2)/3)`
-/

namespace A167379.P6710281298757576872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001359 (n + 2) : ℚ) / 3⌉

end

end A167379.P6710281298757576872

namespace A167379

/-- `ceil(A001359(n+2)/3)` -/
def P6710281298757576872.Spec : Prop :=
  ∀ n, P6710281298757576872.a n = A167379 (n + 1)

end A167379

/-! ## A167379.P15453427582069603213

`2*(A153196(n+1)+1)`
-/

namespace A167379.P15453427582069603213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A153196 (n + 1) + 1)

end

end A167379.P15453427582069603213

namespace A167379

/-- `2*(A153196(n+1)+1)` -/
def P15453427582069603213.Spec : Prop :=
  ∀ n, P15453427582069603213.a n = A167379 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15453427582069603213.correct : P15453427582069603213.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167379] [A167379.P15453427582069603213.a, A167379.P16470544176518882026.a] [A002822, A002822.P1649574763564528316.a, A153196, A153196.P3179083904035609974.a, A014574, A014574.P4587706211531852143.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A000010, A000010.P4673923239450215316.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a]

end A167379

/-! ## A167379.P2026991124359050724

`(A172057(n+1)-1)/3`
-/

namespace A167379.P2026991124359050724
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A172057 (n + 1) - 1 : ℚ) / 3

end

end A167379.P2026991124359050724

namespace A167379

/-- `(A172057(n+1)-1)/3` -/
def P2026991124359050724.Spec : Prop :=
  ∀ n, P2026991124359050724.a n = (A167379 (n + 1) : ℚ)

end A167379

/-! ## A167379.P18100646095262146066

`a(n-1)+2*A160273(n)` with `a(0)=2`
-/

namespace A167379.P18100646095262146066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + 2 * A160273 n

end

end A167379.P18100646095262146066

namespace A167379

/-- `a(n-1)+2*A160273(n)` -/
def P18100646095262146066.Spec : Prop :=
  ∀ n, P18100646095262146066.a n = A167379 (n + 1)

end A167379

/-! ## A167379.P15338629182086410732

`∑[2*A008612(A167132(n+1))]`
-/

namespace A167379.P15338629182086410732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008612 (A167132 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167379.P15338629182086410732

namespace A167379

/-- `∑[2*A008612(A167132(n+1))]` -/
def P15338629182086410732.Spec : Prop :=
  ∀ n, P15338629182086410732.a n = A167379 (n + 1)

end A167379

/-! ## A167379.P17950421331116842828

`A040040(n+2)-A002822(n+1)`
-/

namespace A167379.P17950421331116842828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040040 (n + 2) - A002822 (n + 1)

end

end A167379.P17950421331116842828

namespace A167379

/-- `A040040(n+2)-A002822(n+1)` -/
def P17950421331116842828.Spec : Prop :=
  ∀ n, P17950421331116842828.a n = A167379 (n + 1)

end A167379

/-! ## A167379.P17975451564439480256

`A001359(n+2)-(A153196(n+1)+A040040(n+2))`
-/

namespace A167379.P17975451564439480256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 2) - (A153196 (n + 1) + A040040 (n + 2))

end

end A167379.P17975451564439480256

namespace A167379

/-- `A001359(n+2)-(A153196(n+1)+A040040(n+2))` -/
def P17975451564439480256.Spec : Prop :=
  ∀ n, P17975451564439480256.a n = A167379 (n + 1)

end A167379

/-! ## A167379.P6921475247251204279

`A014574(2+n)/3`
-/

namespace A167379.P6921475247251204279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014574 (2 + n) : ℚ) / 3

end

end A167379.P6921475247251204279

namespace A167379

/-- `A014574(2+n)/3` -/
def P6921475247251204279.Spec : Prop :=
  ∀ n, P6921475247251204279.a n = (A167379 (n + 1) : ℚ)

end A167379

/-! ## A167379.P10493955043727757338

`A054735(2+n)/6`
-/

namespace A167379.P10493955043727757338
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054735 (2 + n) : ℚ) / 6

end

end A167379.P10493955043727757338

namespace A167379

/-- `A054735(2+n)/6` -/
def P10493955043727757338.Spec : Prop :=
  ∀ n, P10493955043727757338.a n = (A167379 (n + 1) : ℚ)

end A167379

/-! ## A167379.P5649565294273938299

`sqrt(A075369(n+2))/3`
-/

namespace A167379.P5649565294273938299
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A075369 (n + 2) : ℝ) / 3

end

end A167379.P5649565294273938299

namespace A167379

/-- `sqrt(A075369(n+2))/3` -/
def P5649565294273938299.Spec : Prop :=
  ∀ n, P5649565294273938299.a n = (A167379 (n + 1) : ℝ)

end A167379

/-! ## A167379.P12592121623658329144

`floor(A006512(n+2)/3)`
-/

namespace A167379.P12592121623658329144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006512 (n + 2) : ℚ) / 3⌋

end

end A167379.P12592121623658329144

namespace A167379

/-- `floor(A006512(n+2)/3)` -/
def P12592121623658329144.Spec : Prop :=
  ∀ n, P12592121623658329144.a n = A167379 (n + 1)

end A167379

/-! ## A167379.P25312241732863387

`(A144834(n+2)+2)/3`
-/

namespace A167379.P25312241732863387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144834 (n + 2) + 2 : ℚ) / 3

end

end A167379.P25312241732863387

namespace A167379

/-- `(A144834(n+2)+2)/3` -/
def P25312241732863387.Spec : Prop :=
  ∀ n, P25312241732863387.a n = (A167379 (n + 1) : ℚ)

end A167379

/-! ## A167379.P12193046059862753473

`2/A037074(n+2)*A126249(n+2)`
-/

namespace A167379.P12193046059862753473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A037074 (n + 2) : ℚ) * (A126249 (n + 2) : ℚ)

end

end A167379.P12193046059862753473

namespace A167379

/-- `2/A037074(n+2)*A126249(n+2)` -/
def P12193046059862753473.Spec : Prop :=
  ∀ n, P12193046059862753473.a n = (A167379 (n + 1) : ℚ)

end A167379

/-! ## A167379.P17138136101979176159

`A002822(n+1)+A002822(n+2)-A160273(n+1)`
-/

namespace A167379.P17138136101979176159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002822 (n + 1) + (A002822 (n + 2) - A160273 (n + 1))

end

end A167379.P17138136101979176159

namespace A167379

/-- `A002822(n+1)+A002822(n+2)-A160273(n+1)` -/
def P17138136101979176159.Spec : Prop :=
  ∀ n, P17138136101979176159.a n = A167379 (n + 1)

end A167379

/-! ## A167379.P17808121637071804588

`A163656(2*(n+1))/3`
-/

namespace A167379.P17808121637071804588
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163656 (2 * (n + 1)) : ℚ) / 3

end

end A167379.P17808121637071804588

namespace A167379

/-- `A163656(2*(n+1))/3` -/
def P17808121637071804588.Spec : Prop :=
  ∀ n, P17808121637071804588.a n = (A167379 (n + 1) : ℚ)

end A167379

/-! ## A167379.P4096409901822184076

`record[2*A002822(A126759(n))]`
-/

namespace A167379.P4096409901822184076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002822 (A126759 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A167379.P4096409901822184076

namespace A167379

/-- `record[2*A002822(A126759(n))]` -/
def P4096409901822184076.Spec : Prop :=
  ∀ n, P4096409901822184076.a n = A167379 (n + 1)

end A167379

/-!
# A167380: a(1)=1, a(2)=2, and continued periodically with 4, 5, 1, -4, -5, -1 .

The programs for A167380, the canonical program `A167380.P15784882676151425022` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167380 has offset 1).

The definition of A167380 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A167380.P15784882676151425022

`ogf((1+x+3x^2+3x^3)/(1-x+x^2))`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A167380

/-- `ogf((1+x+3x^2+3x^3)/(1-x+x^2))` -/
def P15784882676151425022.Spec : Prop :=
  ∀ n, P15784882676151425022.a n = A167380 (n + 1)

theorem P15784882676151425022.correct : P15784882676151425022.Spec := by
  intro n
  simp only [A167380, Nat.add_sub_cancel]

end A167380

/-!
# A167381: The numbers read down the left-center column of an arrangement of the natural numbers in square blocks.

The programs for A167381, the canonical program `A167381.P15437959099951735538` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167381 has offset 1).

The definition of A167381 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A167381.P7560665474400221345

`∑[round(round(sqrt(n+1))+sqrt(n))]`
-/

namespace A167381.P7560665474400221345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.roundAway (Real.sqrt (n + 1 : ℝ)) : ℝ) + Real.sqrt (n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167381.P7560665474400221345

namespace A167381

/-- `∑[round(round(sqrt(n+1))+sqrt(n))]` -/
def P7560665474400221345.Spec : Prop :=
  ∀ n, P7560665474400221345.a n = A167381 (n + 1)

end A167381

/-! ## A167381.P15437959099951735538

`∑[a(n-a(n-2))+2]` with `a(0)=1, a(1)=2, a(2)=3`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A167381

/-- `∑[a(n-a(n-2))+2]` -/
def P15437959099951735538.Spec : Prop :=
  ∀ n, (P15437959099951735538.a n : ℤ) = A167381 (n + 1)

theorem P15437959099951735538.correct : P15437959099951735538.Spec := by
  intro n
  simp only [A167381, Nat.add_sub_cancel]

end A167381

/-! ## A167381.P6509932892066652821

`∑{#}[1, round(sqrt(n+#))]+a(n-1)` with `a(0)=1`
-/

namespace A167381.P6509932892066652821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ k ∈ Finset.range (f1 n + 1), SequenceMachineLib.roundAway (Real.sqrt (n + k : ℝ)) + a (n - 1)

end

end A167381.P6509932892066652821

namespace A167381

/-- `∑{#}[1, round(sqrt(n+#))]+a(n-1)` -/
def P6509932892066652821.Spec : Prop :=
  ∀ n, P6509932892066652821.a n = A167381 (n + 1)

end A167381

/-! ## A167381.P10507613534709136069

`A167991(n)+a(n-1)` with `a(0)=1`
-/

namespace A167381.P10507613534709136069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A167991 n + a (n - 1)

end

end A167381.P10507613534709136069

namespace A167381

/-- `A167991(n)+a(n-1)` -/
def P10507613534709136069.Spec : Prop :=
  ∀ n, P10507613534709136069.a n = A167381 (n + 1)

end A167381

/-! ## A167381.P4692272513367292932

`A284359(n)+a(n-1)` with `a(0)=1`
-/

namespace A167381.P4692272513367292932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A284359 n + a (n - 1)

end

end A167381.P4692272513367292932

namespace A167381

/-- `A284359(n)+a(n-1)` -/
def P4692272513367292932.Spec : Prop :=
  ∀ n, P4692272513367292932.a n = A167381 (n + 1)

end A167381

/-! ## A167381.P866030270008247887

`A342711(n)+A080344(n)`
-/

namespace A167381.P866030270008247887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342711 n + A080344 n

end

end A167381.P866030270008247887

namespace A167381

/-- `A342711(n)+A080344(n)` -/
def P866030270008247887.Spec : Prop :=
  ∀ n, P866030270008247887.a n = A167381 (n + 1)

end A167381

/-! ## A167381.P5597388460108844363

`∑[∑[A073424(A004526(n))]]+2*n+1`
-/

namespace A167381.P5597388460108844363
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073424 (A004526 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 * n + 1 : ℤ)

end

end A167381.P5597388460108844363

namespace A167381

/-- `∑[∑[A073424(A004526(n))]]+2*n+1` -/
def P5597388460108844363.Spec : Prop :=
  ∀ n, P5597388460108844363.a n = A167381 (n + 1)

end A167381

/-! ## A167381.P15385123545880721894

`A165453(n+1)+A165453(n)`
-/

namespace A167381.P15385123545880721894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165453 (n + 1) + A165453 n

end

end A167381.P15385123545880721894

namespace A167381

/-- `A165453(n+1)+A165453(n)` -/
def P15385123545880721894.Spec : Prop :=
  ∀ n, P15385123545880721894.a n = A167381 (n + 1)

end A167381

/-! ## A167381.P9779432251595120782

`∑[A001650(A000037(n+1))]-A000037(n+1)`
-/

namespace A167381.P9779432251595120782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001650 (A000037 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000037 (n + 1)

end

end A167381.P9779432251595120782

namespace A167381

/-- `∑[A001650(A000037(n+1))]-A000037(n+1)` -/
def P9779432251595120782.Spec : Prop :=
  ∀ n, P9779432251595120782.a n = A167381 (n + 1)

end A167381

/-! ## A167381.P17864620303792901716

`∑[eq[1, A267704(n+1)]]-∑[n]`
-/

namespace A167381.P17864620303792901716
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267704 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f4 j : ℕ) : ℤ)

end

end A167381.P17864620303792901716

namespace A167381

/-- `∑[eq[1, A267704(n+1)]]-∑[n]` -/
def P17864620303792901716.Spec : Prop :=
  ∀ n, P17864620303792901716.a n = A167381 (n + 1)

end A167381

/-! ## A167381.P7652350957236645619

`∑[A100795(2*(n+1))]-A000194(n+1)`
-/

namespace A167381.P7652350957236645619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100795 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000194 (n + 1)

end

end A167381.P7652350957236645619

namespace A167381

/-- `∑[A100795(2*(n+1))]-A000194(n+1)` -/
def P7652350957236645619.Spec : Prop :=
  ∀ n, P7652350957236645619.a n = A167381 (n + 1)

end A167381

/-!
# A167383: Entropy like stair step sequence based on A008185: a(n)=a(n-1)+Ceiling[ -(A008185[n + 2]/A008185[n + 1])*Log[(A008185[n + 2]/A008185[n + 1])]/Log[2]].

The programs for A167383, there is no canonical definition to state claims against.
-/

/-! ## A167383.P11716671533926254170

`∑[(floor(ratio[A005185(n+1)])-1)²]`
-/

namespace A167383.P11716671533926254170
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(f2 (n + 1) : ℚ) / (f2 n : ℚ)⌋ - 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167383.P11716671533926254170

/-! ## A167383.P16081516487103680270

`∑[floor(A081827(n+1)/A000041(n))²]`
-/

namespace A167383.P16081516487103680270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A081827 (n + 1) : ℚ) / (A000041 n : ℚ)⌋ ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167383.P16081516487103680270

/-! ## A167383.P7090395825730560554

`∑[floor(A081827(n+1)/A005185(n+1))²]`
-/

namespace A167383.P7090395825730560554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A081827 (n + 1) : ℚ) / (A005185 (n + 1) : ℚ)⌋ ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167383.P7090395825730560554

/-! ## A167383.P16771395662424923150

`∑[char[A175949(7*n+A238433(n))]]`
-/

namespace A167383.P16771395662424923150
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175949 ((7 * n : ℤ) + A238433 n).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167383.P16771395662424923150

/-! ## A167383.P16322379036719543287

`A178489(A056635(n+2))`
-/

namespace A167383.P16322379036719543287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178489 (A056635 (n + 2)).toNat

end

end A167383.P16322379036719543287

/-!
# A167384: Irregular table with the left half of the array described in A167381.

The programs for A167384, there is no canonical definition to state claims against.
-/

/-! ## A167384.P17420809014604872843

`∑[A167413(abs(1-n))]-1`
-/

namespace A167384.P17420809014604872843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167413 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A167384.P17420809014604872843

/-! ## A167384.P8719870611024410476

`A167413(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A167384.P8719870611024410476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A167413 (n - 1) + a (n - 1)

end

end A167384.P8719870611024410476

/-! ## A167384.P17715593949053353493

`A167413(n-1)-A001489(a(n-1))` with `a(0)=1`
-/

namespace A167384.P17715593949053353493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A167413 (n - 1) - A001489 (a (n - 1)).toNat

end

end A167384.P17715593949053353493

/-! ## A167384.P12015615544410448445

`∑[A167413(n-1)-A083894(a(n-1))]` with `a(0)=1`
-/

namespace A167384.P12015615544410448445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A167413 (n - 1) - A083894 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167384.P12015615544410448445

/-! ## A167384.P932841581886867589

`A114637(∑[A167413(n)])-A167413(n)`
-/

namespace A167384.P932841581886867589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167413 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - A167413 n

end

end A167384.P932841581886867589

/-! ## A167384.P17266645911810674339

`∑[A167413(A028310(n)-1)-A000007(n)]`
-/

namespace A167384.P17266645911810674339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167413 (A028310 n - 1).toNat - A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167384.P17266645911810674339

/-!
# A167385: a(n)= sum_{i=7..n+6} A000931(i).

The programs for A167385, the canonical program `A167385.P16697247258437742402` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167385 has offset 0).

The definition of A167385 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A167385.P4916762597178598215

`ogf((1+2x+x^2)/(1-x-x^2+x^4))`
-/

namespace A167385.P4916762597178598215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1] [1, -1, -1, 0, 1] n

end

end A167385.P4916762597178598215

namespace A167385

/-- `ogf((1+2x+x^2)/(1-x-x^2+x^4))` -/
def P4916762597178598215.Spec : Prop :=
  ∀ n, P4916762597178598215.a n = A167385 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4916762597178598215.correct : P4916762597178598215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167385] [A167385.P4916762597178598215.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a]

end A167385

/-! ## A167385.P16697247258437742402

`A000931(n+12)-4`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A167385

/-- `A000931(n+12)-4` -/
def P16697247258437742402.Spec : Prop :=
  ∀ n, P16697247258437742402.a n = A167385 n

theorem P16697247258437742402.correct : P16697247258437742402.Spec := by
  intro n
  simp only [A167385]

end A167385

/-! ## A167385.P13079004290966053623

`a(n-1)+a(n-2)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=8`
-/

namespace A167385.P13079004290966053623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 8] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 4)

end

end A167385.P13079004290966053623

namespace A167385

/-- `a(n-1)+a(n-2)-a(n-4)` -/
def P13079004290966053623.Spec : Prop :=
  ∀ n, P13079004290966053623.a n = A167385 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13079004290966053623.correct : P13079004290966053623.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167385] [A167385.P13079004290966053623.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a]

end A167385

/-! ## A167385.P12032104454326445953

`∑[a(n-2)+a(n-3)]` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A167385.P12032104454326445953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2] fun n f1 =>
  f1 (n - 2) + f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167385.P12032104454326445953

namespace A167385

/-- `∑[a(n-2)+a(n-3)]` -/
def P12032104454326445953.Spec : Prop :=
  ∀ n, (P12032104454326445953.a n : ℤ) = A167385 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12032104454326445953.correct : P12032104454326445953.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167385] [A167385.P12032104454326445953.f1, A167385.P12032104454326445953.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a]

end A167385

/-! ## A167385.P2646275443162729169

`a(n-2)+a(n-3)+4` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A167385.P2646275443162729169
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n a =>
  a (n - 2) + (a (n - 3) + 4)

end

end A167385.P2646275443162729169

namespace A167385

/-- `a(n-2)+a(n-3)+4` -/
def P2646275443162729169.Spec : Prop :=
  ∀ n, (P2646275443162729169.a n : ℤ) = A167385 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2646275443162729169.correct : P2646275443162729169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167385] [A167385.P2646275443162729169.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a]

end A167385

/-! ## A167385.P14710817133860570710

`∑[a(n-1)-(a(n-4)-a(n-2))]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=3`
-/

namespace A167385.P14710817133860570710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2, 3] fun n f1 =>
  f1 (n - 1) - (f1 (n - 4) - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167385.P14710817133860570710

namespace A167385

/-- `∑[a(n-1)-(a(n-4)-a(n-2))]` -/
def P14710817133860570710.Spec : Prop :=
  ∀ n, P14710817133860570710.a n = A167385 n

end A167385

/-! ## A167385.P5541989490805571463

`∑[A023434(n)+1]`
-/

namespace A167385.P5541989490805571463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023434 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167385.P5541989490805571463

namespace A167385

/-- `∑[A023434(n)+1]` -/
def P5541989490805571463.Spec : Prop :=
  ∀ n, P5541989490805571463.a n = A167385 n

end A167385

/-! ## A167385.P16228778064326658305

`∑[A228361(n+2)]`
-/

namespace A167385.P16228778064326658305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228361 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167385.P16228778064326658305

namespace A167385

/-- `∑[A228361(n+2)]` -/
def P16228778064326658305.Spec : Prop :=
  ∀ n, P16228778064326658305.a n = A167385 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16228778064326658305.correct : P16228778064326658305.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167385] [A167385.P16228778064326658305.f1, A167385.P16228778064326658305.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a, A228361, A228361.P1439323994946294722.a]

end A167385

/-! ## A167385.P518862804667864615

`∑[A134816(n+3)]`
-/

namespace A167385.P518862804667864615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134816 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167385.P518862804667864615

namespace A167385

/-- `∑[A134816(n+3)]` -/
def P518862804667864615.Spec : Prop :=
  ∀ n, P518862804667864615.a n = A167385 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P518862804667864615.correct : P518862804667864615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167385] [A167385.P518862804667864615.f1, A167385.P518862804667864615.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a, A134816, A134816.P8825365697420007670.a]

end A167385

/-! ## A167385.P768158774524222031

`∑[A182097(n+4)]`
-/

namespace A167385.P768158774524222031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167385.P768158774524222031

namespace A167385

/-- `∑[A182097(n+4)]` -/
def P768158774524222031.Spec : Prop :=
  ∀ n, P768158774524222031.a n = A167385 n

end A167385

/-! ## A167385.P15780025976267795374

`∑[A000931(n+7)]`
-/

namespace A167385.P15780025976267795374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167385.P15780025976267795374

namespace A167385

/-- `∑[A000931(n+7)]` -/
def P15780025976267795374.Spec : Prop :=
  ∀ n, P15780025976267795374.a n = A167385 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15780025976267795374.correct : P15780025976267795374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167385] [A167385.P15780025976267795374.f1, A167385.P15780025976267795374.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a]

end A167385

/-! ## A167385.P15723321818961718560

`∑[abs(Δ[A164315(n)])]`
-/

namespace A167385.P15723321818961718560
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164315 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167385.P15723321818961718560

namespace A167385

/-- `∑[abs(Δ[A164315(n)])]` -/
def P15723321818961718560.Spec : Prop :=
  ∀ n, P15723321818961718560.a n = A167385 n

end A167385

/-! ## A167385.P16962657684861278171

`A164315(n+1)-1`
-/

namespace A167385.P16962657684861278171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164315 (n + 1) - 1

end

end A167385.P16962657684861278171

namespace A167385

/-- `A164315(n+1)-1` -/
def P16962657684861278171.Spec : Prop :=
  ∀ n, P16962657684861278171.a n = A167385 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16962657684861278171.correct : P16962657684861278171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167385] [A167385.P16962657684861278171.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a, A164315, A164315.P11146707186830332075.a]

end A167385

/-! ## A167385.P2120537229678448515

`A054405(n+2)-2`
-/

namespace A167385.P2120537229678448515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054405 (n + 2) - 2

end

end A167385.P2120537229678448515

namespace A167385

/-- `A054405(n+2)-2` -/
def P2120537229678448515.Spec : Prop :=
  ∀ n, P2120537229678448515.a n = A167385 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2120537229678448515.correct : P2120537229678448515.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167385] [A167385.P2120537229678448515.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a, A054405, A054405.P17452862411664086916.a]

end A167385

/-! ## A167385.P5123967324334906178

`A096231(n+2)-4`
-/

namespace A167385.P5123967324334906178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096231 (n + 2) - 4

end

end A167385.P5123967324334906178

namespace A167385

/-- `A096231(n+2)-4` -/
def P5123967324334906178.Spec : Prop :=
  ∀ n, P5123967324334906178.a n = A167385 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5123967324334906178.correct : P5123967324334906178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167385] [A167385.P5123967324334906178.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a, A096231, A096231.P7992843961940252193.a]

end A167385

/-! ## A167385.P6046676734664812938

`A164001(n+5)-4`
-/

namespace A167385.P6046676734664812938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164001 (n + 5) - 4

end

end A167385.P6046676734664812938

namespace A167385

/-- `A164001(n+5)-4` -/
def P6046676734664812938.Spec : Prop :=
  ∀ n, P6046676734664812938.a n = A167385 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6046676734664812938.correct : P6046676734664812938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167385] [A167385.P6046676734664812938.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a, A164001, A164001.P3609606338369027636.a]

end A167385

/-! ## A167385.P7833655049538825427

`∑[A127682(2*(n+2))]`
-/

namespace A167385.P7833655049538825427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127682 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167385.P7833655049538825427

namespace A167385

/-- `∑[A127682(2*(n+2))]` -/
def P7833655049538825427.Spec : Prop :=
  ∀ n, P7833655049538825427.a n = A167385 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7833655049538825427.correct : P7833655049538825427.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167385] [A167385.P7833655049538825427.f1, A167385.P7833655049538825427.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a, A127682, A127682.P2283335698202892744.a]

end A167385

/-! ## A167385.P18263407704579047443

`record[A182097(n)-A130130(n)²]`
-/

namespace A167385.P18263407704579047443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 n - A130130 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A167385.P18263407704579047443

namespace A167385

/-- `record[A182097(n)-A130130(n)²]` -/
def P18263407704579047443.Spec : Prop :=
  ∀ n, P18263407704579047443.a n = A167385 n

end A167385

/-! ## A167385.P17952681325580601744

`A099559(n)+∑[A003520(n+2)]`
-/

namespace A167385.P17952681325580601744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003520 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099559 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167385.P17952681325580601744

namespace A167385

/-- `A099559(n)+∑[A003520(n+2)]` -/
def P17952681325580601744.Spec : Prop :=
  ∀ n, P17952681325580601744.a n = A167385 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P17952681325580601744.correct : P17952681325580601744.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A167385] [A167385.P17952681325580601744.f1, A167385.P17952681325580601744.a, A167385.P16697247258437742402.a] [A000931, A000931.P8773435820604439870.a, A003520, A003520.P12173010453307883111.a, A099559, A099559.P6296366592033553394.a]

end A167385

/-! ## A167385.P7582861160852915744

`∑[A164001(A171386(n+2)+n)]`
-/

namespace A167385.P7582861160852915744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164001 (A171386 (n + 2) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167385.P7582861160852915744

namespace A167385

/-- `∑[A164001(A171386(n+2)+n)]` -/
def P7582861160852915744.Spec : Prop :=
  ∀ n, P7582861160852915744.a n = A167385 n

end A167385

/-!
# A167386: a(n) = (-1)^n*n*(n+1)*(2*n-5)/6.

The programs for A167386, the canonical program `A167386.P14189741537292289667` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167386 has offset 1).

The definition of A167386 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A167386.anchor (n : ℕ) : (A167386 (n + 1) : ℚ) = ((-1) ^ (n + 1) * (n + 1 : ℤ) * (n + 2 : ℤ) * ((2 * (n + 1) : ℤ) - 5) : ℚ) / 6` in `Proof.A167.A167386`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A167386.P16269284206890354356

`ogf((1+3x)/(1+4x+6x^2+4x^3+x^4))`
-/

namespace A167386.P16269284206890354356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, 4, 6, 4, 1] n

end

end A167386.P16269284206890354356

namespace A167386

/-- `ogf((1+3x)/(1+4x+6x^2+4x^3+x^4))` -/
def P16269284206890354356.Spec : Prop :=
  ∀ n, P16269284206890354356.a n = A167386 (n + 1)

end A167386

/-! ## A167386.P14189741537292289667

`(-1)^(n+1)*(n+1)*(n+2)*(2*(n+1)-5)/6`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A167386

/-- `(-1)^(n+1)*(n+1)*(n+2)*(2*(n+1)-5)/6` -/
def P14189741537292289667.Spec : Prop :=
  ∀ n, P14189741537292289667.a n = (A167386 (n + 1) : ℚ)

end A167386

/-! ## A167386.P8089640039116357902

`∑[1-n²]*A033999(n)`
-/

namespace A167386.P8089640039116357902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A033999 n

end

end A167386.P8089640039116357902

namespace A167386

/-- `∑[1-n²]*A033999(n)` -/
def P8089640039116357902.Spec : Prop :=
  ∀ n, P8089640039116357902.a n = A167386 (n + 1)

end A167386

/-! ## A167386.P3111737775368677620

`(-1)^n*∑[A258837(n)]`
-/

namespace A167386.P3111737775368677620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258837 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A167386.P3111737775368677620

namespace A167386

/-- `(-1)^n*∑[A258837(n)]` -/
def P3111737775368677620.Spec : Prop :=
  ∀ n, P3111737775368677620.a n = A167386 (n + 1)

end A167386

/-! ## A167386.P15430170024732911771

`A131386(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A167386.P15430170024732911771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A131386 (n + 1) - a (n - 1)

end

end A167386.P15430170024732911771

namespace A167386

/-- `A131386(n+1)-a(n-1)` -/
def P15430170024732911771.Spec : Prop :=
  ∀ n, P15430170024732911771.a n = A167386 (n + 1)

end A167386

/-! ## A167386.P18197282527257329768

`(n+1-A000330(n))*(-1)^n`
-/

namespace A167386.P18197282527257329768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A000330 n) * (-1) ^ n

end

end A167386.P18197282527257329768

namespace A167386

/-- `(n+1-A000330(n))*(-1)^n` -/
def P18197282527257329768.Spec : Prop :=
  ∀ n, P18197282527257329768.a n = A167386 (n + 1)

end A167386

/-! ## A167386.P11571691224338279538

`A252840(∑[n+3])`
-/

namespace A167386.P11571691224338279538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252840 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A167386.P11571691224338279538

namespace A167386

/-- `A252840(∑[n+3])` -/
def P11571691224338279538.Spec : Prop :=
  ∀ n, P11571691224338279538.a n = A167386 (n + 1)

end A167386

/-!
# A167387: a(n) = (-1)^(n+1) * n*(n-1)*(n-4)*(n+1)/12.

The programs for A167387, the canonical program `A167387.P3327261810005329961` is in `Seq.B000.C029`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167387 has offset 2).

The definition of A167387 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A167387.anchor (n : ℕ) : (A167387 (n + 2) : ℚ) = ((-1) ^ (n + 3) * (n + 2 : ℤ) * (n + 1 : ℤ) * ((n : ℤ) - 2) * (n + 3 : ℤ) : ℚ) / 12` in `Proof.A167.A167387`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A167387.P11442461837924614612

`ogf((1+3x)/(1+5x+10x^2+10x^3+5x^4+x^5))`
-/

namespace A167387.P11442461837924614612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, 5, 10, 10, 5, 1] n

end

end A167387.P11442461837924614612

namespace A167387

/-- `ogf((1+3x)/(1+5x+10x^2+10x^3+5x^4+x^5))` -/
def P11442461837924614612.Spec : Prop :=
  ∀ n, P11442461837924614612.a n = A167387 (n + 2)

end A167387

/-! ## A167387.P11403794254310590763

`(-1)^(n+3)*(n-2)*C(n+3, 3)/2`
-/

namespace A167387.P11403794254310590763
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ (n + 3) * ((n : ℤ) - 2) * (Nat.choose (n + 3) 3 : ℤ) : ℚ) / 2

end

end A167387.P11403794254310590763

namespace A167387

/-- `(-1)^(n+3)*(n-2)*C(n+3, 3)/2` -/
def P11403794254310590763.Spec : Prop :=
  ∀ n, P11403794254310590763.a n = (A167387 (n + 2) : ℚ)

end A167387

/-! ## A167387.P3327261810005329961

`(-1)^(n+3)*(n+2)*(n+1)*(n-2)*(n+3)/12`

The canonical program, it is in `Seq.B000.C029`.
-/

namespace A167387

/-- `(-1)^(n+3)*(n+2)*(n+1)*(n-2)*(n+3)/12` -/
def P3327261810005329961.Spec : Prop :=
  ∀ n, P3327261810005329961.a n = (A167387 (n + 2) : ℚ)

end A167387

/-! ## A167387.P597860051576982517

`∑[∑[∑[a(n-1)+4]]]/2*(-1)^(n+1)` with `a(0)=-2`
-/

namespace A167387.P597860051576982517
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [-2] fun n f3 =>
  f3 (n - 1) + 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2 * ((-1) ^ (n + 1) : ℚ)

end

end A167387.P597860051576982517

namespace A167387

/-- `∑[∑[∑[a(n-1)+4]]]/2*(-1)^(n+1)` -/
def P597860051576982517.Spec : Prop :=
  ∀ n, P597860051576982517.a n = (A167387 (n + 2) : ℚ)

end A167387

/-! ## A167387.P4533486704880658363

`∑[∑[1-n²]]*A033999(n)`
-/

namespace A167387.P4533486704880658363
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n ^ 2 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A033999 n

end

end A167387.P4533486704880658363

namespace A167387

/-- `∑[∑[1-n²]]*A033999(n)` -/
def P4533486704880658363.Spec : Prop :=
  ∀ n, P4533486704880658363.a n = A167387 (n + 2)

end A167387

/-! ## A167387.P480254073454005245

`A167386(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A167387.P480254073454005245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A167386 (n + 1) - a (n - 1)

end

end A167387.P480254073454005245

namespace A167387

/-- `A167386(n+1)-a(n-1)` -/
def P480254073454005245.Spec : Prop :=
  ∀ n, P480254073454005245.a n = A167387 (n + 2)

end A167387

/-! ## A167387.P11517130452732831383

`A137289(A167614(n+1))`
-/

namespace A167387.P11517130452732831383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137289 (A167614 (n + 1)).toNat

end

end A167387.P11517130452732831383

namespace A167387

/-- `A137289(A167614(n+1))` -/
def P11517130452732831383.Spec : Prop :=
  ∀ n, P11517130452732831383.a n = A167387 (n + 2)

end A167387

/-! ## A167387.P4430181217318924308

`A252840(A027379(n+1))-a(n-1)` with `a(0)=1`
-/

namespace A167387.P4430181217318924308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A252840 (A027379 (n + 1)).toNat - a (n - 1)

end

end A167387.P4430181217318924308

namespace A167387

/-- `A252840(A027379(n+1))-a(n-1)` -/
def P4430181217318924308.Spec : Prop :=
  ∀ n, P4430181217318924308.a n = A167387 (n + 2)

end A167387

/-! ## A167387.P4667083262060560843

`A252840(∑[n+3]+n+3)`
-/

namespace A167387.P4667083262060560843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252840 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A167387.P4667083262060560843

namespace A167387

/-- `A252840(∑[n+3]+n+3)` -/
def P4667083262060560843.Spec : Prop :=
  ∀ n, P4667083262060560843.a n = A167387 (n + 2)

end A167387

/-!
# A167388: Prime numbers ending in the prime number 31.

The programs for A167388, the canonical program `A167388.P3997312490521143460` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167388 has offset 1).

The definition of A167388 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A167388.anchor (n : ℕ) (hn : 1 ≤ n) : A167388 n = (Nat.nth (fun p => p.Prime ∧ p % 100 ∈ ({31} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A167.A167388`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A167388.P3997312490521143460

`∩[A141884(n+1), A141931(n+1)]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A167388

/-- `∩[A141884(n+1), A141931(n+1)]` -/
def P3997312490521143460.Spec : Prop :=
  ∀ n, (P3997312490521143460.a n : ℤ) = A167388 (n + 1)

theorem P3997312490521143460.correct : P3997312490521143460.Spec := by
  intro n
  simp only [A167388, Nat.add_sub_cancel]

end A167388

/-! ## A167388.P16004942024589588998

`p?[10*10*n+31]`
-/

namespace A167388.P16004942024589588998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * (10 * n) + 31

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A167388.P16004942024589588998

namespace A167388

/-- `p?[10*10*n+31]` -/
def P16004942024589588998.Spec : Prop :=
  ∀ n, (P16004942024589588998.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P8352608826271027606

`∩[A122869(n+1), A141931(n+1)]`
-/

namespace A167388.P8352608826271027606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122869 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P8352608826271027606

namespace A167388

/-- `∩[A122869(n+1), A141931(n+1)]` -/
def P8352608826271027606.Spec : Prop :=
  ∀ n, (P8352608826271027606.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P17688281277186303961

`∩[A030430(n+1), A045803(n+1)]`
-/

namespace A167388.P17688281277186303961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045803 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P17688281277186303961

namespace A167388

/-- `∩[A030430(n+1), A045803(n+1)]` -/
def P17688281277186303961.Spec : Prop :=
  ∀ n, (P17688281277186303961.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P15833991047696249909

`∩[A045453(n+1), A045803(n+1)]`
-/

namespace A167388.P15833991047696249909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045803 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P15833991047696249909

namespace A167388

/-- `∩[A045453(n+1), A045803(n+1)]` -/
def P15833991047696249909.Spec : Prop :=
  ∀ n, (P15833991047696249909.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P12345575499592474697

`∩[A045803(n+1), A141884(n+1)]`
-/

namespace A167388.P12345575499592474697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045803 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141884 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P12345575499592474697

namespace A167388

/-- `∩[A045803(n+1), A141884(n+1)]` -/
def P12345575499592474697.Spec : Prop :=
  ∀ n, (P12345575499592474697.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P3733295871679591926

`∩[A045803(n+1), A141931(n+1)]`
-/

namespace A167388.P3733295871679591926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045803 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P3733295871679591926

namespace A167388

/-- `∩[A045803(n+1), A141931(n+1)]` -/
def P3733295871679591926.Spec : Prop :=
  ∀ n, (P3733295871679591926.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P2450724333006535720

`∩[A030430(n+1), A045802(n+1)+2]`
-/

namespace A167388.P2450724333006535720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045802 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P2450724333006535720

namespace A167388

/-- `∩[A030430(n+1), A045802(n+1)+2]` -/
def P2450724333006535720.Spec : Prop :=
  ∀ n, (P2450724333006535720.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P13956333549524775542

`∩[A002145(n+1), A141931(n+1)]`
-/

namespace A167388.P13956333549524775542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P13956333549524775542

namespace A167388

/-- `∩[A002145(n+1), A141931(n+1)]` -/
def P13956333549524775542.Spec : Prop :=
  ∀ n, (P13956333549524775542.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P14735245451172808819

`∩[A003626(n+1), A141931(n+1)]`
-/

namespace A167388.P14735245451172808819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P14735245451172808819

namespace A167388

/-- `∩[A003626(n+1), A141931(n+1)]` -/
def P14735245451172808819.Spec : Prop :=
  ∀ n, (P14735245451172808819.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P8125211313462686320

`∩[A045326(n+1), A141931(n+1)]`
-/

namespace A167388.P8125211313462686320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P8125211313462686320

namespace A167388

/-- `∩[A045326(n+1), A141931(n+1)]` -/
def P8125211313462686320.Spec : Prop :=
  ∀ n, (P8125211313462686320.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P2229263109807572420

`∩[A085760(n+1), A141931(n+1)]`
-/

namespace A167388.P2229263109807572420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085760 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P2229263109807572420

namespace A167388

/-- `∩[A085760(n+1), A141931(n+1)]` -/
def P2229263109807572420.Spec : Prop :=
  ∀ n, (P2229263109807572420.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P15326750525405241249

`∩[A141931(n+1), A197504(n+1)]`
-/

namespace A167388.P15326750525405241249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P15326750525405241249

namespace A167388

/-- `∩[A141931(n+1), A197504(n+1)]` -/
def P15326750525405241249.Spec : Prop :=
  ∀ n, (P15326750525405241249.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P16023423707197410551

`∩[A141931(n+1), A332555(n+1)]`
-/

namespace A167388.P16023423707197410551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332555 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P16023423707197410551

namespace A167388

/-- `∩[A141931(n+1), A332555(n+1)]` -/
def P16023423707197410551.Spec : Prop :=
  ∀ n, (P16023423707197410551.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P1970996981967552813

`∩[A141931(n+1), A292762(n+1)]`
-/

namespace A167388.P1970996981967552813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P1970996981967552813

namespace A167388

/-- `∩[A141931(n+1), A292762(n+1)]` -/
def P1970996981967552813.Spec : Prop :=
  ∀ n, (P1970996981967552813.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P16296333604833084856

`∩[A066499(n+1), A141931(n+1)]`
-/

namespace A167388.P16296333604833084856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066499 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P16296333604833084856

namespace A167388

/-- `∩[A066499(n+1), A141931(n+1)]` -/
def P16296333604833084856.Spec : Prop :=
  ∀ n, (P16296333604833084856.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P2795348803297367454

`∩[A097987(n+1), A141931(n+1)]`
-/

namespace A167388.P2795348803297367454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P2795348803297367454

namespace A167388

/-- `∩[A097987(n+1), A141931(n+1)]` -/
def P2795348803297367454.Spec : Prop :=
  ∀ n, (P2795348803297367454.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P5992918960483879552

`∩[A141931(n+1), A094179(n+1)]`
-/

namespace A167388.P5992918960483879552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P5992918960483879552

namespace A167388

/-- `∩[A141931(n+1), A094179(n+1)]` -/
def P5992918960483879552.Spec : Prop :=
  ∀ n, (P5992918960483879552.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P7778699950271233694

`∩[A186113(2*n)-n, A002145(n+2)]`
-/

namespace A167388.P7778699950271233694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 (2 * n) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P7778699950271233694

namespace A167388

/-- `∩[A186113(2*n)-n, A002145(n+2)]` -/
def P7778699950271233694.Spec : Prop :=
  ∀ n, (P7778699950271233694.a n : ℤ) = A167388 (n + 1)

end A167388

/-! ## A167388.P203563600304252457

`∩[A186113(2*n)-n, A045326(n+2)]`
-/

namespace A167388.P203563600304252457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186113 (2 * n) - (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045326 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A167388.P203563600304252457

namespace A167388

/-- `∩[A186113(2*n)-n, A045326(n+2)]` -/
def P203563600304252457.Spec : Prop :=
  ∀ n, (P203563600304252457.a n : ℤ) = A167388 (n + 1)

end A167388

/-!
# A167389: (arg(exp(-w)) + Im(w)) / (2*Pi), with w = W(n,-log(2)/2)/log(2), where W is the Lambert W function.

The programs for A167389, the canonical program `A167389.P9605169446371438607` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167389 has offset 1).

The definition of A167389 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A167389.P9605169446371438607

`round(A016813(n+1)/log(16))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A167389

/-- `round(A016813(n+1)/log(16))` -/
def P9605169446371438607.Spec : Prop :=
  ∀ n, P9605169446371438607.a n = A167389 (n + 1)

theorem P9605169446371438607.correct : P9605169446371438607.Spec := by
  intro n
  simp only [A167389, Nat.add_sub_cancel]

end A167389

/-! ## A167389.P6185738902707247812

`comp[A172513(n+1)-1]+1`
-/

namespace A167389.P6185738902707247812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172513 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A167389.P6185738902707247812

namespace A167389

/-- `comp[A172513(n+1)-1]+1` -/
def P6185738902707247812.Spec : Prop :=
  ∀ n, (P6185738902707247812.a n : ℤ) = A167389 (n + 1)

end A167389

/-! ## A167389.P2562112131651559341

`A033810(A185594(n+2))-2`
-/

namespace A167389.P2562112131651559341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033810 (A185594 (n + 2)).toNat - 2

end

end A167389.P2562112131651559341

namespace A167389

/-- `A033810(A185594(n+2))-2` -/
def P2562112131651559341.Spec : Prop :=
  ∀ n, P2562112131651559341.a n = A167389 (n + 1)

end A167389

/-! ## A167389.P3053199543317959911

`fp[log(A256942(n))]`
-/

namespace A167389.P3053199543317959911
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A256942 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A167389.P3053199543317959911

namespace A167389

/-- `fp[log(A256942(n))]` -/
def P3053199543317959911.Spec : Prop :=
  ∀ n, (P3053199543317959911.a n : ℤ) = A167389 (n + 1)

end A167389

/-!
# A167390: Partial sums of A137442.

The programs for A167390, there is no canonical definition to state claims against.
-/

/-! ## A167390.P13601816501079102653

`∑[A137442(1+n)]`
-/

namespace A167390.P13601816501079102653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137442 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A167390.P13601816501079102653

/-! ## A167390.P18291626142527354834

`A137442(round(acot(n+1)+n)+1)+a(n-1)` with `a(0)=1`
-/

namespace A167390.P18291626142527354834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A137442 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n + 1 : ℝ) + (n : ℝ)) + 1).toNat + a (n - 1)

end

end A167390.P18291626142527354834

/-! ## A167390.P14387356475114393289

`A137442(1+n)+a(A023443(n))` with `a(0)=1`
-/

namespace A167390.P14387356475114393289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A137442 (1 + n) + a (A023443 n).toNat

end

end A167390.P14387356475114393289

/-! ## A167390.P11255002196992234647

`A137442(n+1)+a(n-1)/A054977(n)` with `a(0)=1`
-/

namespace A167390.P11255002196992234647
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A137442 (n + 1) : ℚ) + a (n - 1) / (A054977 n : ℚ)

end

end A167390.P11255002196992234647

/-! ## A167390.P6280794928687862105

`A137442(n+1)+a(n-1)%A307795(n+1)` with `a(0)=1`
-/

namespace A167390.P6280794928687862105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A137442 (n + 1) + Int.tmod (a (n - 1)) (A307795 (n + 1))

end

end A167390.P6280794928687862105

/-! ## A167390.P10158187107284309788

`A175126(2*a(n-1))+A137442(n+1)` with `a(0)=1`
-/

namespace A167390.P10158187107284309788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A175126 (2 * a (n - 1)).toNat + A137442 (n + 1)

end

end A167390.P10158187107284309788

/-!
# A167392: Characteristic function of partition numbers.

The programs for A167392, the canonical program `A167392.P6344065532911616296` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167392 has offset 0).

The definition of A167392 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A167392.P4861466056560606597

`char[A000041(n)]`
-/

namespace A167392.P4861466056560606597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P4861466056560606597

namespace A167392

/-- `char[A000041(n)]` -/
def P4861466056560606597.Spec : Prop :=
  ∀ n, (P4861466056560606597.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P15309562089669990089

`char[A059982(n)]`
-/

namespace A167392.P15309562089669990089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059982 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P15309562089669990089

namespace A167392

/-- `char[A059982(n)]` -/
def P15309562089669990089.Spec : Prop :=
  ∀ n, (P15309562089669990089.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P3962676089219913988

`char[A119620(n)]`
-/

namespace A167392.P3962676089219913988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119620 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P3962676089219913988

namespace A167392

/-- `char[A119620(n)]` -/
def P3962676089219913988.Spec : Prop :=
  ∀ n, (P3962676089219913988.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P6344065532911616296

`char[A140207(n)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A167392

/-- `char[A140207(n)]` -/
def P6344065532911616296.Spec : Prop :=
  ∀ n, (P6344065532911616296.a n : ℤ) = A167392 n

theorem P6344065532911616296.correct : P6344065532911616296.Spec := by
  intro n
  simp only [A167392]

end A167392

/-! ## A167392.P10009074814615127393

`char[A173238(n)]`
-/

namespace A167392.P10009074814615127393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173238 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P10009074814615127393

namespace A167392

/-- `char[A173238(n)]` -/
def P10009074814615127393.Spec : Prop :=
  ∀ n, (P10009074814615127393.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P18259589127587896441

`char[A213598(n)]`
-/

namespace A167392.P18259589127587896441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213598 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P18259589127587896441

namespace A167392

/-- `char[A213598(n)]` -/
def P18259589127587896441.Spec : Prop :=
  ∀ n, (P18259589127587896441.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P2694068818451423299

`char[A330643(n)]`
-/

namespace A167392.P2694068818451423299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330643 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P2694068818451423299

namespace A167392

/-- `char[A330643(n)]` -/
def P2694068818451423299.Spec : Prop :=
  ∀ n, (P2694068818451423299.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P3254217917978632397

`char[∑[A002865(n)]]`
-/

namespace A167392.P3254217917978632397
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P3254217917978632397

namespace A167392

/-- `char[∑[A002865(n)]]` -/
def P3254217917978632397.Spec : Prop :=
  ∀ n, (P3254217917978632397.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P16758471462870698270

`char[A054225(∑[n])]`
-/

namespace A167392.P16758471462870698270
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054225 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P16758471462870698270

namespace A167392

/-- `char[A054225(∑[n])]` -/
def P16758471462870698270.Spec : Prop :=
  ∀ n, (P16758471462870698270.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P11312004231678403376

`char[A256193(∑[n])]`
-/

namespace A167392.P11312004231678403376
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256193 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P11312004231678403376

namespace A167392

/-- `char[A256193(∑[n])]` -/
def P11312004231678403376.Spec : Prop :=
  ∀ n, (P11312004231678403376.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P8715328170810991544

`char[A284592(∑[n])]`
-/

namespace A167392.P8715328170810991544
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284592 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P8715328170810991544

namespace A167392

/-- `char[A284592(∑[n])]` -/
def P8715328170810991544.Spec : Prop :=
  ∀ n, (P8715328170810991544.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P17952415982358138039

`char[Δ[A000070(n)]]`
-/

namespace A167392.P17952415982358138039
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P17952415982358138039

namespace A167392

/-- `char[Δ[A000070(n)]]` -/
def P17952415982358138039.Spec : Prop :=
  ∀ n, (P17952415982358138039.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P13862549045945029363

`char[Δ[A035363(n)]]`
-/

namespace A167392.P13862549045945029363
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P13862549045945029363

namespace A167392

/-- `char[Δ[A035363(n)]]` -/
def P13862549045945029363.Spec : Prop :=
  ∀ n, (P13862549045945029363.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P3761926677882565094

`char[record[A035377(n)]]`
-/

namespace A167392.P3761926677882565094
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P3761926677882565094

namespace A167392

/-- `char[record[A035377(n)]]` -/
def P3761926677882565094.Spec : Prop :=
  ∀ n, (P3761926677882565094.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P5442999548398774277

`char[record[A035444(n)]]`
-/

namespace A167392.P5442999548398774277
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P5442999548398774277

namespace A167392

/-- `char[record[A035444(n)]]` -/
def P5442999548398774277.Spec : Prop :=
  ∀ n, (P5442999548398774277.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P8297401885757901507

`char[A000065(n)+1]`
-/

namespace A167392.P8297401885757901507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P8297401885757901507

namespace A167392

/-- `char[A000065(n)+1]` -/
def P8297401885757901507.Spec : Prop :=
  ∀ n, (P8297401885757901507.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P3357620035593599369

`char[A027293(n+1)]`
-/

namespace A167392.P3357620035593599369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027293 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P3357620035593599369

namespace A167392

/-- `char[A027293(n+1)]` -/
def P3357620035593599369.Spec : Prop :=
  ∀ n, (P3357620035593599369.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P14524239529883151026

`char[A072871(n+1)]`
-/

namespace A167392.P14524239529883151026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072871 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P14524239529883151026

namespace A167392

/-- `char[A072871(n+1)]` -/
def P14524239529883151026.Spec : Prop :=
  ∀ n, (P14524239529883151026.a n : ℤ) = A167392 n

end A167392

/-! ## A167392.P9784896822867269898

`char[A035363(2*n)]`
-/

namespace A167392.P9784896822867269898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167392.P9784896822867269898

namespace A167392

/-- `char[A035363(2*n)]` -/
def P9784896822867269898.Spec : Prop :=
  ∀ n, (P9784896822867269898.a n : ℤ) = A167392 n

end A167392

/-!
# A167393: Characteristic function of the range of A000009.

The programs for A167393, the canonical program `A167393.P6551937182588941582` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167393 has offset 0).

The definition of A167393 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A167393.P16392355080947280747

`char[A000009(n)]`
-/

namespace A167393.P16392355080947280747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P16392355080947280747

namespace A167393

/-- `char[A000009(n)]` -/
def P16392355080947280747.Spec : Prop :=
  ∀ n, (P16392355080947280747.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P16903074246521015297

`char[A172033(n)]`
-/

namespace A167393.P16903074246521015297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172033 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P16903074246521015297

namespace A167393

/-- `char[A172033(n)]` -/
def P16903074246521015297.Spec : Prop :=
  ∀ n, (P16903074246521015297.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P14130329165942980933

`char[A173305(n)]`
-/

namespace A167393.P14130329165942980933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173305 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P14130329165942980933

namespace A167393

/-- `char[A173305(n)]` -/
def P14130329165942980933.Spec : Prop :=
  ∀ n, (P14130329165942980933.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P12808548205731014916

`char[A219347(n)]`
-/

namespace A167393.P12808548205731014916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P12808548205731014916

namespace A167393

/-- `char[A219347(n)]` -/
def P12808548205731014916.Spec : Prop :=
  ∀ n, (P12808548205731014916.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P10431934174731130867

`char[abs(A081360(n))]`
-/

namespace A167393.P10431934174731130867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A081360 n|

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P10431934174731130867

namespace A167393

/-- `char[abs(A081360(n))]` -/
def P10431934174731130867.Spec : Prop :=
  ∀ n, (P10431934174731130867.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P10866698077110895805

`char[A054242(∑[n])]`
-/

namespace A167393.P10866698077110895805
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054242 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P10866698077110895805

namespace A167393

/-- `char[A054242(∑[n])]` -/
def P10866698077110895805.Spec : Prop :=
  ∀ n, (P10866698077110895805.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P271815348377958926

`char[∑[A087897(n)]]`
-/

namespace A167393.P271815348377958926
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P271815348377958926

namespace A167393

/-- `char[∑[A087897(n)]]` -/
def P271815348377958926.Spec : Prop :=
  ∀ n, (P271815348377958926.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P8074654666105650641

`char[A201377(∑[n])]`
-/

namespace A167393.P8074654666105650641
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201377 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P8074654666105650641

namespace A167393

/-- `char[A201377(∑[n])]` -/
def P8074654666105650641.Spec : Prop :=
  ∀ n, (P8074654666105650641.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P14301172490080457696

`char[A264405(∑[n])]`
-/

namespace A167393.P14301172490080457696
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264405 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P14301172490080457696

namespace A167393

/-- `char[A264405(∑[n])]` -/
def P14301172490080457696.Spec : Prop :=
  ∀ n, (P14301172490080457696.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P2223293122997267671

`char[A284593(∑[n])]`
-/

namespace A167393.P2223293122997267671
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284593 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P2223293122997267671

namespace A167393

/-- `char[A284593(∑[n])]` -/
def P2223293122997267671.Spec : Prop :=
  ∀ n, (P2223293122997267671.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P13242201727733253236

`char[A360634(∑[n])]`
-/

namespace A167393.P13242201727733253236
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360634 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P13242201727733253236

namespace A167393

/-- `char[A360634(∑[n])]` -/
def P13242201727733253236.Spec : Prop :=
  ∀ n, (P13242201727733253236.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P7084690812140321688

`char[A364916(∑[n])]`
-/

namespace A167393.P7084690812140321688
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364916 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P7084690812140321688

namespace A167393

/-- `char[A364916(∑[n])]` -/
def P7084690812140321688.Spec : Prop :=
  ∀ n, (P7084690812140321688.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P17962719856248871962

`char[Δ[A035457(n)]]`
-/

namespace A167393.P17962719856248871962
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P17962719856248871962

namespace A167393

/-- `char[Δ[A035457(n)]]` -/
def P17962719856248871962.Spec : Prop :=
  ∀ n, (P17962719856248871962.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P6142662483543576188

`char[Δ[A036469(n)]]`
-/

namespace A167393.P6142662483543576188
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036469 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P6142662483543576188

namespace A167393

/-- `char[Δ[A036469(n)]]` -/
def P6142662483543576188.Spec : Prop :=
  ∀ n, (P6142662483543576188.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P7730701886963116293

`char[A111133(n)+1]`
-/

namespace A167393.P7730701886963116293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111133 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P7730701886963116293

namespace A167393

/-- `char[A111133(n)+1]` -/
def P7730701886963116293.Spec : Prop :=
  ∀ n, (P7730701886963116293.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P5303585582321989244

`char[A117409(n+3)]`
-/

namespace A167393.P5303585582321989244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117409 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P5303585582321989244

namespace A167393

/-- `char[A117409(n+3)]` -/
def P5303585582321989244.Spec : Prop :=
  ∀ n, (P5303585582321989244.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P5492540699214157608

`char[A035457(2*n)]`
-/

namespace A167393.P5492540699214157608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P5492540699214157608

namespace A167393

/-- `char[A035457(2*n)]` -/
def P5492540699214157608.Spec : Prop :=
  ∀ n, (P5492540699214157608.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P3515391226611853829

`char[A059619(2*n²)]`
-/

namespace A167393.P3515391226611853829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059619 (2 * n ^ 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A167393.P3515391226611853829

namespace A167393

/-- `char[A059619(2*n²)]` -/
def P3515391226611853829.Spec : Prop :=
  ∀ n, (P3515391226611853829.a n : ℤ) = A167393 n

end A167393

/-! ## A167393.P6551937182588941582

`char[A026840(∑[n+1])]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A167393

/-- `char[A026840(∑[n+1])]` -/
def P6551937182588941582.Spec : Prop :=
  ∀ n, (P6551937182588941582.a n : ℤ) = A167393 n

theorem P6551937182588941582.correct : P6551937182588941582.Spec := by
  intro n
  simp only [A167393]

end A167393

/-!
# A167394: Largest single or isolated prime < n-th single or isolated composite.

The programs for A167394, there is no canonical definition to state claims against.
-/

/-! ## A167394.P14145926889101749866

`A007510(A162309(1+n))`
-/

namespace A167394.P14145926889101749866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007510 (A162309 (1 + n)).toNat

end

end A167394.P14145926889101749866

/-! ## A167394.P2704510212004208358

`A167277(A162309(n+1))+1`
-/

namespace A167394.P2704510212004208358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167277 (A162309 (n + 1)).toNat + 1

end

end A167394.P2704510212004208358

/-!
# A167395: Smallest single or isolated composite>n-th single or isolated prime.

The programs for A167395, there is no canonical definition to state claims against.
-/

/-! ## A167395.P17404875232444821860

`A014574(A162310(1+n)+1)`
-/

namespace A167395.P17404875232444821860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (A162310 (1 + n) + 1).toNat

end

end A167395.P17404875232444821860

/-! ## A167395.P16331172748118672520

`A163656(A162308(1+n)+1)`
-/

namespace A167395.P16331172748118672520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163656 (A162308 (1 + n) + 1).toNat

end

end A167395.P16331172748118672520

/-! ## A167395.P11287964225550347258

`A167777(A162310(1+n)+2)`
-/

namespace A167395.P11287964225550347258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167777 (A162310 (1 + n) + 2).toNat

end

end A167395.P11287964225550347258

/-! ## A167395.P6130583329899490056

`A001097(A162308(n+1)+1)+1`
-/

namespace A167395.P6130583329899490056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (A162308 (n + 1) + 1).toNat + 1

end

end A167395.P6130583329899490056

/-! ## A167395.P985498798861045570

`A006512(A162310(n+1)+1)-1`
-/

namespace A167395.P985498798861045570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (A162310 (n + 1) + 1).toNat - 1

end

end A167395.P985498798861045570

/-! ## A167395.P2554202120583583506

`A294075(n+1)+A007510(n+1)`
-/

namespace A167395.P2554202120583583506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294075 (n + 1) + A007510 (n + 1)

end

end A167395.P2554202120583583506

/-! ## A167395.P16793084642606056236

`A000203(A001097(A162308(n+1)+1))`
-/

namespace A167395.P16793084642606056236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A001097 (A162308 (n + 1) + 1).toNat).toNat

end

end A167395.P16793084642606056236

/-! ## A167395.P16212480841695114447

`A000010(A001097(A162308(n+1)+2))`
-/

namespace A167395.P16212480841695114447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A001097 (A162308 (n + 1) + 2).toNat).toNat

end

end A167395.P16212480841695114447

/-!
# A167397: n-th single (or isolated or non-twin) prime minus n.

The programs for A167397, the canonical program `A167397.P6695962093421447498` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167397 has offset 1).

The definition of A167397 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007510, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A167397.P6695962093421447498

`A007510(n+1)-(n+1)`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A167397

/-- `A007510(n+1)-(n+1)` -/
def P6695962093421447498.Spec : Prop :=
  ∀ n, P6695962093421447498.a n = A167397 (n + 1)

theorem P6695962093421447498.correct : P6695962093421447498.Spec := by
  intro n
  simp only [A167397, Nat.add_sub_cancel]

end A167397

/-! ## A167397.P2362183604505348645

`A167277(1+n)-n`
-/

namespace A167397.P2362183604505348645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167277 (1 + n) - (n : ℤ)

end

end A167397.P2362183604505348645

namespace A167397

/-- `A167277(1+n)-n` -/
def P2362183604505348645.Spec : Prop :=
  ∀ n, P2362183604505348645.a n = A167397 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2362183604505348645.correct : P2362183604505348645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167397] [A167397.P2362183604505348645.a, A167397.P6695962093421447498.a] [A007510, A007510.P12699692636498883418.a, A167277, A167277.P12308341413257393222.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a]

end A167397

/-! ## A167397.P15859474002700733371

`A164274(n+1)-(A006512(n+1)+n)`
-/

namespace A167397.P15859474002700733371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164274 (n + 1) - (A006512 (n + 1) + (n : ℤ))

end

end A167397.P15859474002700733371

namespace A167397

/-- `A164274(n+1)-(A006512(n+1)+n)` -/
def P15859474002700733371.Spec : Prop :=
  ∀ n, P15859474002700733371.a n = A167397 (n + 1)

end A167397

/-! ## A167397.P3321245440925817084

`A163654(n)-a(n-1)-A005408(n)` with `a(0)=1`
-/

namespace A167397.P3321245440925817084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A163654 n - a (n - 1) - A005408 n

end

end A167397.P3321245440925817084

namespace A167397

/-- `A163654(n)-a(n-1)-A005408(n)` -/
def P3321245440925817084.Spec : Prop :=
  ∀ n, P3321245440925817084.a n = A167397 (n + 1)

end A167397

/-! ## A167397.P18124234781551203386

`A163654(n+1)-A134797(n+1)-(n+1)`
-/

namespace A167397.P18124234781551203386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163654 (n + 1) - A134797 (n + 1) - (n + 1 : ℤ)

end

end A167397.P18124234781551203386

namespace A167397

/-- `A163654(n+1)-A134797(n+1)-(n+1)` -/
def P18124234781551203386.Spec : Prop :=
  ∀ n, P18124234781551203386.a n = A167397 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18124234781551203386.correct : P18124234781551203386.Spec := by
  sequence_tactic Tactics.unfold_references [A167397] [A167397.P18124234781551203386.a, A167397.P6695962093421447498.a] [A007510, A007510.P12699692636498883418.a, A134797, A134797.P10926386183801791278.a, A163654, A163654.P17404434252909917711.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a] {features := ["choose"]}

end A167397

/-! ## A167397.P15527706869703719491

`A164274(n+1)-sqrt(A075369(n+1))-(n+1)`
-/

namespace A167397.P15527706869703719491
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A164274 (n + 1) : ℝ) - Real.sqrt (A075369 (n + 1) : ℝ) - (n + 1 : ℝ)

end

end A167397.P15527706869703719491

namespace A167397

/-- `A164274(n+1)-sqrt(A075369(n+1))-(n+1)` -/
def P15527706869703719491.Spec : Prop :=
  ∀ n, P15527706869703719491.a n = (A167397 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15527706869703719491.correct : P15527706869703719491.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167397] [A167397.P15527706869703719491.a, A167397.P6695962093421447498.a] [A007510, A007510.P12699692636498883418.a, A075369, A075369.P17454409901209698204.a, A164274, A164274.P11426709217476400918.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014574, A014574.P4587706211531852143.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A334142, A334142.P15450815124474884519.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a]

end A167397

/-! ## A167397.P7781488504054109636

`A164274(n+1)-A054735(n+1)/2-(n+1)`
-/

namespace A167397.P7781488504054109636
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164274 (n + 1) : ℚ) - (A054735 (n + 1) : ℚ) / 2 - (n + 1 : ℚ)

end

end A167397.P7781488504054109636

namespace A167397

/-- `A164274(n+1)-A054735(n+1)/2-(n+1)` -/
def P7781488504054109636.Spec : Prop :=
  ∀ n, P7781488504054109636.a n = (A167397 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7781488504054109636.correct : P7781488504054109636.Spec := by
  sequence_tactic Tactics.unfold_references [A167397] [A167397.P7781488504054109636.a, A167397.P6695962093421447498.a] [A007510, A007510.P12699692636498883418.a, A054735, A054735.P17392456198016609014.a, A164274, A164274.P11426709217476400918.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014574, A014574.P4587706211531852143.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A334142, A334142.P15450815124474884519.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a] {features := ["choose"]}

end A167397

/-! ## A167397.P563725171213481806

`A164274(n+1)-A111046(n+1)/4-(n+1)`
-/

namespace A167397.P563725171213481806
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164274 (n + 1) : ℚ) - (A111046 (n + 1) : ℚ) / 4 - (n + 1 : ℚ)

end

end A167397.P563725171213481806

namespace A167397

/-- `A164274(n+1)-A111046(n+1)/4-(n+1)` -/
def P563725171213481806.Spec : Prop :=
  ∀ n, P563725171213481806.a n = (A167397 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P563725171213481806.correct : P563725171213481806.Spec := by
  sequence_tactic Tactics.unfold_references [A167397] [A167397.P563725171213481806.a, A167397.P6695962093421447498.a] [A007510, A007510.P12699692636498883418.a, A111046, A111046.P4495621465565882332.a, A164274, A164274.P11426709217476400918.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014574, A014574.P4587706211531852143.a, A054735, A054735.P17392456198016609014.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A334142, A334142.P15450815124474884519.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a] {features := ["choose"]}

end A167397

/-! ## A167397.P2533964457311442225

`A164274(n+1)-(A176915(n+1)+A078571(n+1))-(n+1)`
-/

namespace A167397.P2533964457311442225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164274 (n + 1) - (A176915 (n + 1) + A078571 (n + 1)) - (n + 1 : ℤ)

end

end A167397.P2533964457311442225

namespace A167397

/-- `A164274(n+1)-(A176915(n+1)+A078571(n+1))-(n+1)` -/
def P2533964457311442225.Spec : Prop :=
  ∀ n, P2533964457311442225.a n = A167397 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2533964457311442225.correct : P2533964457311442225.Spec := by
  sequence_tactic Tactics.unfold_references [A167397] [A167397.P2533964457311442225.a, A167397.P6695962093421447498.a] [A007510, A007510.P12699692636498883418.a, A078571, A078571.P1736636003966483613.a, A164274, A164274.P11426709217476400918.a, A176915, A176915.P10687562346099040879.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A014574, A014574.P4587706211531852143.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A334142, A334142.P15450815124474884519.a, A000010, A000010.P4673923239450215316.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a] {features := ["choose"]}

end A167397

/-! ## A167397.P5234561710498809857

`p?[A167706(n+1)]-(n+1)`
-/

namespace A167397.P5234561710498809857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167706 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - (n + 1 : ℤ)

end

end A167397.P5234561710498809857

namespace A167397

/-- `p?[A167706(n+1)]-(n+1)` -/
def P5234561710498809857.Spec : Prop :=
  ∀ n, P5234561710498809857.a n = A167397 (n + 1)

end A167397

/-! ## A167397.P13208163812511364948

`A000040(A176656(n+1))-(n+1)`
-/

namespace A167397.P13208163812511364948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A176656 (n + 1)).toNat - (n + 1 : ℤ)

end

end A167397.P13208163812511364948

namespace A167397

/-- `A000040(A176656(n+1))-(n+1)` -/
def P13208163812511364948.Spec : Prop :=
  ∀ n, P13208163812511364948.a n = A167397 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13208163812511364948.correct : P13208163812511364948.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A167397] [A167397.P13208163812511364948.a, A167397.P6695962093421447498.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007510, A007510.P12699692636498883418.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A171821, A171821.P6124203405807324285.a]

end A167397

/-! ## A167397.P12775130575064231002

`A000010(A007510(n+1))-n`
-/

namespace A167397.P12775130575064231002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A007510 (n + 1)).toNat - (n : ℤ)

end

end A167397.P12775130575064231002

namespace A167397

/-- `A000010(A007510(n+1))-n` -/
def P12775130575064231002.Spec : Prop :=
  ∀ n, P12775130575064231002.a n = A167397 (n + 1)

end A167397

/-! ## A167397.P2573616250222808836

`record[A007510(A133310(n))-A133310(n)]`
-/

namespace A167397.P2573616250222808836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007510 (A133310 n).toNat - A133310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A167397.P2573616250222808836

namespace A167397

/-- `record[A007510(A133310(n))-A133310(n)]` -/
def P2573616250222808836.Spec : Prop :=
  ∀ n, P2573616250222808836.a n = A167397 (n + 1)

end A167397

/-! ## A167397.P208913567603077265

`∩[A100317(n+1), A141515(n+1)]-n`
-/

namespace A167397.P208913567603077265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100317 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141515 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A167397.P208913567603077265

namespace A167397

/-- `∩[A100317(n+1), A141515(n+1)]-n` -/
def P208913567603077265.Spec : Prop :=
  ∀ n, P208913567603077265.a n = A167397 (n + 1)

end A167397

/-! ## A167397.P17523207683495594040

`p?[A062729(n+1)]-(n+1)`
-/

namespace A167397.P17523207683495594040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062729 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - (n + 1 : ℤ)

end

end A167397.P17523207683495594040

namespace A167397

/-- `p?[A062729(n+1)]-(n+1)` -/
def P17523207683495594040.Spec : Prop :=
  ∀ n, P17523207683495594040.a n = A167397 (n + 1)

end A167397

/-! ## A167397.P9990243257081755856

`lt[A129950(n+1), A129950(n+1)²]-n`
-/

namespace A167397.P9990243257081755856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129950 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) - (n : ℤ)

end

end A167397.P9990243257081755856

namespace A167397

/-- `lt[A129950(n+1), A129950(n+1)²]-n` -/
def P9990243257081755856.Spec : Prop :=
  ∀ n, P9990243257081755856.a n = A167397 (n + 1)

end A167397

/-! ## A167397.P8263720170710302915

`∩[A141515(n+1), A239321(n+1)]-n`
-/

namespace A167397.P8263720170710302915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239321 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A167397.P8263720170710302915

namespace A167397

/-- `∩[A141515(n+1), A239321(n+1)]-n` -/
def P8263720170710302915.Spec : Prop :=
  ∀ n, P8263720170710302915.a n = A167397 (n + 1)

end A167397

/-! ## A167397.P9055942332033697588

`eq[1, A175682(n+1)]-n`
-/

namespace A167397.P9055942332033697588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175682 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - (n : ℤ)

end

end A167397.P9055942332033697588

namespace A167397

/-- `eq[1, A175682(n+1)]-n` -/
def P9055942332033697588.Spec : Prop :=
  ∀ n, P9055942332033697588.a n = A167397 (n + 1)

end A167397

/-!
# A167398: a(n) = Fibonacci(11*n).

The programs for A167398, the canonical program `A167398.P14563337422723597165` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A167398 has offset 0).

The definition of A167398 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(11*n)` (program `A167398.P14563337422723597165`, by `A167398.P14563337422723597165.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A167398.P13009548674867021649

`ogf(89x/(1-199x-x^2))`
-/

namespace A167398.P13009548674867021649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 89] [1, -199, -1] n

end

end A167398.P13009548674867021649

namespace A167398

/-- `ogf(89x/(1-199x-x^2))` -/
def P13009548674867021649.Spec : Prop :=
  ∀ n, P13009548674867021649.a n = A167398 n

end A167398

/-! ## A167398.P16119962068734190939

`199*a(n-1)+a(n-2)` with `a(0)=0, a(1)=89`
-/

namespace A167398.P16119962068734190939
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 89] fun n a =>
  199 * a (n - 1) + a (n - 2)

end

end A167398.P16119962068734190939

namespace A167398

/-- `199*a(n-1)+a(n-2)` -/
def P16119962068734190939.Spec : Prop :=
  ∀ n, (P16119962068734190939.a n : ℤ) = A167398 n

end A167398

/-! ## A167398.P14563337422723597165

`A000045(11*n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A167398

/-- `A000045(11*n)` -/
def P14563337422723597165.Spec : Prop :=
  ∀ n, P14563337422723597165.a n = A167398 n

theorem P14563337422723597165.correct : P14563337422723597165.Spec := by
  intro n
  simp only [A167398]

end A167398

/-! ## A167398.P7724121843399318762

`89*A305413(n)`
-/

namespace A167398.P7724121843399318762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  89 * A305413 n

end

end A167398.P7724121843399318762

namespace A167398

/-- `89*A305413(n)` -/
def P7724121843399318762.Spec : Prop :=
  ∀ n, P7724121843399318762.a n = A167398 n

end A167398

/-! ## A167398.P17339142895804522252

`A053602(22*n)`
-/

namespace A167398.P17339142895804522252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (22 * n)

end

end A167398.P17339142895804522252

namespace A167398

/-- `A053602(22*n)` -/
def P17339142895804522252.Spec : Prop :=
  ∀ n, P17339142895804522252.a n = A167398 n

end A167398

/-!
# A167399: a(n) = frequency with which each prime is the sum of the members of each subset of size N of the set {1..N^2} over N.

The programs for A167399, there is no canonical definition to state claims against.
-/

/-! ## A167399.P6727262082923101915

`A000196(A075857(n+1)*A075864(n))`
-/

namespace A167399.P6727262082923101915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A075857 (n + 1) * A075864 n).toNat

end

end A167399.P6727262082923101915

/-! ## A167399.P18083076525004398333

`A241507(2*n+3)-A241494(A241463(n+1))`
-/

namespace A167399.P18083076525004398333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241507 (2 * n + 3) - A241494 (A241463 (n + 1)).toNat

end

end A167399.P18083076525004398333

