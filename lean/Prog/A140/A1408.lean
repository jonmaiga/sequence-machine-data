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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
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
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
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
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A140800: Total number of vertices in all finite n-dimensional convex regular polytopes, or 0 if the number is infinite.

The programs for A140800, there is no canonical definition to state claims against.
-/

/-! ## A140800.P2044808517553241859

`A281110(A281037(n))-A281050(n+1)`
-/

namespace A140800.P2044808517553241859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281110 (A281037 n).toNat - A281050 (n + 1)

end

end A140800.P2044808517553241859

/-!
# A140801: a(0)=360, a(n) = a(n-1) + 720 for n>=1.

The programs for A140801, the canonical program `A140801.P8949994983236513660` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140801 has offset 0).

The definition of A140801 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+720` (program `A140801.P8949994983236513660`, by `A140801.P8949994983236513660.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140801.P4761049125752980202

`360+720*n`
-/

namespace A140801.P4761049125752980202
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  360 + 720 * n

end

end A140801.P4761049125752980202

namespace A140801

/-- `360+720*n` -/
def P4761049125752980202.Spec : Prop :=
  ∀ n, (P4761049125752980202.a n : ℤ) = A140801 n

/-- Found by the tactic `induction_first_order`. -/
theorem P4761049125752980202.correct : P4761049125752980202.Spec := by
  intro n
  induction n with
  | zero => simp [A140801, A140801.P4761049125752980202.a, A140801.P8949994983236513660.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A140801, Nat.add_sub_cancel, A140801.P4761049125752980202.a, A140801.P8949994983236513660.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A140801

/-! ## A140801.P8949994983236513660

`a(n-1)+720` with `a(0)=360`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140801

/-- `a(n-1)+720` -/
def P8949994983236513660.Spec : Prop :=
  ∀ n, (P8949994983236513660.a n : ℤ) = A140801 n

theorem P8949994983236513660.correct : P8949994983236513660.Spec := by
  intro n
  simp only [A140801]

end A140801

/-!
# A140802: a(n) = binomial(n+3, 3)*8^n.

The programs for A140802, the canonical program `A140802.P2717950046947541867` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140802 has offset 0).

The definition of A140802 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+3, 3)*8^n` (program `A140802.P2717950046947541867`, by `A140802.P2717950046947541867.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140802.P1949364510775223919

`8^n*C(n+3, 3)`
-/

namespace A140802.P1949364510775223919
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 ^ n * Nat.choose (n + 3) 3

end

end A140802.P1949364510775223919

namespace A140802

/-- `8^n*C(n+3, 3)` -/
def P1949364510775223919.Spec : Prop :=
  ∀ n, (P1949364510775223919.a n : ℤ) = A140802 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1949364510775223919.correct : P1949364510775223919.Spec := by
  intro n
  simp only [A140802, Nat.add_sub_cancel, A140802.P1949364510775223919.a, A140802.P2717950046947541867.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A140802

/-! ## A140802.P2717950046947541867

`C(n+3, 3)*8^n`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140802

/-- `C(n+3, 3)*8^n` -/
def P2717950046947541867.Spec : Prop :=
  ∀ n, (P2717950046947541867.a n : ℤ) = A140802 n

theorem P2717950046947541867.correct : P2717950046947541867.Spec := by
  intro n
  simp only [A140802]

end A140802

/-! ## A140802.P11876424240778921067

`∑[∑[1+n]]*8^n`
-/

namespace A140802.P11876424240778921067
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * 8 ^ n

end

end A140802.P11876424240778921067

namespace A140802

/-- `∑[∑[1+n]]*8^n` -/
def P11876424240778921067.Spec : Prop :=
  ∀ n, (P11876424240778921067.a n : ℤ) = A140802 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11876424240778921067.correct : P11876424240778921067.Spec := by
  sequence_tactic Tactics.offset_window_closers [A140802] [A140802.P11876424240778921067.f2, A140802.P11876424240778921067.f1, A140802.P11876424240778921067.a, A140802.P2717950046947541867.a] []

end A140802

/-! ## A140802.P16592546238169406

`abs(4*(6/n+2)*a(n-1))` with `a(0)=1`
-/

namespace A140802.P16592546238169406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  |4 * ((6 / (n : ℚ) + 2) * a (n - 1))|

end

end A140802.P16592546238169406

namespace A140802

/-- `abs(4*(6/n+2)*a(n-1))` -/
def P16592546238169406.Spec : Prop :=
  ∀ n, P16592546238169406.a n = (A140802 n : ℚ)

end A140802

/-! ## A140802.P7729977278454074067

`round(4*(6/n+2)*a(n-1))` with `a(0)=1`
-/

namespace A140802.P7729977278454074067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (4 * ((6 / (n : ℚ) + 2) * (a (n - 1) : ℚ)))

end

end A140802.P7729977278454074067

namespace A140802

/-- `round(4*(6/n+2)*a(n-1))` -/
def P7729977278454074067.Spec : Prop :=
  ∀ n, P7729977278454074067.a n = A140802 n

end A140802

/-! ## A140802.P6887304845418450276

`4*((6/n+2)*a(n-1)+1)-4` with `a(0)=1`
-/

namespace A140802.P6887304845418450276
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  4 * ((6 / (n : ℚ) + 2) * a (n - 1) + 1) - 4

end

end A140802.P6887304845418450276

namespace A140802

/-- `4*((6/n+2)*a(n-1)+1)-4` -/
def P6887304845418450276.Spec : Prop :=
  ∀ n, P6887304845418450276.a n = (A140802 n : ℚ)

end A140802

/-! ## A140802.P9759669915389692043

`∑[∑[2*(n+1)]]*A000079(3*n+1)/4`
-/

namespace A140802.P9759669915389692043
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A000079 (3 * n + 1) : ℚ) / 4

end

end A140802.P9759669915389692043

namespace A140802

/-- `∑[∑[2*(n+1)]]*A000079(3*n+1)/4` -/
def P9759669915389692043.Spec : Prop :=
  ∀ n, P9759669915389692043.a n = (A140802 n : ℚ)

end A140802

/-! ## A140802.P2967846966172571869

`A038279(A167614(n+2))`
-/

namespace A140802.P2967846966172571869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038279 (A167614 (n + 2)).toNat

end

end A140802.P2967846966172571869

namespace A140802

/-- `A038279(A167614(n+2))` -/
def P2967846966172571869.Spec : Prop :=
  ∀ n, P2967846966172571869.a n = A140802 n

end A140802

/-! ## A140802.P9783436180361507976

`A013615(∑[n+3]+n+3)`
-/

namespace A140802.P9783436180361507976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013615 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A140802.P9783436180361507976

namespace A140802

/-- `A013615(∑[n+3]+n+3)` -/
def P9783436180361507976.Spec : Prop :=
  ∀ n, P9783436180361507976.a n = A140802 n

end A140802

/-! ## A140802.P12184797453383287095

`A001788(n+1)*A038846(n)/A000217(n+1)`
-/

namespace A140802.P12184797453383287095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001788 (n + 1) * A038846 n : ℚ) / (A000217 (n + 1) : ℚ)

end

end A140802.P12184797453383287095

namespace A140802

/-- `A001788(n+1)*A038846(n)/A000217(n+1)` -/
def P12184797453383287095.Spec : Prop :=
  ∀ n, P12184797453383287095.a n = (A140802 n : ℚ)

end A140802

/-!
# A140803: Numbers of the form (2^(p*q)-1) /((2^p-1)*(2^q-1)), where p>q are primes.

The programs for A140803, there is no canonical definition to state claims against.
-/

/-! ## A140803.P18326961261456730841

`filter[A112674(n+1), A296084(#)]`
-/

namespace A140803.P18326961261456730841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112674 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A296084 (f1 j).toNat = 1) n)

end

end A140803.P18326961261456730841

/-! ## A140803.P3709786675137814517

`filter[A112674(n+2), A355820(#)]`
-/

namespace A140803.P3709786675137814517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112674 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355820 (f1 j).toNat = 1) n)

end

end A140803.P3709786675137814517

/-!
# A140804: Positions of harmonic numbers in the EKG sequence.

The programs for A140804, there is no canonical definition to state claims against.
-/

/-! ## A140804.P4096959361364946666

`A064421(A001599(n+1))+1`
-/

namespace A140804.P4096959361364946666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064421 (A001599 (n + 1)).toNat + 1

end

end A140804.P4096959361364946666

/-! ## A140804.P3120769079937461965

`∑{d}[A001599(n+1), A304526(#)]`
-/

namespace A140804.P3120769079937461965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001599 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A304526 d

end

end A140804.P3120769079937461965

/-! ## A140804.P11114137238366232350

`A064664(A001599(n+1))`
-/

namespace A140804.P11114137238366232350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064664 (A001599 (n + 1)).toNat

end

end A140804.P11114137238366232350

/-!
# A140805: Triangle T(n, k) read by rows T(n,k) = binomial(n, k)^binomial(n, k).

The programs for A140805, the canonical program `A140805.P2255514845355950488` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140805 has offset 1).

The definition of A140805 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n), col(n))^C(row(n), col(n))` (program `A140805.P2255514845355950488`, by `A140805.P2255514845355950488.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140805.P2255514845355950488

`C(row(n), col(n))^C(row(n), col(n))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140805

/-- `C(row(n), col(n))^C(row(n), col(n))` -/
def P2255514845355950488.Spec : Prop :=
  ∀ n, (P2255514845355950488.a n : ℤ) = A140805 (n + 1)

theorem P2255514845355950488.correct : P2255514845355950488.Spec := by
  intro n
  simp only [A140805, Nat.add_sub_cancel]

end A140805

/-! ## A140805.P13939530082988664492

`A000312(C(row(n), col(n)))`
-/

namespace A140805.P13939530082988664492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000312 (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n))

end

end A140805.P13939530082988664492

namespace A140805

/-- `A000312(C(row(n), col(n)))` -/
def P13939530082988664492.Spec : Prop :=
  ∀ n, P13939530082988664492.a n = A140805 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13939530082988664492.correct : P13939530082988664492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140805] [A140805.P13939530082988664492.a, A140805.P2255514845355950488.a] [A000312, A000312.P3932771318196185165.a]

end A140805

/-! ## A140805.P4812265990732958373

`A110138(2*C(row(n), col(n)))`
-/

namespace A140805.P4812265990732958373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110138 (2 * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n))

end

end A140805.P4812265990732958373

namespace A140805

/-- `A110138(2*C(row(n), col(n)))` -/
def P4812265990732958373.Spec : Prop :=
  ∀ n, P4812265990732958373.a n = A140805 (n + 1)

end A140805

/-! ## A140805.P4939603580779276616

`C(row(n), col(n))^A007318(n)`
-/

namespace A140805.P4939603580779276616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℚ) ^ (A007318 n : ℤ)

end

end A140805.P4939603580779276616

namespace A140805

/-- `C(row(n), col(n))^A007318(n)` -/
def P4939603580779276616.Spec : Prop :=
  ∀ n, P4939603580779276616.a n = (A140805 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4939603580779276616.correct : P4939603580779276616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140805] [A140805.P4939603580779276616.a, A140805.P2255514845355950488.a] [A007318, A007318.P11755526479805562006.a]

end A140805

/-! ## A140805.P13721422710808432852

`C(row(n), col(n))^A206735(n)`
-/

namespace A140805.P13721422710808432852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℚ) ^ (A206735 n : ℤ)

end

end A140805.P13721422710808432852

namespace A140805

/-- `C(row(n), col(n))^A206735(n)` -/
def P13721422710808432852.Spec : Prop :=
  ∀ n, P13721422710808432852.a n = (A140805 (n + 1) : ℚ)

end A140805

/-!
# A140806: Expansion of x *(1+x) *(x^2+1) *(15*x^4+1) / ( (x^4-2*x^3+2*x^2+2*x+1) *(x^4+2*x^3+2*x^2-2*x+1) ).

The programs for A140806, the canonical program `A140806.P10139889940397855815` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140806 has offset 1).

The definition of A140806 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x+x^2+x^3+15x^4+15x^5+15x^6+15x^7)/(1+14x^4+x^8))` (program `A140806.P10139889940397855815`, by `A140806.P10139889940397855815.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140806.P10139889940397855815

`ogf((1+x+x^2+x^3+15x^4+15x^5+15x^6+15x^7)/(1+14x^4+x^8))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140806

/-- `ogf((1+x+x^2+x^3+15x^4+15x^5+15x^6+15x^7)/(1+14x^4+x^8))` -/
def P10139889940397855815.Spec : Prop :=
  ∀ n, P10139889940397855815.a n = A140806 (n + 1)

theorem P10139889940397855815.correct : P10139889940397855815.Spec := by
  intro n
  simp only [A140806, Nat.add_sub_cancel]

end A140806

/-! ## A140806.P157089302639912134

`A122572(floor(n/4)+1)`
-/

namespace A140806.P157089302639912134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122572 (⌊(n : ℚ) / 4⌋ + 1).toNat

end

end A140806.P157089302639912134

namespace A140806

/-- `A122572(floor(n/4)+1)` -/
def P157089302639912134.Spec : Prop :=
  ∀ n, P157089302639912134.a n = A140806 (n + 1)

end A140806

/-!
# A140807: a(n) is the largest integer such that n^k is palindromic in binary for all nonnegative integers k that are <= a(n).

The programs for A140807, the canonical program `A140807.P3846438794985278792` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140807 has offset 2).

The definition of A140807 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140807.P12205913455654275585

`val(A264618(2+n), n+2)`
-/

namespace A140807.P12205913455654275585
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A264618 (2 + n)).toNat (n + 2)

end

end A140807.P12205913455654275585

namespace A140807

/-- `val(A264618(2+n), n+2)` -/
def P12205913455654275585.Spec : Prop :=
  ∀ n, (P12205913455654275585.a n : ℤ) = A140807 (n + 2)

end A140807

/-! ## A140807.P7800287605294847691

`C(3, 5-ceil(ratio[A206913(n+1)]))`
-/

namespace A140807.P7800287605294847691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206913 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (5 - ⌈(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉).toNat

end

end A140807.P7800287605294847691

namespace A140807

/-- `C(3, 5-ceil(ratio[A206913(n+1)]))` -/
def P7800287605294847691.Spec : Prop :=
  ∀ n, (P7800287605294847691.a n : ℤ) = A140807 (n + 2)

end A140807

/-! ## A140807.P791512833944535934

`C(A175297(n+2), 2-char[1]+n)`
-/

namespace A140807.P791512833944535934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A175297 (n + 2)).toNat (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)).toNat

end

end A140807.P791512833944535934

namespace A140807

/-- `C(A175297(n+2), 2-char[1]+n)` -/
def P791512833944535934.Spec : Prop :=
  ∀ n, (P791512833944535934.a n : ℤ) = A140807 (n + 2)

end A140807

/-! ## A140807.P10936680720587270371

`A005540(ceil(ratio[A206913(n+1)]))`
-/

namespace A140807.P10936680720587270371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206913 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005540 ⌈(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉.toNat

end

end A140807.P10936680720587270371

namespace A140807

/-- `A005540(ceil(ratio[A206913(n+1)]))` -/
def P10936680720587270371.Spec : Prop :=
  ∀ n, P10936680720587270371.a n = A140807 (n + 2)

end A140807

/-! ## A140807.P13782975142164348720

`A006995(ceil(ratio[A206913(1+n)]))`
-/

namespace A140807.P13782975142164348720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206913 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 ⌈(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉.toNat

end

end A140807.P13782975142164348720

namespace A140807

/-- `A006995(ceil(ratio[A206913(1+n)]))` -/
def P13782975142164348720.Spec : Prop :=
  ∀ n, P13782975142164348720.a n = A140807 (n + 2)

end A140807

/-! ## A140807.P9676889150362544544

`A343006(3*ceil(ratio[A206913(n+1)])+1)`
-/

namespace A140807.P9676889150362544544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206913 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343006 (3 * ⌈(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉ + 1).toNat

end

end A140807.P9676889150362544544

namespace A140807

/-- `A343006(3*ceil(ratio[A206913(n+1)])+1)` -/
def P9676889150362544544.Spec : Prop :=
  ∀ n, P9676889150362544544.a n = A140807 (n + 2)

end A140807

/-! ## A140807.P3846438794985278792

`floor(A175297(n+2)/(A175298(n+1)-2))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A140807

/-- `floor(A175297(n+2)/(A175298(n+1)-2))` -/
def P3846438794985278792.Spec : Prop :=
  ∀ n, P3846438794985278792.a n = A140807 (n + 2)

theorem P3846438794985278792.correct : P3846438794985278792.Spec := by
  intro n
  simp only [A140807, Nat.add_sub_cancel]

end A140807

/-! ## A140807.P13507353541330028788

`floor(A175297(n+2)/(A206914(n+1)-2))`
-/

namespace A140807.P13507353541330028788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A175297 (n + 2) : ℚ) / (A206914 (n + 1) - 2 : ℚ)⌋

end

end A140807.P13507353541330028788

namespace A140807

/-- `floor(A175297(n+2)/(A206914(n+1)-2))` -/
def P13507353541330028788.Spec : Prop :=
  ∀ n, P13507353541330028788.a n = A140807 (n + 2)

end A140807

/-! ## A140807.P6048514399801338657

`floor(val(A055944(2*(n+2)), n+2)/6*π²)`
-/

namespace A140807.P6048514399801338657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((SequenceMachineLib.valuation (A055944 (2 * (n + 2))).toNat (n + 2) : ℚ) / 6 : ℝ) * Real.pi ^ 2⌋

end

end A140807.P6048514399801338657

namespace A140807

/-- `floor(val(A055944(2*(n+2)), n+2)/6*π²)` -/
def P6048514399801338657.Spec : Prop :=
  ∀ n, P6048514399801338657.a n = A140807 (n + 2)

end A140807

/-! ## A140807.P3395372743625462500

`A014963(∑[n+1])-A178226(n+2)`
-/

namespace A140807.P3395372743625462500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (∑ j ∈ Finset.range (n + 1), f1 j) - A178226 (n + 2)

end

end A140807.P3395372743625462500

namespace A140807

/-- `A014963(∑[n+1])-A178226(n+2)` -/
def P3395372743625462500.Spec : Prop :=
  ∀ n, P3395372743625462500.a n = A140807 (n + 2)

end A140807

/-!
# A140809: 10^n-th squarefree number > 1.

The programs for A140809, there is no canonical definition to state claims against.
-/

/-! ## A140809.P12009705173782716880

`A144338(10^n)`
-/

namespace A140809.P12009705173782716880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144338 (10 ^ n)

end

end A140809.P12009705173782716880

/-!
# A140811: a(n) = 6*n^2 - 1.

The programs for A140811, the canonical program `A140811.P17716776478933671421` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140811 has offset 0).

The definition of A140811 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*n²-1` (program `A140811.P17716776478933671421`, by `A140811.P17716776478933671421.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140811.P17716776478933671421

`6*n²-1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140811

/-- `6*n²-1` -/
def P17716776478933671421.Spec : Prop :=
  ∀ n, P17716776478933671421.a n = A140811 n

theorem P17716776478933671421.correct : P17716776478933671421.Spec := by
  intro n
  simp only [A140811]

end A140811

/-! ## A140811.P17790109233280229217

`ogf((-1+8x+5x^2)/(1-3x+3x^2-x^3))`
-/

namespace A140811.P17790109233280229217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 8, 5] [1, -3, 3, -1] n

end

end A140811.P17790109233280229217

namespace A140811

/-- `ogf((-1+8x+5x^2)/(1-3x+3x^2-x^3))` -/
def P17790109233280229217.Spec : Prop :=
  ∀ n, P17790109233280229217.a n = A140811 n

/-- Found by the tactic `generating_function`. -/
theorem P17790109233280229217.correct : P17790109233280229217.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140811, Nat.add_sub_cancel, A140811.P17790109233280229217.a, A140811.P17716776478933671421.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A140811

/-! ## A140811.P8342096865260059503

`a(n-1)+12*n-6` with `a(0)=-1`
-/

namespace A140811.P8342096865260059503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n a =>
  a (n - 1) + (12 * n : ℤ) - 6

end

end A140811.P8342096865260059503

namespace A140811

/-- `a(n-1)+12*n-6` -/
def P8342096865260059503.Spec : Prop :=
  ∀ n, P8342096865260059503.a n = A140811 n

/-- Found by the tactic `induction_first_order`. -/
theorem P8342096865260059503.correct : P8342096865260059503.Spec := by
  intro n
  induction n with
  | zero => simp [A140811, A140811.P8342096865260059503.a, A140811.P17716776478933671421.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A140811, Nat.add_sub_cancel, A140811.P8342096865260059503.a, A140811.P17716776478933671421.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A140811

/-! ## A140811.P859888373141308826

`xor(-(6*n²), -1)`
-/

namespace A140811.P859888373141308826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(6 * n ^ 2 : ℤ)) (-1)

end

end A140811.P859888373141308826

namespace A140811

/-- `xor(-(6*n²), -1)` -/
def P859888373141308826.Spec : Prop :=
  ∀ n, P859888373141308826.a n = A140811 n

end A140811

/-! ## A140811.P2736670969003979690

`-or(1, -(6*n²))`
-/

namespace A140811.P2736670969003979690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 (-(6 * n ^ 2 : ℤ))

end

end A140811.P2736670969003979690

namespace A140811

/-- `-or(1, -(6*n²))` -/
def P2736670969003979690.Spec : Prop :=
  ∀ n, P2736670969003979690.a n = A140811 n

end A140811

/-! ## A140811.P17909252681064739815

`or(5, 6*n^2-5)`
-/

namespace A140811.P17909252681064739815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 5 ((6 * n ^ 2 : ℤ) - 5)

end

end A140811.P17909252681064739815

namespace A140811

/-- `or(5, 6*n^2-5)` -/
def P17909252681064739815.Spec : Prop :=
  ∀ n, P17909252681064739815.a n = A140811 n

end A140811

/-! ## A140811.P13572611596715574473

`-xor(1, -(n*6*n))`
-/

namespace A140811.P13572611596715574473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor 1 (-(n * (6 * n) : ℤ))

end

end A140811.P13572611596715574473

namespace A140811

/-- `-xor(1, -(n*6*n))` -/
def P13572611596715574473.Spec : Prop :=
  ∀ n, P13572611596715574473.a n = A140811 n

end A140811

/-! ## A140811.P11997430317863514459

`∑[a(n-1)+12]` with `a(0)=-1, a(1)=6`
-/

namespace A140811.P11997430317863514459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 6] fun n f1 =>
  f1 (n - 1) + 12

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140811.P11997430317863514459

namespace A140811

/-- `∑[a(n-1)+12]` -/
def P11997430317863514459.Spec : Prop :=
  ∀ n, P11997430317863514459.a n = A140811 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11997430317863514459.correct : P11997430317863514459.Spec := by
  sequence_tactic Tactics.keepers_merged [A140811] [A140811.P11997430317863514459.f1, A140811.P11997430317863514459.a, A140811.P17716776478933671421.a] []

end A140811

/-! ## A140811.P5053801804082800223

`∑[ogf((-1+8x+5x^2)/(1-2x+x^2))]`
-/

namespace A140811.P5053801804082800223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 8, 5] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140811.P5053801804082800223

namespace A140811

/-- `∑[ogf((-1+8x+5x^2)/(1-2x+x^2))]` -/
def P5053801804082800223.Spec : Prop :=
  ∀ n, P5053801804082800223.a n = A140811 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5053801804082800223.correct : P5053801804082800223.Spec := by
  sequence_tactic Tactics.keepers_merged [A140811] [A140811.P5053801804082800223.f1, A140811.P5053801804082800223.a, A140811.P17716776478933671421.a] []

end A140811

/-! ## A140811.P12080476997892805994

`5-∑[a(n-1)-12]` with `a(0)=6`
-/

namespace A140811.P12080476997892805994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  f1 (n - 1) - 12

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140811.P12080476997892805994

namespace A140811

/-- `5-∑[a(n-1)-12]` -/
def P12080476997892805994.Spec : Prop :=
  ∀ n, P12080476997892805994.a n = A140811 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12080476997892805994.correct : P12080476997892805994.Spec := by
  sequence_tactic Tactics.keepers_merged [A140811] [A140811.P12080476997892805994.f1, A140811.P12080476997892805994.a, A140811.P17716776478933671421.a] []

end A140811

/-! ## A140811.P50873520933755338

`Δ[Δ[C((n-1)², 2)]-n]`
-/

namespace A140811.P50873520933755338
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (((n : ℤ) - 1) ^ 2).toNat 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140811.P50873520933755338

namespace A140811

/-- `Δ[Δ[C((n-1)², 2)]-n]` -/
def P50873520933755338.Spec : Prop :=
  ∀ n, P50873520933755338.a n = A140811 n

end A140811

/-! ## A140811.P8269166385403572687

`Δ[(C(2*n, 2)-1)*(n-1)]`
-/

namespace A140811.P8269166385403572687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (2 * n) 2 : ℤ) - 1) * ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140811.P8269166385403572687

namespace A140811

/-- `Δ[(C(2*n, 2)-1)*(n-1)]` -/
def P8269166385403572687.Spec : Prop :=
  ∀ n, P8269166385403572687.a n = A140811 n

/-- Found by the tactic `unfold_references`. -/
theorem P8269166385403572687.correct : P8269166385403572687.Spec := by
  intro n
  simp only [A140811, Nat.add_sub_cancel, A140811.P8269166385403572687.f1, A140811.P8269166385403572687.a, A140811.P17716776478933671421.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A140811

/-! ## A140811.P1950233711640212655

`Δ[(lcm(n, 2*n+1)+2)*(n-2)]`
-/

namespace A140811.P1950233711640212655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm n (2 * n + 1) + 2 : ℤ) * ((n : ℤ) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140811.P1950233711640212655

namespace A140811

/-- `Δ[(lcm(n, 2*n+1)+2)*(n-2)]` -/
def P1950233711640212655.Spec : Prop :=
  ∀ n, P1950233711640212655.a n = A140811 n

end A140811

/-! ## A140811.P13026812566930145118

`Δ[(n-1)*(n-1)*xor(1, 2*n)]`
-/

namespace A140811.P13026812566930145118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (((n : ℤ) - 1) * (Nat.xor 1 (2 * n) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140811.P13026812566930145118

namespace A140811

/-- `Δ[(n-1)*(n-1)*xor(1, 2*n)]` -/
def P13026812566930145118.Spec : Prop :=
  ∀ n, P13026812566930145118.a n = A140811 n

end A140811

/-! ## A140811.P10662999611520187070

`Δ[(2*n+1)*(n-1)^gcd(2, 2*n)]`
-/

namespace A140811.P10662999611520187070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * ((n : ℤ) - 1) ^ Nat.gcd 2 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140811.P10662999611520187070

namespace A140811

/-- `Δ[(2*n+1)*(n-1)^gcd(2, 2*n)]` -/
def P10662999611520187070.Spec : Prop :=
  ∀ n, P10662999611520187070.a n = A140811 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P10662999611520187070.correct : P10662999611520187070.Spec := by
  intro n
  simp only [A140811, Nat.add_sub_cancel, A140811.P10662999611520187070.f1, A140811.P10662999611520187070.a, A140811.P17716776478933671421.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A140811

/-! ## A140811.P8355197360205094898

`Δ[(2*n+1)*((2*n+1)%(n+2))²]`
-/

namespace A140811.P8355197360205094898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * ((2 * n + 1) % (n + 2)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A140811.P8355197360205094898

namespace A140811

/-- `Δ[(2*n+1)*((2*n+1)%(n+2))²]` -/
def P8355197360205094898.Spec : Prop :=
  ∀ n, P8355197360205094898.a n = A140811 n

end A140811

/-! ## A140811.P8933365257072222911

`record[(2*n+1)*(n+2)-lcm(n+1, n+3)]`
-/

namespace A140811.P8933365257072222911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1) * (n + 2) : ℤ) - (Nat.lcm (n + 1) (n + 3) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140811.P8933365257072222911

namespace A140811

/-- `record[(2*n+1)*(n+2)-lcm(n+1, n+3)]` -/
def P8933365257072222911.Spec : Prop :=
  ∀ n, P8933365257072222911.a n = A140811 n

end A140811

/-! ## A140811.P10876026638794789860

`Δ[A152064(n)]`
-/

namespace A140811.P10876026638794789860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152064 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140811.P10876026638794789860

namespace A140811

/-- `Δ[A152064(n)]` -/
def P10876026638794789860.Spec : Prop :=
  ∀ n, P10876026638794789860.a n = A140811 n

/-- Found by the tactic `unfold_references`. -/
theorem P10876026638794789860.correct : P10876026638794789860.Spec := by
  intro n
  simp only [A140811, Nat.add_sub_cancel, A140811.P10876026638794789860.f1, A140811.P10876026638794789860.a, A140811.P17716776478933671421.a, A152064, A152064.P7157481000966837633.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140811

/-! ## A140811.P16831916121100721803

`floor(A158463(n)/2)`
-/

namespace A140811.P16831916121100721803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A158463 n : ℚ) / 2⌋

end

end A140811.P16831916121100721803

namespace A140811

/-- `floor(A158463(n)/2)` -/
def P16831916121100721803.Spec : Prop :=
  ∀ n, P16831916121100721803.a n = A140811 n

end A140811

/-! ## A140811.P1732056669305015634

`(A135453(n)-2)/2`
-/

namespace A140811.P1732056669305015634
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135453 n - 2 : ℚ) / 2

end

end A140811.P1732056669305015634

namespace A140811

/-- `(A135453(n)-2)/2` -/
def P1732056669305015634.Spec : Prop :=
  ∀ n, P1732056669305015634.a n = (A140811 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1732056669305015634.correct : P1732056669305015634.Spec := by
  intro n
  simp only [A140811, Nat.add_sub_cancel, A140811.P1732056669305015634.a, A140811.P17716776478933671421.a, A135453, A135453.P11012822800042862878.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140811

/-!
# A140812: a(n) = A051717(2n) + A051717(2n+1).

The programs for A140812, the canonical program `A140812.P6882242940985377112` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140812 has offset 0).

The definition of A140812 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051717, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A140812.P6882242940985377112

`A051717(2*n)+A051717(2*n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A140812

/-- `A051717(2*n)+A051717(2*n+1)` -/
def P6882242940985377112.Spec : Prop :=
  ∀ n, P6882242940985377112.a n = A140812 n

theorem P6882242940985377112.correct : P6882242940985377112.Spec := by
  intro n
  simp only [A140812]

end A140812

/-! ## A140812.P15219155271398070814

`A141056(2*n)+A051717(A004277(n))`
-/

namespace A140812.P15219155271398070814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141056 (2 * n) + A051717 (A004277 n).toNat

end

end A140812.P15219155271398070814

namespace A140812

/-- `A141056(2*n)+A051717(A004277(n))` -/
def P15219155271398070814.Spec : Prop :=
  ∀ n, P15219155271398070814.a n = A140812 n

end A140812

/-! ## A140812.P936722733733487854

`(A020639(A000010(n+1))+2)*A001897(n)`
-/

namespace A140812.P936722733733487854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020639 (A000010 (n + 1)).toNat + 2) * A001897 n

end

end A140812.P936722733733487854

namespace A140812

/-- `(A020639(A000010(n+1))+2)*A001897(n)` -/
def P936722733733487854.Spec : Prop :=
  ∀ n, P936722733733487854.a n = A140812 n

end A140812

/-! ## A140812.P4185650188095226175

`A051717(2*n)+A006954(n+1)`
-/

namespace A140812.P4185650188095226175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051717 (2 * n) + A006954 (n + 1)

end

end A140812.P4185650188095226175

namespace A140812

/-- `A051717(2*n)+A006954(n+1)` -/
def P4185650188095226175.Spec : Prop :=
  ∀ n, P4185650188095226175.a n = A140812 n

end A140812

/-! ## A140812.P14911120638600823495

`A132084(n)+A006954(n+1)`
-/

namespace A140812.P14911120638600823495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132084 n + A006954 (n + 1)

end

end A140812.P14911120638600823495

namespace A140812

/-- `A132084(n)+A006954(n+1)` -/
def P14911120638600823495.Spec : Prop :=
  ∀ n, P14911120638600823495.a n = A140812 n

end A140812

/-! ## A140812.P3688591402232726717

`A132084(n)+A051717(2*n+1)`
-/

namespace A140812.P3688591402232726717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132084 n + A051717 (2 * n + 1)

end

end A140812.P3688591402232726717

namespace A140812

/-- `A132084(n)+A051717(2*n+1)` -/
def P3688591402232726717.Spec : Prop :=
  ∀ n, P3688591402232726717.a n = A140812 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3688591402232726717.correct : P3688591402232726717.Spec := by
  sequence_tactic Tactics.offset_window_closers [A140812] [A140812.P3688591402232726717.a, A140812.P6882242940985377112.a] []

end A140812

/-!
# A140814: a(0)=3, a(n)=A002445(n) for n >= 1.

The programs for A140814, the canonical program `A140814.P18246206347557195138` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140814 has offset 0).

The definition of A140814 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A106458, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A140814.P18246206347557195138

`A106458(2*n)+A106458(2*n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A140814

/-- `A106458(2*n)+A106458(2*n+1)` -/
def P18246206347557195138.Spec : Prop :=
  ∀ n, P18246206347557195138.a n = A140814 n

theorem P18246206347557195138.correct : P18246206347557195138.Spec := by
  intro n
  simp only [A140814]

end A140814

/-! ## A140814.P12646631395954297392

`3*A277087(n)`
-/

namespace A140814.P12646631395954297392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A277087 n

end

end A140814.P12646631395954297392

namespace A140814

/-- `3*A277087(n)` -/
def P12646631395954297392.Spec : Prop :=
  ∀ n, P12646631395954297392.a n = A140814 n

end A140814

/-! ## A140814.P9551843723031217386

`lcm(3, A002445(n))`
-/

namespace A140814.P9551843723031217386
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (A002445 n)

end

end A140814.P9551843723031217386

namespace A140814

/-- `lcm(3, A002445(n))` -/
def P9551843723031217386.Spec : Prop :=
  ∀ n, (P9551843723031217386.a n : ℤ) = A140814 n

end A140814

/-! ## A140814.P7256385170917251510

`or(2, A027642(2*n))`
-/

namespace A140814.P7256385170917251510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A027642 (2 * n))

end

end A140814.P7256385170917251510

namespace A140814

/-- `or(2, A027642(2*n))` -/
def P7256385170917251510.Spec : Prop :=
  ∀ n, P7256385170917251510.a n = A140814 n

end A140814

/-! ## A140814.P1730480249067426048

`or(2, A106458(2*n))`
-/

namespace A140814.P1730480249067426048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A106458 (2 * n))

end

end A140814.P1730480249067426048

namespace A140814

/-- `or(2, A106458(2*n))` -/
def P1730480249067426048.Spec : Prop :=
  ∀ n, P1730480249067426048.a n = A140814 n

end A140814

/-! ## A140814.P16779623738489045642

`or(2, A141056(2*n))`
-/

namespace A140814.P16779623738489045642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A141056 (2 * n))

end

end A140814.P16779623738489045642

namespace A140814

/-- `or(2, A141056(2*n))` -/
def P16779623738489045642.Spec : Prop :=
  ∀ n, P16779623738489045642.a n = A140814 n

end A140814

/-! ## A140814.P2370455049669997726

`or(2, A176289(2*n))`
-/

namespace A140814.P2370455049669997726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A176289 (2 * n))

end

end A140814.P2370455049669997726

namespace A140814

/-- `or(2, A176289(2*n))` -/
def P2370455049669997726.Spec : Prop :=
  ∀ n, P2370455049669997726.a n = A140814 n

end A140814

/-! ## A140814.P13433082196420904602

`or(2, A176591(2*n))`
-/

namespace A140814.P13433082196420904602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A176591 (2 * n))

end

end A140814.P13433082196420904602

namespace A140814

/-- `or(2, A176591(2*n))` -/
def P13433082196420904602.Spec : Prop :=
  ∀ n, P13433082196420904602.a n = A140814 n

end A140814

/-! ## A140814.P11681868389817361996

`round(2/acot(A141459(2*n)))`
-/

namespace A140814.P11681868389817361996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / SequenceMachineLib.acot (A141459 (2 * n) : ℝ))

end

end A140814.P11681868389817361996

namespace A140814

/-- `round(2/acot(A141459(2*n)))` -/
def P11681868389817361996.Spec : Prop :=
  ∀ n, P11681868389817361996.a n = A140814 n

end A140814

/-! ## A140814.P2926247704108231294

`A051717(A004277(n)+1)`
-/

namespace A140814.P2926247704108231294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051717 (A004277 n + 1).toNat

end

end A140814.P2926247704108231294

namespace A140814

/-- `A051717(A004277(n)+1)` -/
def P2926247704108231294.Spec : Prop :=
  ∀ n, P2926247704108231294.a n = A140814 n

end A140814

/-! ## A140814.P10541323537201107646

`A002445(n)+A000038(n)`
-/

namespace A140814.P10541323537201107646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002445 n + A000038 n

end

end A140814.P10541323537201107646

namespace A140814

/-- `A002445(n)+A000038(n)` -/
def P10541323537201107646.Spec : Prop :=
  ∀ n, P10541323537201107646.a n = A140814 n

end A140814

/-! ## A140814.P7853848998191879293

`A040006(n)*A177735(n)`
-/

namespace A140814.P7853848998191879293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040006 n * A177735 n

end

end A140814.P7853848998191879293

namespace A140814

/-- `A040006(n)*A177735(n)` -/
def P7853848998191879293.Spec : Prop :=
  ∀ n, P7853848998191879293.a n = A140814 n

end A140814

/-! ## A140814.P2044953071236744552

`lcm(A040007(n), A277087(n))`
-/

namespace A140814.P2044953071236744552
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A040007 n) (A277087 n)

end

end A140814.P2044953071236744552

namespace A140814

/-- `lcm(A040007(n), A277087(n))` -/
def P2044953071236744552.Spec : Prop :=
  ∀ n, (P2044953071236744552.a n : ℤ) = A140814 n

end A140814

/-! ## A140814.P4695331307110847278

`max(A002445(n), A109007(n))`
-/

namespace A140814.P4695331307110847278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A002445 n) (A109007 n)

end

end A140814.P4695331307110847278

namespace A140814

/-- `max(A002445(n), A109007(n))` -/
def P4695331307110847278.Spec : Prop :=
  ∀ n, P4695331307110847278.a n = A140814 n

end A140814

/-! ## A140814.P11029092123319162885

`A027642(2*n)+A000038(n)`
-/

namespace A140814.P11029092123319162885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027642 (2 * n) + A000038 n

end

end A140814.P11029092123319162885

namespace A140814

/-- `A027642(2*n)+A000038(n)` -/
def P11029092123319162885.Spec : Prop :=
  ∀ n, P11029092123319162885.a n = A140814 n

end A140814

/-! ## A140814.P6626396858863510532

`A051717(2*n+1)+A000007(n)`
-/

namespace A140814.P6626396858863510532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051717 (2 * n + 1) + A000007 n

end

end A140814.P6626396858863510532

namespace A140814

/-- `A051717(2*n+1)+A000007(n)` -/
def P6626396858863510532.Spec : Prop :=
  ∀ n, P6626396858863510532.a n = A140814 n

end A140814

/-! ## A140814.P1594361180142928519

`A106458(2*n+1)+A002445(n)`
-/

namespace A140814.P1594361180142928519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106458 (2 * n + 1) + A002445 n

end

end A140814.P1594361180142928519

namespace A140814

/-- `A106458(2*n+1)+A002445(n)` -/
def P1594361180142928519.Spec : Prop :=
  ∀ n, P1594361180142928519.a n = A140814 n

end A140814

/-! ## A140814.P6766310286444510912

`A106458(2*n+1)+A027642(2*n)`
-/

namespace A140814.P6766310286444510912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106458 (2 * n + 1) + A027642 (2 * n)

end

end A140814.P6766310286444510912

namespace A140814

/-- `A106458(2*n+1)+A027642(2*n)` -/
def P6766310286444510912.Spec : Prop :=
  ∀ n, P6766310286444510912.a n = A140814 n

end A140814

/-! ## A140814.P7718126097034756773

`or(2, A164020(2*n))`
-/

namespace A140814.P7718126097034756773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A164020 (2 * n))

end

end A140814.P7718126097034756773

namespace A140814

/-- `or(2, A164020(2*n))` -/
def P7718126097034756773.Spec : Prop :=
  ∀ n, P7718126097034756773.a n = A140814 n

end A140814

/-! ## A140814.P17591779898387978431

`lcm(A001897(n), A040006(n))`
-/

namespace A140814.P17591779898387978431
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001897 n) (A040006 n)

end

end A140814.P17591779898387978431

namespace A140814

/-- `lcm(A001897(n), A040006(n))` -/
def P17591779898387978431.Spec : Prop :=
  ∀ n, (P17591779898387978431.a n : ℤ) = A140814 n

end A140814

/-!
# A140816: A third of digital roots of Bernoulli number denominators.

The programs for A140816, the canonical program `A140816.P7336394330774029488` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140816 has offset 0).

The definition of A140816 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 660 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140816.P7336394330774029488

`A277087(n)%3`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A140816

/-- `A277087(n)%3` -/
def P7336394330774029488.Spec : Prop :=
  ∀ n, P7336394330774029488.a n = A140816 n

theorem P7336394330774029488.correct : P7336394330774029488.Spec := by
  intro n
  simp only [A140816]

end A140816

/-! ## A140816.P1062831807632048264

`dr(A140814(n))/3`
-/

namespace A140816.P1062831807632048264
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (A140814 n) : ℚ) / 3

end

end A140816.P1062831807632048264

namespace A140816

/-- `dr(A140814(n))/3` -/
def P1062831807632048264.Spec : Prop :=
  ∀ n, P1062831807632048264.a n = (A140816 n : ℚ)

end A140816

/-! ## A140816.P16643304278007335905

`gcd(2, dr(A002445(n)))`
-/

namespace A140816.P16643304278007335905
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (SequenceMachineLib.digitalRoot (A002445 n))

end

end A140816.P16643304278007335905

namespace A140816

/-- `gcd(2, dr(A002445(n)))` -/
def P16643304278007335905.Spec : Prop :=
  ∀ n, (P16643304278007335905.a n : ℤ) = A140816 n

end A140816

/-! ## A140816.P16127757720284215882

`A166306(n+1)%3`
-/

namespace A140816.P16127757720284215882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A166306 (n + 1)) 3

end

end A140816.P16127757720284215882

namespace A140816

/-- `A166306(n+1)%3` -/
def P16127757720284215882.Spec : Prop :=
  ∀ n, P16127757720284215882.a n = A140816 n

end A140816

/-! ## A140816.P472120209575704147

`gcd(4, dr(A027642(2*n)))`
-/

namespace A140816.P472120209575704147
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 4 (SequenceMachineLib.digitalRoot (A027642 (2 * n)))

end

end A140816.P472120209575704147

namespace A140816

/-- `gcd(4, dr(A027642(2*n)))` -/
def P472120209575704147.Spec : Prop :=
  ∀ n, (P472120209575704147.a n : ℤ) = A140816 n

end A140816

/-! ## A140816.P10266826931653453760

`A027761(or(n, round(acot(n))))%3`
-/

namespace A140816.P10266826931653453760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027761 (Int.lor (n : ℤ) (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ)))).toNat) 3

end

end A140816.P10266826931653453760

namespace A140816

/-- `A027761(or(n, round(acot(n))))%3` -/
def P10266826931653453760.Spec : Prop :=
  ∀ n, P10266826931653453760.a n = A140816 n

end A140816

/-! ## A140816.P1138946855410963389

`A027759(A004277(n))%3`
-/

namespace A140816.P1138946855410963389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027759 (A004277 n).toNat) 3

end

end A140816.P1138946855410963389

namespace A140816

/-- `A027759(A004277(n))%3` -/
def P1138946855410963389.Spec : Prop :=
  ∀ n, P1138946855410963389.a n = A140816 n

end A140816

/-! ## A140816.P6362582846897772895

`A060236(∑{digits}[A002445(n), #])`
-/

namespace A140816.P6362582846897772895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002445 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060236 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A140816.P6362582846897772895

namespace A140816

/-- `A060236(∑{digits}[A002445(n), #])` -/
def P6362582846897772895.Spec : Prop :=
  ∀ n, P6362582846897772895.a n = A140816 n

end A140816

/-! ## A140816.P6577041129522803300

`A027759(Δ[A010000(n)]-1)%3`
-/

namespace A140816.P6577041129522803300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027759 (f1 (n + 1) - f1 n - 1).toNat) 3

end

end A140816.P6577041129522803300

namespace A140816

/-- `A027759(Δ[A010000(n)]-1)%3` -/
def P6577041129522803300.Spec : Prop :=
  ∀ n, P6577041129522803300.a n = A140816 n

end A140816

/-! ## A140816.P15869132989291324383

`round(log(dr(A006954(n+1))))`
-/

namespace A140816.P15869132989291324383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (SequenceMachineLib.digitalRoot (A006954 (n + 1)) : ℝ))

end

end A140816.P15869132989291324383

namespace A140816

/-- `round(log(dr(A006954(n+1))))` -/
def P15869132989291324383.Spec : Prop :=
  ∀ n, P15869132989291324383.a n = A140816 n

end A140816

/-! ## A140816.P15928208612308335501

`A040001(A090629(n)+n)`
-/

namespace A140816.P15928208612308335501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A090629 n + (n : ℤ)).toNat

end

end A140816.P15928208612308335501

namespace A140816

/-- `A040001(A090629(n)+n)` -/
def P15928208612308335501.Spec : Prop :=
  ∀ n, P15928208612308335501.a n = A140816 n

end A140816

/-! ## A140816.P14264939256853589178

`xor(A010674(n), A090629(n))`
-/

namespace A140816.P14264939256853589178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010674 n) (A090629 n)

end

end A140816.P14264939256853589178

namespace A140816

/-- `xor(A010674(n), A090629(n))` -/
def P14264939256853589178.Spec : Prop :=
  ∀ n, P14264939256853589178.a n = A140816 n

end A140816

/-! ## A140816.P12182377061793769329

`A285068(2*n)%3`
-/

namespace A140816.P12182377061793769329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A285068 (2 * n)) 3

end

end A140816.P12182377061793769329

namespace A140816

/-- `A285068(2*n)%3` -/
def P12182377061793769329.Spec : Prop :=
  ∀ n, P12182377061793769329.a n = A140816 n

end A140816

/-!
# A140817: Primes congruent to 103 or 107 mod 210.

The programs for A140817, there is no canonical definition to state claims against.
-/

/-! ## A140817.P16942189374026380773

`∩[A140533(n+1), A315671(n)+2]`
-/

namespace A140817.P16942189374026380773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315671 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140817.P16942189374026380773

/-! ## A140817.P12159289582516472881

`∩[A140533(n+1), A313100(n)]`
-/

namespace A140817.P12159289582516472881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A313100 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140817.P12159289582516472881

/-! ## A140817.P7256677760679753364

`∩[A140533(n+1), A313201(n)]`
-/

namespace A140817.P7256677760679753364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A313201 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140817.P7256677760679753364

/-! ## A140817.P8652677933557460983

`∩[A140533(n+1), A311440(n)+2]`
-/

namespace A140817.P8652677933557460983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311440 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140817.P8652677933557460983

/-!
# A140818: Coefficients of Hodge diamond binomial 'X' matrices as polynomials: matrix example; M={{1,0,1}. {0,2,0], {1,0,1}: M(d, x, y)= Sum[Sum[If[n == m, Binomial[d - 1, m - 1], If[n == d - m + 1, Binomial[d - 1, n - 1], 0]]*x^(n - 1)*y^(m - 1), {n, 1, d}], {m, 1, d}] .

The programs for A140818, there is no canonical definition to state claims against.
-/

/-! ## A140818.P15599425686804449984

`A007318(n)*A324534(2*n+1)`
-/

namespace A140818.P15599425686804449984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A324534 (2 * n + 1)

end

end A140818.P15599425686804449984

/-!
# A140819: Triangle read by rows: T(n, m) = m if 2*m = n, otherwise 2*gcd(n, m).

The programs for A140819, there is no canonical definition to state claims against.
-/

/-! ## A140819.P9152892151352474297

`(2-char[∑[4*n]])*A109004(n)`
-/

namespace A140819.P9152892151352474297
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * A109004 n

end

end A140819.P9152892151352474297

/-! ## A140819.P3001538368592047193

`A109004(n)*A140685(n+1)`
-/

namespace A140819.P3001538368592047193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109004 n * A140685 (n + 1)

end

end A140819.P3001538368592047193

/-! ## A140819.P11368257329028557474

`A140685(1+n)*A159335(n)`
-/

namespace A140819.P11368257329028557474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140685 (1 + n) * A159335 n

end

end A140819.P11368257329028557474

/-! ## A140819.P4862598090450295464

`gcd(A109042(n), A114327(n))*A140685(n+1)`
-/

namespace A140819.P4862598090450295464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A109042 n) (A114327 n) : ℤ) * A140685 (n + 1)

end

end A140819.P4862598090450295464

/-! ## A140819.P10374084216992226530

`gcd(A002024(n+1)-1, A057554(2*n+1))*A140685(n+1)`
-/

namespace A140819.P10374084216992226530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A002024 (n + 1) - 1) (A057554 (2 * n + 1)) : ℤ) * A140685 (n + 1)

end

end A140819.P10374084216992226530

/-!
# A140820: Triangle read by rows: T(n,k) = 1 if and only if the Gray codes for n and k have no bits in common.

The programs for A140820, there is no canonical definition to state claims against.
-/

/-! ## A140820.P9834089914354521567

`A000007(A341840(A245300(n)))`
-/

namespace A140820.P9834089914354521567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A341840 (A245300 n).toNat).toNat

end

end A140820.P9834089914354521567

/-! ## A140820.P7757600947305914959

`A130706(2*A341840(A245300(n)))`
-/

namespace A140820.P7757600947305914959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 (2 * A341840 (A245300 n).toNat).toNat

end

end A140820.P7757600947305914959

/-! ## A140820.P7952953017009024419

`A000038(n)^A341840(A245300(n))`
-/

namespace A140820.P7952953017009024419
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000038 n : ℚ) ^ (A341840 (A245300 n).toNat : ℤ)

end

end A140820.P7952953017009024419

/-! ## A140820.P15732594546025293299

`A130706(n)^A341840(A245300(n))`
-/

namespace A140820.P15732594546025293299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130706 n : ℚ) ^ (A341840 (A245300 n).toNat : ℤ)

end

end A140820.P15732594546025293299

/-! ## A140820.P14046186717506442494

`A143433(n)^A341840(A245300(n))`
-/

namespace A140820.P14046186717506442494
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143433 n : ℚ) ^ (A341840 (A245300 n).toNat : ℤ)

end

end A140820.P14046186717506442494

/-! ## A140820.P750339686142943384

`∏{d}[A341840(A245300(n)), A001222(#)]`
-/

namespace A140820.P750339686142943384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341840 (A245300 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A001222 d

end

end A140820.P750339686142943384

/-! ## A140820.P6104864848802685261

`∏{d}[A341840(A245300(n)), A341840(#)]`
-/

namespace A140820.P6104864848802685261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341840 (A245300 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A341840 d

end

end A140820.P6104864848802685261

/-! ## A140820.P11303528502079755988

`A131218(A245300(n))`
-/

namespace A140820.P11303528502079755988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131218 (A245300 n).toNat

end

end A140820.P11303528502079755988

/-!
# A140821: Coefficients of Hodge diamond GCD binomial product 'X' matrices as polynomials: matrix example; M={{2,0,2}. {0,2,0], {2,0,2}: M(d, x, y)= Sum[Sum[If[n == m, GCD[d - 1, m - 1], If[n == d - m + 1, GCD[d - 1, n - 1], 0]]*x^(n - 1)*y^(m - 1), {n, 1, d}], {m, 1, d}] .

The programs for A140821, there is no canonical definition to state claims against.
-/

/-! ## A140821.P2155268397151962327

`A007318(n+1)*A140819(n+1)`
-/

namespace A140821.P2155268397151962327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (n + 1) * A140819 (n + 1)

end

end A140821.P2155268397151962327

/-!
# A140822: Triangle T(n,m) = binomial(n,gcd(n,m)) read by rows, 0<=m<=n.

The programs for A140822, the canonical program `A140822.P16397713061608607614` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140822 has offset 0).

The definition of A140822 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n), gcd(row(n), col(n)))` (program `A140822.P16397713061608607614`, by `A140822.P16397713061608607614.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140822.P16397713061608607614

`C(row(n), gcd(row(n), col(n)))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140822

/-- `C(row(n), gcd(row(n), col(n)))` -/
def P16397713061608607614.Spec : Prop :=
  ∀ n, (P16397713061608607614.a n : ℤ) = A140822 n

theorem P16397713061608607614.correct : P16397713061608607614.Spec := by
  intro n
  simp only [A140822]

end A140822

/-! ## A140822.P7763366544297314668

`C(∑[char[∑[n+1]]], gcd(C(∑[char[∑[n]]], 2)+n, ∑[char[∑[n+1]]]))`
-/

namespace A140822.P7763366544297314668
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f5 j = n then 1 else 0

def f9 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f8 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f9 j

open Classical in
def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f8 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) (Nat.gcd (Nat.choose (∑ j ∈ Finset.range (n + 1), f4 j) 2 + n) (∑ j ∈ Finset.range (n + 1), f7 j))

end

end A140822.P7763366544297314668

namespace A140822

/-- `C(∑[char[∑[n+1]]], gcd(C(∑[char[∑[n]]], 2)+n, ∑[char[∑[n+1]]]))` -/
def P7763366544297314668.Spec : Prop :=
  ∀ n, (P7763366544297314668.a n : ℤ) = A140822 n

end A140822

/-! ## A140822.P16916436522781379088

`C(row(n), A109004(n))`
-/

namespace A140822.P16916436522781379088
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n) (A109004 n).toNat

end

end A140822.P16916436522781379088

namespace A140822

/-- `C(row(n), A109004(n))` -/
def P16916436522781379088.Spec : Prop :=
  ∀ n, (P16916436522781379088.a n : ℤ) = A140822 n

end A140822

/-! ## A140822.P2411304140085022576

`C(row(n), A281726(n+1)-1)`
-/

namespace A140822.P2411304140085022576
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n) (A281726 (n + 1) - 1).toNat

end

end A140822.P2411304140085022576

namespace A140822

/-- `C(row(n), A281726(n+1)-1)` -/
def P2411304140085022576.Spec : Prop :=
  ∀ n, (P2411304140085022576.a n : ℤ) = A140822 n

end A140822

/-! ## A140822.P3522310032051544882

`C(A003056(n), A109004(n))`
-/

namespace A140822.P3522310032051544882
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A003056 n).toNat (A109004 n).toNat

end

end A140822.P3522310032051544882

namespace A140822

/-- `C(A003056(n), A109004(n))` -/
def P3522310032051544882.Spec : Prop :=
  ∀ n, (P3522310032051544882.a n : ℤ) = A140822 n

end A140822

/-! ## A140822.P16643342834966947300

`C(A003056(n), A281726(n+1)-1)`
-/

namespace A140822.P16643342834966947300
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A003056 n).toNat (A281726 (n + 1) - 1).toNat

end

end A140822.P16643342834966947300

namespace A140822

/-- `C(A003056(n), A281726(n+1)-1)` -/
def P16643342834966947300.Spec : Prop :=
  ∀ n, (P16643342834966947300.a n : ℤ) = A140822 n

end A140822

/-! ## A140822.P10624543848696972005

`A007318(A109004(n)+A057944(n))`
-/

namespace A140822.P10624543848696972005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A109004 n + A057944 n).toNat

end

end A140822.P10624543848696972005

namespace A140822

/-- `A007318(A109004(n)+A057944(n))` -/
def P10624543848696972005.Spec : Prop :=
  ∀ n, P10624543848696972005.a n = A140822 n

end A140822

/-! ## A140822.P3656379322195483203

`A135227(A109004(n)+A057944(n))`
-/

namespace A140822.P3656379322195483203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 (A109004 n + A057944 n).toNat

end

end A140822.P3656379322195483203

namespace A140822

/-- `A135227(A109004(n)+A057944(n))` -/
def P3656379322195483203.Spec : Prop :=
  ∀ n, P3656379322195483203.a n = A140822 n

end A140822

/-!
# A140823: Integers that are not perfect fourth powers.

The programs for A140823, there is no canonical definition to state claims against.
-/

/-! ## A140823.P4925891019033961093

`comp[n^4]`
-/

namespace A140823.P4925891019033961093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A140823.P4925891019033961093

/-!
# A140824: Expansion of (x-x^3)/(1-3*x+2*x^2-3*x^3+x^4).

The programs for A140824, the canonical program `A140824.P7895021052386050256` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140824 has offset 0).

The definition of A140824 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x-x^3)/(1-3x+2x^2-3x^3+x^4))` (program `A140824.P7895021052386050256`, by `A140824.P7895021052386050256.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140824.P7895021052386050256

`ogf((x-x^3)/(1-3x+2x^2-3x^3+x^4))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140824

/-- `ogf((x-x^3)/(1-3x+2x^2-3x^3+x^4))` -/
def P7895021052386050256.Spec : Prop :=
  ∀ n, P7895021052386050256.a n = A140824 n

theorem P7895021052386050256.correct : P7895021052386050256.Spec := by
  intro n
  simp only [A140824]

end A140824

/-! ## A140824.P610267472179100939

`A005248(n-1)-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A140824.P610267472179100939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A005248 (n - 1) - a (n - 2)

end

end A140824.P610267472179100939

namespace A140824

/-- `A005248(n-1)-a(n-2)` -/
def P610267472179100939.Spec : Prop :=
  ∀ n, P610267472179100939.a n = A140824 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P610267472179100939.correct : P610267472179100939.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140824] [A140824.P610267472179100939.a, A140824.P7895021052386050256.a] [A005248, A005248.P3255906601217542815.a, A000032, A000032.P8352177345629330861.a]

end A140824

/-! ## A140824.P11047001455363878778

`A000032(2*(n-1))-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A140824.P11047001455363878778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A000032 (2 * ((n : ℤ) - 1)).toNat - a (n - 2)

end

end A140824.P11047001455363878778

namespace A140824

/-- `A000032(2*(n-1))-a(n-2)` -/
def P11047001455363878778.Spec : Prop :=
  ∀ n, P11047001455363878778.a n = A140824 n

end A140824

/-! ## A140824.P12132880971185252035

`A099483(n)-A099483(floor(n-atan(n)))`
-/

namespace A140824.P12132880971185252035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099483 n - A099483 ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat

end

end A140824.P12132880971185252035

namespace A140824

/-- `A099483(n)-A099483(floor(n-atan(n)))` -/
def P12132880971185252035.Spec : Prop :=
  ∀ n, P12132880971185252035.a n = A140824 n

end A140824

/-! ## A140824.P1397090907690713801

`A099483(n)-A099483(A289207(n))`
-/

namespace A140824.P1397090907690713801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099483 n - A099483 (A289207 n).toNat

end

end A140824.P1397090907690713801

namespace A140824

/-- `A099483(n)-A099483(A289207(n))` -/
def P1397090907690713801.Spec : Prop :=
  ∀ n, P1397090907690713801.a n = A140824 n

end A140824

/-! ## A140824.P15866467210825691232

`A099483(n)+A099483(n)-A001906(n)`
-/

namespace A140824.P15866467210825691232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099483 n + (A099483 n - A001906 n)

end

end A140824.P15866467210825691232

namespace A140824

/-- `A099483(n)+A099483(n)-A001906(n)` -/
def P15866467210825691232.Spec : Prop :=
  ∀ n, P15866467210825691232.a n = A140824 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15866467210825691232.correct : P15866467210825691232.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140824, Nat.add_sub_cancel, A140824.P15866467210825691232.a, A140824.P7895021052386050256.a, A001906, A001906.P15149022156944616941.a, A099483, A099483.P11366082103204614783.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 0, -1] [1, -3, 2, -3, 1] [1] [1, -3, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1] [1, -3, 2, -3, 1] [1] [1, -3, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A140824

/-! ## A140824.P14154402088333688001

`record[A293544(A065190(n+1))+A293544(n)]`
-/

namespace A140824.P14154402088333688001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293544 (A065190 (n + 1)).toNat + A293544 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140824.P14154402088333688001

namespace A140824

/-- `record[A293544(A065190(n+1))+A293544(n)]` -/
def P14154402088333688001.Spec : Prop :=
  ∀ n, P14154402088333688001.a n = A140824 n

end A140824

/-! ## A140824.P12914740104679169812

`Δ[A000032(n-3+n)-a(n-2)]` with `a(0)=0, a(1)=0`
-/

namespace A140824.P12914740104679169812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  A000032 ((n : ℤ) - 3 + (n : ℤ)).toNat - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140824.P12914740104679169812

namespace A140824

/-- `Δ[A000032(n-3+n)-a(n-2)]` -/
def P12914740104679169812.Spec : Prop :=
  ∀ n, P12914740104679169812.a n = A140824 n

end A140824

/-! ## A140824.P12948663298527172549

`A122367(n)-A099484(n)`
-/

namespace A140824.P12948663298527172549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122367 n - A099484 n

end

end A140824.P12948663298527172549

namespace A140824

/-- `A122367(n)-A099484(n)` -/
def P12948663298527172549.Spec : Prop :=
  ∀ n, P12948663298527172549.a n = A140824 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12948663298527172549.correct : P12948663298527172549.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140824, Nat.add_sub_cancel, A140824.P12948663298527172549.a, A140824.P7895021052386050256.a, A099484, A099484.P6414917837973858836.a, A122367, A122367.P7867433205098725434.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 0, -1] [1, -3, 2, -3, 1] [1] [1, -3, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2, 1] [1, -3, 2, -3, 1] [1] [1, -3, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A140824

/-! ## A140824.P14409279609076925529

`Δ[A001906(n)]-A099484(n)`
-/

namespace A140824.P14409279609076925529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A099484 n

end

end A140824.P14409279609076925529

namespace A140824

/-- `Δ[A001906(n)]-A099484(n)` -/
def P14409279609076925529.Spec : Prop :=
  ∀ n, P14409279609076925529.a n = A140824 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14409279609076925529.correct : P14409279609076925529.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140824, Nat.add_sub_cancel, A140824.P14409279609076925529.f1, A140824.P14409279609076925529.a, A140824.P7895021052386050256.a, A001906, A001906.P15149022156944616941.a, A099484, A099484.P6414917837973858836.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 0, -1] [1, -3, 2, -3, 1] [1] [1, -3, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2, 1] [1, -3, 2, -3, 1] [1] [1, -3, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A140824

/-! ## A140824.P3309225389973639608

`A001519(n+1)-A099484(n)`
-/

namespace A140824.P3309225389973639608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 (n + 1) - A099484 n

end

end A140824.P3309225389973639608

namespace A140824

/-- `A001519(n+1)-A099484(n)` -/
def P3309225389973639608.Spec : Prop :=
  ∀ n, P3309225389973639608.a n = A140824 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3309225389973639608.correct : P3309225389973639608.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140824, Nat.add_sub_cancel, A140824.P3309225389973639608.a, A140824.P7895021052386050256.a, A001519, A001519.P3024448327137573148.a, A099484, A099484.P6414917837973858836.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 0, -1] [1, -3, 2, -3, 1] [1] [1, -3, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2, 1] [1, -3, 2, -3, 1] [1] [1, -3, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A140824

/-! ## A140824.P8642523178218365017

`2*A099483(n)-A001906(n)`
-/

namespace A140824.P8642523178218365017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A099483 n - A001906 n

end

end A140824.P8642523178218365017

namespace A140824

/-- `2*A099483(n)-A001906(n)` -/
def P8642523178218365017.Spec : Prop :=
  ∀ n, P8642523178218365017.a n = A140824 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8642523178218365017.correct : P8642523178218365017.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140824, Nat.add_sub_cancel, A140824.P8642523178218365017.a, A140824.P7895021052386050256.a, A001906, A001906.P15149022156944616941.a, A099483, A099483.P11366082103204614783.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 0, -1] [1, -3, 2, -3, 1] [1] [1, -3, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1] [1, -3, 2, -3, 1] [1] [1, -3, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A140824

/-! ## A140824.P3688803294866065461

`A000045(2*n+1)-A099484(n)`
-/

namespace A140824.P3688803294866065461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n + 1) - A099484 n

end

end A140824.P3688803294866065461

namespace A140824

/-- `A000045(2*n+1)-A099484(n)` -/
def P3688803294866065461.Spec : Prop :=
  ∀ n, P3688803294866065461.a n = A140824 n

end A140824

/-! ## A140824.P10642421088113963416

`A099485(n)-(A056594(n)+A001906(n))`
-/

namespace A140824.P10642421088113963416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099485 n - (A056594 n + A001906 n)

end

end A140824.P10642421088113963416

namespace A140824

/-- `A099485(n)-(A056594(n)+A001906(n))` -/
def P10642421088113963416.Spec : Prop :=
  ∀ n, P10642421088113963416.a n = A140824 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10642421088113963416.correct : P10642421088113963416.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140824, Nat.add_sub_cancel, A140824.P10642421088113963416.a, A140824.P7895021052386050256.a, A001906, A001906.P15149022156944616941.a, A056594, A056594.P16236062631889685808.a, A099485, A099485.P13100285222294234245.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 0, -1] [1, -3, 2, -3, 1] [1, 0, 0, 0, -1] [1, -3, 2, -3, 0, 3, -2, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -1, 1] [1, -3, 2, -3, 1] [1, 0, 0, 0, -1] [1, -3, 2, -3, 0, 3, -2, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A140824

/-! ## A140824.P474673481052163882

`A001906(n+1)-(A099484(n)+A001906(n))`
-/

namespace A140824.P474673481052163882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) - (A099484 n + A001906 n)

end

end A140824.P474673481052163882

namespace A140824

/-- `A001906(n+1)-(A099484(n)+A001906(n))` -/
def P474673481052163882.Spec : Prop :=
  ∀ n, P474673481052163882.a n = A140824 n

/-- Found by the tactic `common_recurrence`. -/
theorem P474673481052163882.correct : P474673481052163882.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140824, Nat.add_sub_cancel, A140824.P474673481052163882.a, A140824.P7895021052386050256.a, A001906, A001906.P15149022156944616941.a, A099484, A099484.P6414917837973858836.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 0, -1] [1, -3, 2, -3, 1] [1] [1, -3, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2, 1] [1, -3, 2, -3, 1] [1] [1, -3, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A140824

/-! ## A140824.P14230109754436760717

`A048575(n)%A099485(n)`
-/

namespace A140824.P14230109754436760717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048575 n) (A099485 n)

end

end A140824.P14230109754436760717

namespace A140824

/-- `A048575(n)%A099485(n)` -/
def P14230109754436760717.Spec : Prop :=
  ∀ n, P14230109754436760717.a n = A140824 n

end A140824

/-!
# A140826: Arithmetic nondivisor means.

The programs for A140826, the canonical program `A140826.P13460497171487579116` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140826 has offset 1).

The definition of A140826 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1234 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140826.P13460497171487579116

`lt[A231167(n+3), 1]+3`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A140826

/-- `lt[A231167(n+3), 1]+3` -/
def P13460497171487579116.Spec : Prop :=
  ∀ n, (P13460497171487579116.a n : ℤ) = A140826 (n + 1)

theorem P13460497171487579116.correct : P13460497171487579116.Spec := by
  intro n
  simp only [A140826, Nat.add_sub_cancel]

end A140826

/-! ## A140826.P17538257410214952589

`eq[C(4, n+2), A231167(A130716(n)+n)]`
-/

namespace A140826.P17538257410214952589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 4 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231167 (A130716 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A140826.P17538257410214952589

namespace A140826

/-- `eq[C(4, n+2), A231167(A130716(n)+n)]` -/
def P17538257410214952589.Spec : Prop :=
  ∀ n, (P17538257410214952589.a n : ℤ) = A140826 (n + 1)

end A140826

/-! ## A140826.P12824882067564494219

`eq[A130716(n), A231167(A028310(n))]`
-/

namespace A140826.P12824882067564494219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130716 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231167 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A140826.P12824882067564494219

namespace A140826

/-- `eq[A130716(n), A231167(A028310(n))]` -/
def P12824882067564494219.Spec : Prop :=
  ∀ n, (P12824882067564494219.a n : ℤ) = A140826 (n + 1)

end A140826

/-! ## A140826.P8672968236549873759

`eq[A130716(n), A231167(A130716(n)+n)]`
-/

namespace A140826.P8672968236549873759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130716 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231167 (A130716 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A140826.P8672968236549873759

namespace A140826

/-- `eq[A130716(n), A231167(A130716(n)+n)]` -/
def P8672968236549873759.Spec : Prop :=
  ∀ n, (P8672968236549873759.a n : ℤ) = A140826 (n + 1)

end A140826

/-! ## A140826.P15123480287994198768

`eq[A331998(A331991(n+1)), A332029(n+1)]`
-/

namespace A140826.P15123480287994198768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331998 (A331991 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332029 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A140826.P15123480287994198768

namespace A140826

/-- `eq[A331998(A331991(n+1)), A332029(n+1)]` -/
def P15123480287994198768.Spec : Prop :=
  ∀ n, (P15123480287994198768.a n : ℤ) = A140826 (n + 1)

end A140826

/-!
# A140827: Interleave denominators and numerators of convergents to sqrt(3).

The programs for A140827, the canonical program `A140827.P16115100538548681983` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140827 has offset 0).

The definition of A140827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140827.P16531411846915930673

`ogf((1+x+2x^2-x^3-x^5)/(1-4x^3+x^6))`
-/

namespace A140827.P16531411846915930673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, -1, 0, -1] [1, 0, 0, -4, 0, 0, 1] n

end

end A140827.P16531411846915930673

namespace A140827

/-- `ogf((1+x+2x^2-x^3-x^5)/(1-4x^3+x^6))` -/
def P16531411846915930673.Spec : Prop :=
  ∀ n, P16531411846915930673.a n = A140827 n

/-- Found by the tactic `generating_function`. -/
theorem P16531411846915930673.correct : P16531411846915930673.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140827, Nat.add_sub_cancel, A140827.P16531411846915930673.a, A140827.P16115100538548681983.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A140827

/-! ## A140827.P16115100538548681983

`4*a(n-3)-a(n-6)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=4, a(5)=7`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140827

/-- `4*a(n-3)-a(n-6)` -/
def P16115100538548681983.Spec : Prop :=
  ∀ n, P16115100538548681983.a n = A140827 n

theorem P16115100538548681983.correct : P16115100538548681983.Spec := by
  intro n
  simp only [A140827]

end A140827

/-! ## A140827.P3531147592124242884

`A254308(n)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A140827.P3531147592124242884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A254308 n + a (n - 3)

end

end A140827.P3531147592124242884

namespace A140827

/-- `A254308(n)+a(n-3)` -/
def P3531147592124242884.Spec : Prop :=
  ∀ n, P3531147592124242884.a n = A140827 n

end A140827

/-! ## A140827.P6793240803047917892

`∑[A002530(A004523(n))]+1`
-/

namespace A140827.P6793240803047917892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002530 (A004523 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A140827.P6793240803047917892

namespace A140827

/-- `∑[A002530(A004523(n))]+1` -/
def P6793240803047917892.Spec : Prop :=
  ∀ n, P6793240803047917892.a n = A140827 n

end A140827

/-! ## A140827.P12918235856419972262

`∑[A002530(A123108(A004773(n)))]`
-/

namespace A140827.P12918235856419972262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002530 (A123108 (A004773 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140827.P12918235856419972262

namespace A140827

/-- `∑[A002530(A123108(A004773(n)))]` -/
def P12918235856419972262.Spec : Prop :=
  ∀ n, P12918235856419972262.a n = A140827 n

end A140827

/-! ## A140827.P12012042150725899471

`A143642(n+1)-A254308(n)`
-/

namespace A140827.P12012042150725899471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143642 (n + 1) - A254308 n

end

end A140827.P12012042150725899471

namespace A140827

/-- `A143642(n+1)-A254308(n)` -/
def P12012042150725899471.Spec : Prop :=
  ∀ n, P12012042150725899471.a n = A140827 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12012042150725899471.correct : P12012042150725899471.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140827] [A140827.P12012042150725899471.a, A140827.P16115100538548681983.a] [A143642, A143642.P14548711916889783629.a, A254308, A254308.P9126393352506779727.a]

end A140827

/-! ## A140827.P305461970793360327

`(A254308(n+3)-A254308(n))/2`
-/

namespace A140827.P305461970793360327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A254308 (n + 3) - A254308 n : ℚ) / 2

end

end A140827.P305461970793360327

namespace A140827

/-- `(A254308(n+3)-A254308(n))/2` -/
def P305461970793360327.Spec : Prop :=
  ∀ n, P305461970793360327.a n = (A140827 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P305461970793360327.correct : P305461970793360327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140827] [A140827.P305461970793360327.a, A140827.P16115100538548681983.a] [A254308, A254308.P9126393352506779727.a]

end A140827

/-!
# A140828: a(0)=1, a(n) = ceiling(prime(n)/a(n-1)), where prime(n) is the n-th prime.

The programs for A140828, the canonical program `A140828.P8834970046235719719` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140828 has offset 0).

The definition of A140828 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(A000040(n)/a(n-1))` (program `A140828.P8834970046235719719`, by `A140828.P8834970046235719719.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140828.P8834970046235719719

`ceil(A000040(n)/a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140828

/-- `ceil(A000040(n)/a(n-1))` -/
def P8834970046235719719.Spec : Prop :=
  ∀ n, P8834970046235719719.a n = A140828 n

theorem P8834970046235719719.correct : P8834970046235719719.Spec := by
  intro n
  simp only [A140828]

end A140828

/-! ## A140828.P2716257700727819037

`floor(A006005(n)/a(n-1))+1` with `a(0)=1`
-/

namespace A140828.P2716257700727819037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(A006005 n : ℚ) / (a (n - 1) : ℚ)⌋ + 1

end

end A140828.P2716257700727819037

namespace A140828

/-- `floor(A006005(n)/a(n-1))+1` -/
def P2716257700727819037.Spec : Prop :=
  ∀ n, P2716257700727819037.a n = A140828 n

end A140828

/-! ## A140828.P9992671381719761600

`ceil(A008578(n+1)/a(n-1))` with `a(0)=1`
-/

namespace A140828.P9992671381719761600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(A008578 (n + 1) : ℚ) / (a (n - 1) : ℚ)⌉

end

end A140828.P9992671381719761600

namespace A140828

/-- `ceil(A008578(n+1)/a(n-1))` -/
def P9992671381719761600.Spec : Prop :=
  ∀ n, P9992671381719761600.a n = A140828 n

end A140828

/-! ## A140828.P11393674456732129055

`ceil(A182986(n+1)/a(n-1))` with `a(0)=1`
-/

namespace A140828.P11393674456732129055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(A182986 (n + 1) : ℚ) / (a (n - 1) : ℚ)⌉

end

end A140828.P11393674456732129055

namespace A140828

/-- `ceil(A182986(n+1)/a(n-1))` -/
def P11393674456732129055.Spec : Prop :=
  ∀ n, P11393674456732129055.a n = A140828 n

end A140828

/-! ## A140828.P10734803145938423220

`ceil(record[A006530(n+1)]/a(n-1))` with `a(0)=1`
-/

namespace A140828.P10734803145938423220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (a (n - 1) : ℚ)⌉

end

end A140828.P10734803145938423220

namespace A140828

/-- `ceil(record[A006530(n+1)]/a(n-1))` -/
def P10734803145938423220.Spec : Prop :=
  ∀ n, P10734803145938423220.a n = A140828 n

end A140828

/-! ## A140828.P11954250362747455983

`ceil(record[A020639(n+1)]/a(n-1))` with `a(0)=1`
-/

namespace A140828.P11954250362747455983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (a (n - 1) : ℚ)⌉

end

end A140828.P11954250362747455983

namespace A140828

/-- `ceil(record[A020639(n+1)]/a(n-1))` -/
def P11954250362747455983.Spec : Prop :=
  ∀ n, P11954250362747455983.a n = A140828 n

end A140828

/-! ## A140828.P3802746767485949306

`ceil(record[A014963(n+1)]/a(n-1))` with `a(0)=1`
-/

namespace A140828.P3802746767485949306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (a (n - 1) : ℚ)⌉

end

end A140828.P3802746767485949306

namespace A140828

/-- `ceil(record[A014963(n+1)]/a(n-1))` -/
def P3802746767485949306.Spec : Prop :=
  ∀ n, P3802746767485949306.a n = A140828 n

end A140828

/-!
# A140829: a(0)=1; for n >= 1, a(n) = ceiling(Fibonacci(n)/a(n-1)).

The programs for A140829, the canonical program `A140829.P2084015691113344649` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140829 has offset 0).

The definition of A140829 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(A000045(n)/a(n-1))` (program `A140829.P2084015691113344649`, by `A140829.P2084015691113344649.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140829.P2084015691113344649

`ceil(A000045(n)/a(n-1))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140829

/-- `ceil(A000045(n)/a(n-1))` -/
def P2084015691113344649.Spec : Prop :=
  ∀ n, P2084015691113344649.a n = A140829 n

theorem P2084015691113344649.correct : P2084015691113344649.Spec := by
  intro n
  simp only [A140829]

end A140829

/-! ## A140829.P6829236462294144814

`ogf((1+2x+x^2+x^3+x^4-x^9-x^10-x^12)/(1+x-x^2-x^3-x^4-x^5))`
-/

namespace A140829.P6829236462294144814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1, 1, 1, 0, 0, 0, 0, -1, -1, 0, -1] [1, 1, -1, -1, -1, -1] n

end

end A140829.P6829236462294144814

namespace A140829

/-- `ogf((1+2x+x^2+x^3+x^4-x^9-x^10-x^12)/(1+x-x^2-x^3-x^4-x^5))` -/
def P6829236462294144814.Spec : Prop :=
  ∀ n, P6829236462294144814.a n = A140829 n

end A140829

/-! ## A140829.P861908856079712292

`floor(A000071(n)/a(n-1))+1` with `a(0)=1`
-/

namespace A140829.P861908856079712292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(A000071 n : ℚ) / (a (n - 1) : ℚ)⌋ + 1

end

end A140829.P861908856079712292

namespace A140829

/-- `floor(A000071(n)/a(n-1))+1` -/
def P861908856079712292.Spec : Prop :=
  ∀ n, P861908856079712292.a n = A140829 n

end A140829

/-! ## A140829.P17872685906564043947

`ceil(A212804(n+1)/a(n-1))` with `a(0)=1`
-/

namespace A140829.P17872685906564043947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(A212804 (n + 1) : ℚ) / (a (n - 1) : ℚ)⌉

end

end A140829.P17872685906564043947

namespace A140829

/-- `ceil(A212804(n+1)/a(n-1))` -/
def P17872685906564043947.Spec : Prop :=
  ∀ n, P17872685906564043947.a n = A140829 n

end A140829

/-! ## A140829.P11924051872742211524

`ceil(A324969(n+1)/a(n-1))` with `a(0)=1`
-/

namespace A140829.P11924051872742211524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(A324969 (n + 1) : ℚ) / (a (n - 1) : ℚ)⌉

end

end A140829.P11924051872742211524

namespace A140829

/-- `ceil(A324969(n+1)/a(n-1))` -/
def P11924051872742211524.Spec : Prop :=
  ∀ n, P11924051872742211524.a n = A140829 n

end A140829

/-! ## A140829.P9816411259784946056

`ceil((A001611(n)-1)/a(n-1))` with `a(0)=1`
-/

namespace A140829.P9816411259784946056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(A001611 n - 1 : ℚ) / (a (n - 1) : ℚ)⌉

end

end A140829.P9816411259784946056

namespace A140829

/-- `ceil((A001611(n)-1)/a(n-1))` -/
def P9816411259784946056.Spec : Prop :=
  ∀ n, P9816411259784946056.a n = A140829 n

end A140829

/-! ## A140829.P11956732429694766548

`ceil((A157725(n)-2)/a(n-1))` with `a(0)=1`
-/

namespace A140829.P11956732429694766548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(A157725 n - 2 : ℚ) / (a (n - 1) : ℚ)⌉

end

end A140829.P11956732429694766548

namespace A140829

/-- `ceil((A157725(n)-2)/a(n-1))` -/
def P11956732429694766548.Spec : Prop :=
  ∀ n, P11956732429694766548.a n = A140829 n

end A140829

/-! ## A140829.P850728202758017970

`ceil(Δ[a(n-1)+a(n-2)]/a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A140829.P850728202758017970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌈((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / (a (n - 1) : ℚ)⌉

end

end A140829.P850728202758017970

namespace A140829

/-- `ceil(Δ[a(n-1)+a(n-2)]/a(n-1))` -/
def P850728202758017970.Spec : Prop :=
  ∀ n, P850728202758017970.a n = A140829 n

end A140829

/-! ## A140829.P2695341719731109324

`ceil(A303427(2*n+1)/a(n-1))` with `a(0)=1`
-/

namespace A140829.P2695341719731109324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(A303427 (2 * n + 1) : ℚ) / (a (n - 1) : ℚ)⌉

end

end A140829.P2695341719731109324

namespace A140829

/-- `ceil(A303427(2*n+1)/a(n-1))` -/
def P2695341719731109324.Spec : Prop :=
  ∀ n, P2695341719731109324.a n = A140829 n

end A140829

/-! ## A140829.P13429888582791312336

`ceil(Δ[A000045(n+1)]*acot(a(n-1)))` with `a(0)=1`
-/

namespace A140829.P13429888582791312336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(f1 (n + 1) - f1 n : ℝ) * SequenceMachineLib.acot (a (n - 1) : ℝ)⌉

end

end A140829.P13429888582791312336

namespace A140829

/-- `ceil(Δ[A000045(n+1)]*acot(a(n-1)))` -/
def P13429888582791312336.Spec : Prop :=
  ∀ n, P13429888582791312336.a n = A140829 n

end A140829

/-!
# A140830: Primes congruent to 97 or 113 mod 210.

The programs for A140830, the canonical program `A140830.P13152895047364481512` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140830 has offset 1).

The definition of A140830 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3280 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140830.P13152895047364481512

`p?[abs(a(n-1)-5*21*n)]` with `a(0)=8`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140830

/-- `p?[abs(a(n-1)-5*21*n)]` -/
def P13152895047364481512.Spec : Prop :=
  ∀ n, P13152895047364481512.a n = A140830 (n + 1)

theorem P13152895047364481512.correct : P13152895047364481512.Spec := by
  intro n
  simp only [A140830, Nat.add_sub_cancel]

end A140830

/-! ## A140830.P6417314568293152448

`p?[A159254(n+1)+A047201(n+1)]`
-/

namespace A140830.P6417314568293152448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159254 (n + 1) + A047201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140830.P6417314568293152448

namespace A140830

/-- `p?[A159254(n+1)+A047201(n+1)]` -/
def P6417314568293152448.Spec : Prop :=
  ∀ n, P6417314568293152448.a n = A140830 (n + 1)

end A140830

/-! ## A140830.P9320530633752423453

`p?[A166517(A008620(n))+A154612(n)]`
-/

namespace A140830.P9320530633752423453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166517 (A008620 n).toNat + A154612 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140830.P9320530633752423453

namespace A140830

/-- `p?[A166517(A008620(n))+A154612(n)]` -/
def P9320530633752423453.Spec : Prop :=
  ∀ n, P9320530633752423453.a n = A140830 (n + 1)

end A140830

/-! ## A140830.P3440724311739798878

`p?[A063226(A047524(n+1))+A056021(n+1)]`
-/

namespace A140830.P3440724311739798878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063226 (A047524 (n + 1)).toNat + A056021 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140830.P3440724311739798878

namespace A140830

/-- `p?[A063226(A047524(n+1))+A056021(n+1)]` -/
def P3440724311739798878.Spec : Prop :=
  ∀ n, P3440724311739798878.a n = A140830 (n + 1)

end A140830

/-! ## A140830.P13728417401966422148

`p?[A315492(n)+A008486(A314720(n))]`
-/

namespace A140830.P13728417401966422148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315492 n + A008486 (A314720 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140830.P13728417401966422148

namespace A140830

/-- `p?[A315492(n)+A008486(A314720(n))]` -/
def P13728417401966422148.Spec : Prop :=
  ∀ n, P13728417401966422148.a n = A140830 (n + 1)

end A140830

/-! ## A140830.P8375256997879505813

`p?[A047336(2*A113801(n+1)+n+1)]`
-/

namespace A140830.P8375256997879505813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047336 (2 * A113801 (n + 1) + (n : ℤ) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140830.P8375256997879505813

namespace A140830

/-- `p?[A047336(2*A113801(n+1)+n+1)]` -/
def P8375256997879505813.Spec : Prop :=
  ∀ n, P8375256997879505813.a n = A140830 (n + 1)

end A140830

/-! ## A140830.P12280513537555759768

`p?[A047336(lcm(2, A113801(n+1))+n+1)]`
-/

namespace A140830.P12280513537555759768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047336 (Int.lcm 2 (A113801 (n + 1)) + n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140830.P12280513537555759768

namespace A140830

/-- `p?[A047336(lcm(2, A113801(n+1))+n+1)]` -/
def P12280513537555759768.Spec : Prop :=
  ∀ n, P12280513537555759768.a n = A140830 (n + 1)

end A140830

/-! ## A140830.P17019862400037298989

`p?[A057362(3*n+5)+A008585(5*(n+1))]`
-/

namespace A140830.P17019862400037298989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057362 (3 * n + 5) + A008585 (5 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140830.P17019862400037298989

namespace A140830

/-- `p?[A057362(3*n+5)+A008585(5*(n+1))]` -/
def P17019862400037298989.Spec : Prop :=
  ∀ n, P17019862400037298989.a n = A140830 (n + 1)

end A140830

/-! ## A140830.P2948522818488577606

`∩[A132237(n+1), A312160(n)]`
-/

namespace A140830.P2948522818488577606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132237 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A312160 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140830.P2948522818488577606

namespace A140830

/-- `∩[A132237(n+1), A312160(n)]` -/
def P2948522818488577606.Spec : Prop :=
  ∀ n, (P2948522818488577606.a n : ℤ) = A140830 (n + 1)

end A140830

/-!
# A140831: Numbers in whose canonical prime factorization the powers of the primes do not form an increasing sequence.

The programs for A140831, there is no canonical definition to state claims against.
-/

/-! ## A140831.P11379068136258614070

`comp[A383397(n+1)-1]+1`
-/

namespace A140831.P11379068136258614070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383397 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A140831.P11379068136258614070

/-! ## A140831.P4385359705600585014

`∪[A057715(n+1), A379094(n+1)]`
-/

namespace A140831.P4385359705600585014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057715 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140831.P4385359705600585014

/-! ## A140831.P9379900108669501718

`∪[A085231(n+1), A379094(n+1)]`
-/

namespace A140831.P9379900108669501718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140831.P9379900108669501718

/-! ## A140831.P7890388497597656267

`∪[A102749(n+1), A379094(n+1)]`
-/

namespace A140831.P7890388497597656267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102749 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140831.P7890388497597656267

/-! ## A140831.P2847095979319445333

`∪[A102749(n+1), A379097(n+1)]`
-/

namespace A140831.P2847095979319445333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102749 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379097 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140831.P2847095979319445333

/-! ## A140831.P6184530574501518716

`∪[A126855(n+1), A379094(n+1)]`
-/

namespace A140831.P6184530574501518716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126855 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379094 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140831.P6184530574501518716

/-! ## A140831.P860066094316400980

`∪[A057715(n+1), A357863(n+1)]`
-/

namespace A140831.P860066094316400980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057715 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357863 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140831.P860066094316400980

/-! ## A140831.P9378876282497450763

`∪[A085231(n+1), A357863(n+1)]`
-/

namespace A140831.P9378876282497450763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357863 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140831.P9378876282497450763

/-! ## A140831.P16211929588505872556

`∪[A102749(n+1), A357863(n+1)]`
-/

namespace A140831.P16211929588505872556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102749 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357863 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140831.P16211929588505872556

/-! ## A140831.P2756255550263114043

`∪[A126855(n+1), A357863(n+1)]`
-/

namespace A140831.P2756255550263114043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126855 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357863 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A140831.P2756255550263114043

/-!
# A140832: a(0) = 1; if a(n) is even, a(n + 1) = 5a(n)/2; if a(n) is odd, a(n + 1) is 5a(n)/2 rounded to the nearest even integer.

The programs for A140832, there is no canonical definition to state claims against.
-/

/-! ## A140832.P7062729681030496785

`A047273(a(n-1)+1)+a(n-1)` with `a(0)=1`
-/

namespace A140832.P7062729681030496785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A047273 (a (n - 1) + 1).toNat + a (n - 1)

end

end A140832.P7062729681030496785

/-! ## A140832.P1099823421377012245

`3*a(n-1)-A004525(a(n-1))` with `a(0)=1`
-/

namespace A140832.P1099823421377012245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) - A004525 (a (n - 1)).toNat

end

end A140832.P1099823421377012245

/-! ## A140832.P3333816513074661139

`A301293(a(n-1))-(a(n-1)+a(n-1))` with `a(0)=1`
-/

namespace A140832.P3333816513074661139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A301293 (a (n - 1)).toNat - (a (n - 1) + a (n - 1))

end

end A140832.P3333816513074661139

/-! ## A140832.P5832198772954283297

`A004525(3*a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A140832.P5832198772954283297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004525 (3 * a (n - 1)).toNat + a (n - 1)

end

end A140832.P5832198772954283297

/-! ## A140832.P10177852076340337186

`A049206(3*a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A140832.P10177852076340337186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A049206 (3 * a (n - 1)).toNat + a (n - 1)

end

end A140832.P10177852076340337186

/-!
# A140833: Sum of Fibonacci numbers between F(-n)....F(n), inclusive.

The programs for A140833, the canonical program `A140833.P3254759350296627235` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140833 has offset 0).

The definition of A140833 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140833.P6359600682688891534

`ogf((2x+2x^2)/(1-3x^2+x^4))`
-/

namespace A140833.P6359600682688891534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 2] [1, 0, -3, 0, 1] n

end

end A140833.P6359600682688891534

namespace A140833

/-- `ogf((2x+2x^2)/(1-3x^2+x^4))` -/
def P6359600682688891534.Spec : Prop :=
  ∀ n, P6359600682688891534.a n = A140833 n

/-- Found by the tactic `generating_function`. -/
theorem P6359600682688891534.correct : P6359600682688891534.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140833, Nat.add_sub_cancel, A140833.P6359600682688891534.a, A140833.P3254759350296627235.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A140833

/-! ## A140833.P3254759350296627235

`3*a(n-2)-a(n-4)` with `a(0)=0, a(1)=2, a(2)=2, a(3)=6`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140833

/-- `3*a(n-2)-a(n-4)` -/
def P3254759350296627235.Spec : Prop :=
  ∀ n, P3254759350296627235.a n = A140833 n

theorem P3254759350296627235.correct : P3254759350296627235.Spec := by
  intro n
  simp only [A140833]

end A140833

/-! ## A140833.P4639331878992286026

`2*A094966(n)`
-/

namespace A140833.P4639331878992286026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094966 n

end

end A140833.P4639331878992286026

namespace A140833

/-- `2*A094966(n)` -/
def P4639331878992286026.Spec : Prop :=
  ∀ n, P4639331878992286026.a n = A140833 n

end A140833

/-! ## A140833.P7242542952522606443

`2*A000045(n+n%2)`
-/

namespace A140833.P7242542952522606443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n + n % 2)

end

end A140833.P7242542952522606443

namespace A140833

/-- `2*A000045(n+n%2)` -/
def P7242542952522606443.Spec : Prop :=
  ∀ n, P7242542952522606443.a n = A140833 n

end A140833

/-! ## A140833.P469570854100525384

`2*A000045(ceil(n/2)*2)`
-/

namespace A140833.P469570854100525384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (⌈(n : ℚ) / 2⌉ * 2).toNat

end

end A140833.P469570854100525384

namespace A140833

/-- `2*A000045(ceil(n/2)*2)` -/
def P469570854100525384.Spec : Prop :=
  ∀ n, P469570854100525384.a n = A140833 n

end A140833

/-! ## A140833.P1548894814737651127

`ceil(ϕ²*a(n-2))` with `a(0)=0, a(1)=2, a(2)=2`
-/

namespace A140833.P1548894814737651127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 2] fun n a =>
  ⌈Real.goldenRatio ^ 2 * (a (n - 2) : ℝ)⌉

end

end A140833.P1548894814737651127

namespace A140833

/-- `ceil(ϕ²*a(n-2))` -/
def P1548894814737651127.Spec : Prop :=
  ∀ n, P1548894814737651127.a n = A140833 n

end A140833

/-! ## A140833.P4243717028500110568

`A006355(or(1, n+1))`
-/

namespace A140833.P4243717028500110568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (Nat.lor 1 (n + 1))

end

end A140833.P4243717028500110568

namespace A140833

/-- `A006355(or(1, n+1))` -/
def P4243717028500110568.Spec : Prop :=
  ∀ n, P4243717028500110568.a n = A140833 n

end A140833

/-! ## A140833.P3356124223036071788

`A118658(or(1, n+1))`
-/

namespace A140833.P3356124223036071788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 (Nat.lor 1 (n + 1))

end

end A140833.P3356124223036071788

namespace A140833

/-- `A118658(or(1, n+1))` -/
def P3356124223036071788.Spec : Prop :=
  ∀ n, P3356124223036071788.a n = A140833 n

end A140833

/-! ## A140833.P12436384451494543837

`∑[2*A000045(lcm(2, n)-n)]`
-/

namespace A140833.P12436384451494543837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (Nat.lcm 2 n - n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140833.P12436384451494543837

namespace A140833

/-- `∑[2*A000045(lcm(2, n)-n)]` -/
def P12436384451494543837.Spec : Prop :=
  ∀ n, P12436384451494543837.a n = A140833 n

end A140833

/-! ## A140833.P15261995415035732436

`2*∑[A000045(C(n, xor(1, n)))]`
-/

namespace A140833.P15261995415035732436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.choose n (Nat.xor 1 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A140833.P15261995415035732436

namespace A140833

/-- `2*∑[A000045(C(n, xor(1, n)))]` -/
def P15261995415035732436.Spec : Prop :=
  ∀ n, P15261995415035732436.a n = A140833 n

end A140833

/-! ## A140833.P14200847562058410743

`2*A001906(∑[char[2*n+1]])`
-/

namespace A140833.P14200847562058410743
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001906 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A140833.P14200847562058410743

namespace A140833

/-- `2*A001906(∑[char[2*n+1]])` -/
def P14200847562058410743.Spec : Prop :=
  ∀ n, P14200847562058410743.a n = A140833 n

end A140833

/-! ## A140833.P13748378630823289298

`∑[2*A000045(n*char[2*n+1])]`
-/

namespace A140833.P13748378630823289298
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (n * (if ∃ j, f2 j = n then 1 else 0))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A140833.P13748378630823289298

namespace A140833

/-- `∑[2*A000045(n*char[2*n+1])]` -/
def P13748378630823289298.Spec : Prop :=
  ∀ n, P13748378630823289298.a n = A140833 n

end A140833

/-! ## A140833.P14455910359606363666

`A198834(A265283(n))`
-/

namespace A140833.P14455910359606363666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198834 (A265283 n).toNat

end

end A140833.P14455910359606363666

namespace A140833

/-- `A198834(A265283(n))` -/
def P14455910359606363666.Spec : Prop :=
  ∀ n, P14455910359606363666.a n = A140833 n

end A140833

/-! ## A140833.P16708265090600059829

`A062114(A052928(n+1))`
-/

namespace A140833.P16708265090600059829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062114 (A052928 (n + 1)).toNat

end

end A140833.P16708265090600059829

namespace A140833

/-- `A062114(A052928(n+1))` -/
def P16708265090600059829.Spec : Prop :=
  ∀ n, P16708265090600059829.a n = A140833 n

end A140833

/-! ## A140833.P12531361473295037674

`A214927(A168205(n+1))`
-/

namespace A140833.P12531361473295037674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214927 (A168205 (n + 1)).toNat

end

end A140833.P12531361473295037674

namespace A140833

/-- `A214927(A168205(n+1))` -/
def P12531361473295037674.Spec : Prop :=
  ∀ n, P12531361473295037674.a n = A140833 n

end A140833

/-! ## A140833.P9498694558277427440

`A005013(n)+A000045(n)`
-/

namespace A140833.P9498694558277427440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005013 n + A000045 n

end

end A140833.P9498694558277427440

namespace A140833

/-- `A005013(n)+A000045(n)` -/
def P9498694558277427440.Spec : Prop :=
  ∀ n, P9498694558277427440.a n = A140833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9498694558277427440.correct : P9498694558277427440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140833] [A140833.P9498694558277427440.a, A140833.P3254759350296627235.a] [A000045, A000045.P11838749114346432762.a, A005013, A005013.P6578864195411083068.a]

end A140833

/-! ## A140833.P11666218385774845155

`A000071(n+2)-A119282(n)`
-/

namespace A140833.P11666218385774845155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 2) - A119282 n

end

end A140833.P11666218385774845155

namespace A140833

/-- `A000071(n+2)-A119282(n)` -/
def P11666218385774845155.Spec : Prop :=
  ∀ n, P11666218385774845155.a n = A140833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11666218385774845155.correct : P11666218385774845155.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140833] [A140833.P11666218385774845155.a, A140833.P3254759350296627235.a] [A000071, A000071.P17543778731970887199.a, A119282, A119282.P657726413145377931.a, A000045, A000045.P11838749114346432762.a]

end A140833

/-! ## A140833.P2891167942453228108

`A210209(2*n)+A000045(n)`
-/

namespace A140833.P2891167942453228108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210209 (2 * n) + A000045 n

end

end A140833.P2891167942453228108

namespace A140833

/-- `A210209(2*n)+A000045(n)` -/
def P2891167942453228108.Spec : Prop :=
  ∀ n, P2891167942453228108.a n = A140833 n

end A140833

/-!
# A140834: Primes that are the sum of at most four nonzero 4th powers.

The programs for A140834, there is no canonical definition to state claims against.
-/

/-! ## A140834.P14183563774887989559

`p?[A004833(n+1)]`
-/

namespace A140834.P14183563774887989559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140834.P14183563774887989559

/-! ## A140834.P13890940812681746382

`∩[A004833(n+1), A033203(n+1)]`
-/

namespace A140834.P13890940812681746382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033203 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140834.P13890940812681746382

/-! ## A140834.P16876511474268882129

`∩[A004833(n+1), A214588(n+1)]`
-/

namespace A140834.P16876511474268882129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140834.P16876511474268882129

/-! ## A140834.P15046968906339887375

`∩[A004833(n+1), A042998(n+1)]`
-/

namespace A140834.P15046968906339887375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042998 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140834.P15046968906339887375

/-! ## A140834.P6869507630909999628

`∩[A004833(n+1), A045323(n+1)]`
-/

namespace A140834.P6869507630909999628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045323 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140834.P6869507630909999628

/-! ## A140834.P17702377338711324929

`∩[A000040(n+1), A004833(n+1)]`
-/

namespace A140834.P17702377338711324929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140834.P17702377338711324929

/-! ## A140834.P5190636733854716239

`∩[A004833(n+1), A045319(n+1)]`
-/

namespace A140834.P5190636733854716239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140834.P5190636733854716239

/-! ## A140834.P3237679153003018127

`∩[A004833(n+1), A106118(n+1)]`
-/

namespace A140834.P3237679153003018127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106118 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140834.P3237679153003018127

/-! ## A140834.P9811458362754125622

`∩[A004833(n+1), A116974(n+1)]`
-/

namespace A140834.P9811458362754125622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140834.P9811458362754125622

/-! ## A140834.P12355584880492404889

`∩[A004833(n+1), A197636(n+1)]`
-/

namespace A140834.P12355584880492404889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197636 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140834.P12355584880492404889

/-! ## A140834.P6736142720632743255

`∩[A004833(n+1), A053813(n+1)]`
-/

namespace A140834.P6736142720632743255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140834.P6736142720632743255

/-! ## A140834.P14515711703500302360

`∩[A004833(n+1), A182140(n+1)]`
-/

namespace A140834.P14515711703500302360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140834.P14515711703500302360

/-! ## A140834.P15334083589067958815

`filter[A004833(n+2), A010051(#)]`
-/

namespace A140834.P15334083589067958815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A140834.P15334083589067958815

/-! ## A140834.P1416567047691404022

`filter[A004833(n+3), A001222(#)]`
-/

namespace A140834.P1416567047691404022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A140834.P1416567047691404022

/-! ## A140834.P16942896708621384116

`filter[A004833(n+2), A323153(#)]`
-/

namespace A140834.P16942896708621384116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A140834.P16942896708621384116

/-! ## A140834.P5575525190215749524

`filter[A004833(n+3), A323152(#)]`
-/

namespace A140834.P5575525190215749524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004833 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A140834.P5575525190215749524

/-!
# A140835: A triangular sequence from a vector a(n) times a triangular tensor t(n,m): T(n,m)=a(n).t(n,m); a(n)=Fibonacci(n);A000045(n): t(n,m)=Binomial(n,GCD(n,m)).

The programs for A140835, there is no canonical definition to state claims against.
-/

/-! ## A140835.P10604264444633730594

`A108037(n)*A140822(n)`
-/

namespace A140835.P10604264444633730594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108037 n * A140822 n

end

end A140835.P10604264444633730594

/-! ## A140835.P17339714160316015309

`A000045(A003056(n))*A140822(n)`
-/

namespace A140835.P17339714160316015309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A003056 n).toNat * A140822 n

end

end A140835.P17339714160316015309

/-! ## A140835.P3783310824636602671

`A140822(n)*A212804(A002024(n+1))`
-/

namespace A140835.P3783310824636602671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140822 n * A212804 (A002024 (n + 1)).toNat

end

end A140835.P3783310824636602671

/-! ## A140835.P16218680217605488762

`A000045(∑[A073423(n)]-2)*A140822(n)`
-/

namespace A140835.P16218680217605488762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073423 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (∑ j ∈ Finset.range (n + 1), f1 j - 2).toNat * A140822 n

end

end A140835.P16218680217605488762

/-! ## A140835.P10965774206200121692

`A000045((A131507(n)-3)/2+1)*A140822(n)`
-/

namespace A140835.P10965774206200121692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway ((A131507 n - 3 : ℚ) / 2 + 1)).toNat * A140822 n

end

end A140835.P10965774206200121692

/-! ## A140835.P18381790974565746501

`A000045(A001222(A036561(n)))*A140822(n)`
-/

namespace A140835.P18381790974565746501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A001222 (A036561 n).toNat).toNat * A140822 n

end

end A140835.P18381790974565746501

/-!
# A140840: Primes of the form 210n+11.

The programs for A140840, the canonical program `A140840.P7071296738797076077` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140840 has offset 1).

The definition of A140840 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5041 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140840.P16741585735205893536

`210*A076355(n+1)+11`
-/

namespace A140840.P16741585735205893536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  210 * A076355 (n + 1) + 11

end

end A140840.P16741585735205893536

namespace A140840

/-- `210*A076355(n+1)+11` -/
def P16741585735205893536.Spec : Prop :=
  ∀ n, P16741585735205893536.a n = A140840 (n + 1)

end A140840

/-! ## A140840.P7071296738797076077

`∩[A140534(n+1), A142083(n+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140840

/-- `∩[A140534(n+1), A142083(n+1)]` -/
def P7071296738797076077.Spec : Prop :=
  ∀ n, (P7071296738797076077.a n : ℤ) = A140840 (n + 1)

theorem P7071296738797076077.correct : P7071296738797076077.Spec := by
  intro n
  simp only [A140840, Nat.add_sub_cancel]

end A140840

/-! ## A140840.P4219501178760381199

`∩[A030430(n+1), A140534(n+1)]`
-/

namespace A140840.P4219501178760381199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P4219501178760381199

namespace A140840

/-- `∩[A030430(n+1), A140534(n+1)]` -/
def P4219501178760381199.Spec : Prop :=
  ∀ n, (P4219501178760381199.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P4635275666758099825

`∩[A089720(n+1), A140534(n+1)]`
-/

namespace A140840.P4635275666758099825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089720 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P4635275666758099825

namespace A140840

/-- `∩[A089720(n+1), A140534(n+1)]` -/
def P4635275666758099825.Spec : Prop :=
  ∀ n, (P4635275666758099825.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P3324431294172895906

`∩[A030430(n+1), A141893(n+1)]`
-/

namespace A140840.P3324431294172895906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141893 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P3324431294172895906

namespace A140840

/-- `∩[A030430(n+1), A141893(n+1)]` -/
def P3324431294172895906.Spec : Prop :=
  ∀ n, (P3324431294172895906.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P13130096937154018966

`∩[A089720(n+1), A141893(n+1)]`
-/

namespace A140840.P13130096937154018966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089720 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141893 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P13130096937154018966

namespace A140840

/-- `∩[A089720(n+1), A141893(n+1)]` -/
def P13130096937154018966.Spec : Prop :=
  ∀ n, (P13130096937154018966.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P12243765114653898211

`∩[A140534(n+1), A141893(n+1)]`
-/

namespace A140840.P12243765114653898211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140534 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141893 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P12243765114653898211

namespace A140840

/-- `∩[A140534(n+1), A141893(n+1)]` -/
def P12243765114653898211.Spec : Prop :=
  ∀ n, (P12243765114653898211.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P5090169462650833075

`∩[A141893(n+1), A142083(n+1)]`
-/

namespace A140840.P5090169462650833075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141893 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142083 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P5090169462650833075

namespace A140840

/-- `∩[A141893(n+1), A142083(n+1)]` -/
def P5090169462650833075.Spec : Prop :=
  ∀ n, (P5090169462650833075.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P7553353764373594268

`∩[A132232(n+1), A140534(n+1)]`
-/

namespace A140840.P7553353764373594268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P7553353764373594268

namespace A140840

/-- `∩[A132232(n+1), A140534(n+1)]` -/
def P7553353764373594268.Spec : Prop :=
  ∀ n, (P7553353764373594268.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P5405105538961060814

`∩[A132232(n+1), A141893(n+1)]`
-/

namespace A140840.P5405105538961060814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141893 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P5405105538961060814

namespace A140840

/-- `∩[A132232(n+1), A141893(n+1)]` -/
def P5405105538961060814.Spec : Prop :=
  ∀ n, (P5405105538961060814.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P8344153769590507537

`∩[A132232(n+1), A142083(n+1)]`
-/

namespace A140840.P8344153769590507537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142083 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P8344153769590507537

namespace A140840

/-- `∩[A132232(n+1), A142083(n+1)]` -/
def P8344153769590507537.Spec : Prop :=
  ∀ n, (P8344153769590507537.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P3322058794293707145

`p?[7*15*n+11]`
-/

namespace A140840.P3322058794293707145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (15 * n) + 11

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140840.P3322058794293707145

namespace A140840

/-- `p?[7*15*n+11]` -/
def P3322058794293707145.Spec : Prop :=
  ∀ n, (P3322058794293707145.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P8387790317592918432

`∩[A045462(n+1), A132232(n+1)]`
-/

namespace A140840.P8387790317592918432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P8387790317592918432

namespace A140840

/-- `∩[A045462(n+1), A132232(n+1)]` -/
def P8387790317592918432.Spec : Prop :=
  ∀ n, (P8387790317592918432.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P17892099120014650741

`∩[A045471(n+1), A132232(n+1)]`
-/

namespace A140840.P17892099120014650741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045471 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P17892099120014650741

namespace A140840

/-- `∩[A045471(n+1), A132232(n+1)]` -/
def P17892099120014650741.Spec : Prop :=
  ∀ n, (P17892099120014650741.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P17118134341354175965

`∩[A045462(n+1), A140534(n+1)]`
-/

namespace A140840.P17118134341354175965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P17118134341354175965

namespace A140840

/-- `∩[A045462(n+1), A140534(n+1)]` -/
def P17118134341354175965.Spec : Prop :=
  ∀ n, (P17118134341354175965.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P4687417841008452085

`∩[A045471(n+1), A140534(n+1)]`
-/

namespace A140840.P4687417841008452085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045471 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P4687417841008452085

namespace A140840

/-- `∩[A045471(n+1), A140534(n+1)]` -/
def P4687417841008452085.Spec : Prop :=
  ∀ n, (P4687417841008452085.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P15792996942567899778

`∩[A004622(n+1), A132232(n+1)]`
-/

namespace A140840.P15792996942567899778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004622 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P15792996942567899778

namespace A140840

/-- `∩[A004622(n+1), A132232(n+1)]` -/
def P15792996942567899778.Spec : Prop :=
  ∀ n, (P15792996942567899778.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P8706808209722254229

`∩[A004622(n+1), A140534(n+1)]`
-/

namespace A140840.P8706808209722254229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004622 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P8706808209722254229

namespace A140840

/-- `∩[A004622(n+1), A140534(n+1)]` -/
def P8706808209722254229.Spec : Prop :=
  ∀ n, (P8706808209722254229.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P14435976734912777738

`∩[A106881(n+1), A140534(n+1)]`
-/

namespace A140840.P14435976734912777738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106881 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P14435976734912777738

namespace A140840

/-- `∩[A106881(n+1), A140534(n+1)]` -/
def P14435976734912777738.Spec : Prop :=
  ∀ n, (P14435976734912777738.a n : ℤ) = A140840 (n + 1)

end A140840

/-! ## A140840.P3525599530272555700

`∩[A106927(n+1), A140534(n+1)]`
-/

namespace A140840.P3525599530272555700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106927 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140840.P3525599530272555700

namespace A140840

/-- `∩[A106927(n+1), A140534(n+1)]` -/
def P3525599530272555700.Spec : Prop :=
  ∀ n, (P3525599530272555700.a n : ℤ) = A140840 (n + 1)

end A140840

/-!
# A140841: Primes of the form 210n + 13.

The programs for A140841, the canonical program `A140841.P8028280117442468543` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140841 has offset 1).

The definition of A140841 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4176 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140841.P7675218665716790579

`∩[A140536(n+1), A142085(n+1)]`
-/

namespace A140841.P7675218665716790579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140536 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P7675218665716790579

namespace A140841

/-- `∩[A140536(n+1), A142085(n+1)]` -/
def P7675218665716790579.Spec : Prop :=
  ∀ n, (P7675218665716790579.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P8028280117442468543

`∩[A030431(n+1), A140536(n+1)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A140841

/-- `∩[A030431(n+1), A140536(n+1)]` -/
def P8028280117442468543.Spec : Prop :=
  ∀ n, (P8028280117442468543.a n : ℤ) = A140841 (n + 1)

theorem P8028280117442468543.correct : P8028280117442468543.Spec := by
  intro n
  simp only [A140841, Nat.add_sub_cancel]

end A140841

/-! ## A140841.P8218955955915696722

`∩[A030431(n+1), A141894(n+1)]`
-/

namespace A140841.P8218955955915696722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141894 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P8218955955915696722

namespace A140841

/-- `∩[A030431(n+1), A141894(n+1)]` -/
def P8218955955915696722.Spec : Prop :=
  ∀ n, (P8218955955915696722.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P13984364708194136947

`∩[A140536(n+1), A141894(n+1)]`
-/

namespace A140841.P13984364708194136947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140536 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141894 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P13984364708194136947

namespace A140841

/-- `∩[A140536(n+1), A141894(n+1)]` -/
def P13984364708194136947.Spec : Prop :=
  ∀ n, (P13984364708194136947.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P5527695447736868439

`∩[A141894(n+1), A142085(n+1)]`
-/

namespace A140841.P5527695447736868439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141894 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P5527695447736868439

namespace A140841

/-- `∩[A141894(n+1), A142085(n+1)]` -/
def P5527695447736868439.Spec : Prop :=
  ∀ n, (P5527695447736868439.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P6628798119634670445

`∩[A132233(n+1), A140536(n+1)]`
-/

namespace A140841.P6628798119634670445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140536 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P6628798119634670445

namespace A140841

/-- `∩[A132233(n+1), A140536(n+1)]` -/
def P6628798119634670445.Spec : Prop :=
  ∀ n, (P6628798119634670445.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P7846000969268093977

`∩[A132233(n+1), A141894(n+1)]`
-/

namespace A140841.P7846000969268093977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141894 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P7846000969268093977

namespace A140841

/-- `∩[A132233(n+1), A141894(n+1)]` -/
def P7846000969268093977.Spec : Prop :=
  ∀ n, (P7846000969268093977.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P1557032822215346695

`∩[A132233(n+1), A142085(n+1)]`
-/

namespace A140841.P1557032822215346695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P1557032822215346695

namespace A140841

/-- `∩[A132233(n+1), A142085(n+1)]` -/
def P1557032822215346695.Spec : Prop :=
  ∀ n, (P1557032822215346695.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P18219521760042701542

`p?[7*15*n+13]`
-/

namespace A140841.P18219521760042701542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (15 * n) + 13

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140841.P18219521760042701542

namespace A140841

/-- `p?[7*15*n+13]` -/
def P18219521760042701542.Spec : Prop :=
  ∀ n, (P18219521760042701542.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P10644440841231598524

`∩[A045464(n+1), A132233(n+1)]`
-/

namespace A140841.P10644440841231598524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045464 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P10644440841231598524

namespace A140841

/-- `∩[A045464(n+1), A132233(n+1)]` -/
def P10644440841231598524.Spec : Prop :=
  ∀ n, (P10644440841231598524.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P16280613010718624834

`∩[A045473(n+1), A132233(n+1)]`
-/

namespace A140841.P16280613010718624834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P16280613010718624834

namespace A140841

/-- `∩[A045473(n+1), A132233(n+1)]` -/
def P16280613010718624834.Spec : Prop :=
  ∀ n, (P16280613010718624834.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P14773601210902888729

`∩[A045464(n+1), A140536(n+1)]`
-/

namespace A140841.P14773601210902888729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045464 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140536 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P14773601210902888729

namespace A140841

/-- `∩[A045464(n+1), A140536(n+1)]` -/
def P14773601210902888729.Spec : Prop :=
  ∀ n, (P14773601210902888729.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P14553069112409989109

`∩[A045473(n+1), A140536(n+1)]`
-/

namespace A140841.P14553069112409989109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140536 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P14553069112409989109

namespace A140841

/-- `∩[A045473(n+1), A140536(n+1)]` -/
def P14553069112409989109.Spec : Prop :=
  ∀ n, (P14553069112409989109.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P3017280001810819799

`∩[A004624(n+1), A132233(n+1)]`
-/

namespace A140841.P3017280001810819799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P3017280001810819799

namespace A140841

/-- `∩[A004624(n+1), A132233(n+1)]` -/
def P3017280001810819799.Spec : Prop :=
  ∀ n, (P3017280001810819799.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P14855014680049444589

`∩[A004624(n+1), A140536(n+1)]`
-/

namespace A140841.P14855014680049444589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140536 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P14855014680049444589

namespace A140841

/-- `∩[A004624(n+1), A140536(n+1)]` -/
def P14855014680049444589.Spec : Prop :=
  ∀ n, (P14855014680049444589.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P11526513917946069845

`∩[A045414(n+1), A140536(n+1)]`
-/

namespace A140841.P11526513917946069845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140536 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P11526513917946069845

namespace A140841

/-- `∩[A045414(n+1), A140536(n+1)]` -/
def P11526513917946069845.Spec : Prop :=
  ∀ n, (P11526513917946069845.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P8841281819162717834

`∩[A045414(n+1), A141894(n+1)]`
-/

namespace A140841.P8841281819162717834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141894 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P8841281819162717834

namespace A140841

/-- `∩[A045414(n+1), A141894(n+1)]` -/
def P8841281819162717834.Spec : Prop :=
  ∀ n, (P8841281819162717834.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P2795990348820162296

`∩[A106878(n+1), A140536(n+1)]`
-/

namespace A140841.P2795990348820162296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140536 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P2795990348820162296

namespace A140841

/-- `∩[A106878(n+1), A140536(n+1)]` -/
def P2795990348820162296.Spec : Prop :=
  ∀ n, (P2795990348820162296.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P9909656047136307007

`∩[A140533(n+1), A141894(n+1)]`
-/

namespace A140841.P9909656047136307007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141894 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P9909656047136307007

namespace A140841

/-- `∩[A140533(n+1), A141894(n+1)]` -/
def P9909656047136307007.Spec : Prop :=
  ∀ n, (P9909656047136307007.a n : ℤ) = A140841 (n + 1)

end A140841

/-! ## A140841.P11805199777389406941

`∩[A140533(n+1), A142085(n+1)]`
-/

namespace A140841.P11805199777389406941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140841.P11805199777389406941

namespace A140841

/-- `∩[A140533(n+1), A142085(n+1)]` -/
def P11805199777389406941.Spec : Prop :=
  ∀ n, (P11805199777389406941.a n : ℤ) = A140841 (n + 1)

end A140841

/-!
# A140842: Primes of the form 210k + 17.

The programs for A140842, the canonical program `A140842.P4312162986771692173` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140842 has offset 1).

The definition of A140842 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4974 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140842.P4312162986771692173

`∩[A140537(n+1), A142087(n+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140842

/-- `∩[A140537(n+1), A142087(n+1)]` -/
def P4312162986771692173.Spec : Prop :=
  ∀ n, (P4312162986771692173.a n : ℤ) = A140842 (n + 1)

theorem P4312162986771692173.correct : P4312162986771692173.Spec := by
  intro n
  simp only [A140842, Nat.add_sub_cancel]

end A140842

/-! ## A140842.P6701513206643759851

`∩[A030432(n+1), A140537(n+1)]`
-/

namespace A140842.P6701513206643759851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P6701513206643759851

namespace A140842

/-- `∩[A030432(n+1), A140537(n+1)]` -/
def P6701513206643759851.Spec : Prop :=
  ∀ n, (P6701513206643759851.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P5289758088378756420

`∩[A030432(n+1), A141896(n+1)]`
-/

namespace A140842.P5289758088378756420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P5289758088378756420

namespace A140842

/-- `∩[A030432(n+1), A141896(n+1)]` -/
def P5289758088378756420.Spec : Prop :=
  ∀ n, (P5289758088378756420.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P936044438518031078

`∩[A140537(n+1), A141896(n+1)]`
-/

namespace A140842.P936044438518031078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140537 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P936044438518031078

namespace A140842

/-- `∩[A140537(n+1), A141896(n+1)]` -/
def P936044438518031078.Spec : Prop :=
  ∀ n, (P936044438518031078.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P2201544965588908265

`∩[A141896(n+1), A142087(n+1)]`
-/

namespace A140842.P2201544965588908265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141896 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P2201544965588908265

namespace A140842

/-- `∩[A141896(n+1), A142087(n+1)]` -/
def P2201544965588908265.Spec : Prop :=
  ∀ n, (P2201544965588908265.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P12052543237643354387

`∩[A039949(n+1), A140537(n+1)]`
-/

namespace A140842.P12052543237643354387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P12052543237643354387

namespace A140842

/-- `∩[A039949(n+1), A140537(n+1)]` -/
def P12052543237643354387.Spec : Prop :=
  ∀ n, (P12052543237643354387.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P15499762057193469764

`∩[A039949(n+1), A141896(n+1)]`
-/

namespace A140842.P15499762057193469764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P15499762057193469764

namespace A140842

/-- `∩[A039949(n+1), A141896(n+1)]` -/
def P15499762057193469764.Spec : Prop :=
  ∀ n, (P15499762057193469764.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P17531725260380095570

`∩[A039949(n+1), A142087(n+1)]`
-/

namespace A140842.P17531725260380095570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P17531725260380095570

namespace A140842

/-- `∩[A039949(n+1), A142087(n+1)]` -/
def P17531725260380095570.Spec : Prop :=
  ∀ n, (P17531725260380095570.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P14408601460024782891

`∩[A140537(n+1), A141860(n+1)]`
-/

namespace A140842.P14408601460024782891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140537 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141860 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P14408601460024782891

namespace A140842

/-- `∩[A140537(n+1), A141860(n+1)]` -/
def P14408601460024782891.Spec : Prop :=
  ∀ n, (P14408601460024782891.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P6117365561047335730

`∩[A141860(n+1), A141896(n+1)]`
-/

namespace A140842.P6117365561047335730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141860 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P6117365561047335730

namespace A140842

/-- `∩[A141860(n+1), A141896(n+1)]` -/
def P6117365561047335730.Spec : Prop :=
  ∀ n, (P6117365561047335730.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P927637994277495034

`∩[A141860(n+1), A142087(n+1)]`
-/

namespace A140842.P927637994277495034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141860 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P927637994277495034

namespace A140842

/-- `∩[A141860(n+1), A142087(n+1)]` -/
def P927637994277495034.Spec : Prop :=
  ∀ n, (P927637994277495034.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P2911760902370452437

`p?[7*15*n+17]`
-/

namespace A140842.P2911760902370452437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (15 * n) + 17

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140842.P2911760902370452437

namespace A140842

/-- `p?[7*15*n+17]` -/
def P2911760902370452437.Spec : Prop :=
  ∀ n, (P2911760902370452437.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P12715844734630805417

`∩[A039949(n+1), A045437(n+1)]`
-/

namespace A140842.P12715844734630805417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045437 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P12715844734630805417

namespace A140842

/-- `∩[A039949(n+1), A045437(n+1)]` -/
def P12715844734630805417.Spec : Prop :=
  ∀ n, (P12715844734630805417.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P6957513559730087776

`∩[A045437(n+1), A140537(n+1)]`
-/

namespace A140842.P6957513559730087776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P6957513559730087776

namespace A140842

/-- `∩[A045437(n+1), A140537(n+1)]` -/
def P6957513559730087776.Spec : Prop :=
  ∀ n, (P6957513559730087776.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P12734912249088096957

`∩[A045437(n+1), A141860(n+1)]`
-/

namespace A140842.P12734912249088096957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141860 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P12734912249088096957

namespace A140842

/-- `∩[A045437(n+1), A141860(n+1)]` -/
def P12734912249088096957.Spec : Prop :=
  ∀ n, (P12734912249088096957.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P16826513463473816262

`∩[A039949(n+1), A045425(n+1)]`
-/

namespace A140842.P16826513463473816262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045425 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P16826513463473816262

namespace A140842

/-- `∩[A039949(n+1), A045425(n+1)]` -/
def P16826513463473816262.Spec : Prop :=
  ∀ n, (P16826513463473816262.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P2163995978427526449

`∩[A045425(n+1), A140537(n+1)]`
-/

namespace A140842.P2163995978427526449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P2163995978427526449

namespace A140842

/-- `∩[A045425(n+1), A140537(n+1)]` -/
def P2163995978427526449.Spec : Prop :=
  ∀ n, (P2163995978427526449.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P7333041503937249158

`∩[A045425(n+1), A141860(n+1)]`
-/

namespace A140842.P7333041503937249158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141860 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P7333041503937249158

namespace A140842

/-- `∩[A045425(n+1), A141860(n+1)]` -/
def P7333041503937249158.Spec : Prop :=
  ∀ n, (P7333041503937249158.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P2291117057826632956

`∩[A045425(n+1), A051616(n+1)]`
-/

namespace A140842.P2291117057826632956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051616 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P2291117057826632956

namespace A140842

/-- `∩[A045425(n+1), A051616(n+1)]` -/
def P2291117057826632956.Spec : Prop :=
  ∀ n, (P2291117057826632956.a n : ℤ) = A140842 (n + 1)

end A140842

/-! ## A140842.P4793923129303374043

`∩[A045437(n+1), A051616(n+1)]`
-/

namespace A140842.P4793923129303374043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051616 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140842.P4793923129303374043

namespace A140842

/-- `∩[A045437(n+1), A051616(n+1)]` -/
def P4793923129303374043.Spec : Prop :=
  ∀ n, (P4793923129303374043.a n : ℤ) = A140842 (n + 1)

end A140842

/-!
# A140843: Primes of the form 210k + 19.

The programs for A140843, the canonical program `A140843.P9580371541351845501` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140843 has offset 1).

The definition of A140843 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2525 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140843.P12453365799234963882

`∩[A140569(n+1), A142089(n+1)]`
-/

namespace A140843.P12453365799234963882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140569 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P12453365799234963882

namespace A140843

/-- `∩[A140569(n+1), A142089(n+1)]` -/
def P12453365799234963882.Spec : Prop :=
  ∀ n, (P12453365799234963882.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P10295396949698930304

`∩[A030433(n+1), A140569(n+1)]`
-/

namespace A140843.P10295396949698930304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P10295396949698930304

namespace A140843

/-- `∩[A030433(n+1), A140569(n+1)]` -/
def P10295396949698930304.Spec : Prop :=
  ∀ n, (P10295396949698930304.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P3153973476145601911

`∩[A030433(n+1), A141897(n+1)]`
-/

namespace A140843.P3153973476145601911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P3153973476145601911

namespace A140843

/-- `∩[A030433(n+1), A141897(n+1)]` -/
def P3153973476145601911.Spec : Prop :=
  ∀ n, (P3153973476145601911.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P9580371541351845501

`∩[A140569(n+1), A141897(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140843

/-- `∩[A140569(n+1), A141897(n+1)]` -/
def P9580371541351845501.Spec : Prop :=
  ∀ n, (P9580371541351845501.a n : ℤ) = A140843 (n + 1)

theorem P9580371541351845501.correct : P9580371541351845501.Spec := by
  intro n
  simp only [A140843, Nat.add_sub_cancel]

end A140843

/-! ## A140843.P17908231443376177958

`∩[A141897(n+1), A142089(n+1)]`
-/

namespace A140843.P17908231443376177958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141897 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P17908231443376177958

namespace A140843

/-- `∩[A141897(n+1), A142089(n+1)]` -/
def P17908231443376177958.Spec : Prop :=
  ∀ n, (P17908231443376177958.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P17292418011344083980

`∩[A132234(n+1), A140569(n+1)]`
-/

namespace A140843.P17292418011344083980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132234 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P17292418011344083980

namespace A140843

/-- `∩[A132234(n+1), A140569(n+1)]` -/
def P17292418011344083980.Spec : Prop :=
  ∀ n, (P17292418011344083980.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P16712660573096626577

`∩[A132234(n+1), A141897(n+1)]`
-/

namespace A140843.P16712660573096626577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132234 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P16712660573096626577

namespace A140843

/-- `∩[A132234(n+1), A141897(n+1)]` -/
def P16712660573096626577.Spec : Prop :=
  ∀ n, (P16712660573096626577.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P10315131711917433971

`∩[A132234(n+1), A142089(n+1)]`
-/

namespace A140843.P10315131711917433971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132234 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P10315131711917433971

namespace A140843

/-- `∩[A132234(n+1), A142089(n+1)]` -/
def P10315131711917433971.Spec : Prop :=
  ∀ n, (P10315131711917433971.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P1714326209664104547

`∩[A089724(n+1), A140569(n+1)]`
-/

namespace A140843.P1714326209664104547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089724 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P1714326209664104547

namespace A140843

/-- `∩[A089724(n+1), A140569(n+1)]` -/
def P1714326209664104547.Spec : Prop :=
  ∀ n, (P1714326209664104547.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P9809096152462288068

`∩[A089724(n+1), A141897(n+1)]`
-/

namespace A140843.P9809096152462288068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089724 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P9809096152462288068

namespace A140843

/-- `∩[A089724(n+1), A141897(n+1)]` -/
def P9809096152462288068.Spec : Prop :=
  ∀ n, (P9809096152462288068.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P7077241407950883257

`p?[7*15*n+19]`
-/

namespace A140843.P7077241407950883257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (15 * n) + 19

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140843.P7077241407950883257

namespace A140843

/-- `p?[7*15*n+19]` -/
def P7077241407950883257.Spec : Prop :=
  ∀ n, (P7077241407950883257.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P10758929226839863380

`∩[A045447(n+1), A132234(n+1)]`
-/

namespace A140843.P10758929226839863380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132234 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P10758929226839863380

namespace A140843

/-- `∩[A045447(n+1), A132234(n+1)]` -/
def P10758929226839863380.Spec : Prop :=
  ∀ n, (P10758929226839863380.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P1419440226502205757

`∩[A045458(n+1), A132234(n+1)]`
-/

namespace A140843.P1419440226502205757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045458 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132234 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P1419440226502205757

namespace A140843

/-- `∩[A045458(n+1), A132234(n+1)]` -/
def P1419440226502205757.Spec : Prop :=
  ∀ n, (P1419440226502205757.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P7412998744763464052

`∩[A045447(n+1), A140569(n+1)]`
-/

namespace A140843.P7412998744763464052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P7412998744763464052

namespace A140843

/-- `∩[A045447(n+1), A140569(n+1)]` -/
def P7412998744763464052.Spec : Prop :=
  ∀ n, (P7412998744763464052.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P6210382239100136375

`∩[A045458(n+1), A140569(n+1)]`
-/

namespace A140843.P6210382239100136375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045458 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P6210382239100136375

namespace A140843

/-- `∩[A045458(n+1), A140569(n+1)]` -/
def P6210382239100136375.Spec : Prop :=
  ∀ n, (P6210382239100136375.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P9927438007301326239

`∩[A033212(n+1), A140569(n+1)]`
-/

namespace A140843.P9927438007301326239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P9927438007301326239

namespace A140843

/-- `∩[A033212(n+1), A140569(n+1)]` -/
def P9927438007301326239.Spec : Prop :=
  ∀ n, (P9927438007301326239.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P16453085928874575565

`∩[A033212(n+1), A142089(n+1)]`
-/

namespace A140843.P16453085928874575565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P16453085928874575565

namespace A140843

/-- `∩[A033212(n+1), A142089(n+1)]` -/
def P16453085928874575565.Spec : Prop :=
  ∀ n, (P16453085928874575565.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P15853554274502563565

`∩[A132239(n+1), A140569(n+1)]`
-/

namespace A140843.P15853554274502563565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132239 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P15853554274502563565

namespace A140843

/-- `∩[A132239(n+1), A140569(n+1)]` -/
def P15853554274502563565.Spec : Prop :=
  ∀ n, (P15853554274502563565.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P224958513771748415

`∩[A132239(n+1), A141897(n+1)]`
-/

namespace A140843.P224958513771748415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132239 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P224958513771748415

namespace A140843

/-- `∩[A132239(n+1), A141897(n+1)]` -/
def P224958513771748415.Spec : Prop :=
  ∀ n, (P224958513771748415.a n : ℤ) = A140843 (n + 1)

end A140843

/-! ## A140843.P7407765250411126339

`∩[A132239(n+1), A142089(n+1)]`
-/

namespace A140843.P7407765250411126339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132239 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140843.P7407765250411126339

namespace A140843

/-- `∩[A132239(n+1), A142089(n+1)]` -/
def P7407765250411126339.Spec : Prop :=
  ∀ n, (P7407765250411126339.a n : ℤ) = A140843 (n + 1)

end A140843

/-!
# A140844: Primes of the form 210k + 23.

The programs for A140844, the canonical program `A140844.P12090693961516773908` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140844 has offset 1).

The definition of A140844 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5004 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140844.P12090693961516773908

`∩[A140572(n+1), A142091(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140844

/-- `∩[A140572(n+1), A142091(n+1)]` -/
def P12090693961516773908.Spec : Prop :=
  ∀ n, (P12090693961516773908.a n : ℤ) = A140844 (n + 1)

theorem P12090693961516773908.correct : P12090693961516773908.Spec := by
  intro n
  simp only [A140844, Nat.add_sub_cancel]

end A140844

/-! ## A140844.P13348418258892956243

`∩[A030431(n+1), A140572(n+1)]`
-/

namespace A140844.P13348418258892956243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P13348418258892956243

namespace A140844

/-- `∩[A030431(n+1), A140572(n+1)]` -/
def P13348418258892956243.Spec : Prop :=
  ∀ n, (P13348418258892956243.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P6341539741869101411

`∩[A030431(n+1), A141888(n+1)]`
-/

namespace A140844.P6341539741869101411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141888 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P6341539741869101411

namespace A140844

/-- `∩[A030431(n+1), A141888(n+1)]` -/
def P6341539741869101411.Spec : Prop :=
  ∀ n, (P6341539741869101411.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P8948291382592161823

`∩[A030431(n+1), A142244(n+1)]`
-/

namespace A140844.P8948291382592161823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142244 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P8948291382592161823

namespace A140844

/-- `∩[A030431(n+1), A142244(n+1)]` -/
def P8948291382592161823.Spec : Prop :=
  ∀ n, (P8948291382592161823.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P12535237468457707251

`∩[A140572(n+1), A141888(n+1)]`
-/

namespace A140844.P12535237468457707251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140572 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141888 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P12535237468457707251

namespace A140844

/-- `∩[A140572(n+1), A141888(n+1)]` -/
def P12535237468457707251.Spec : Prop :=
  ∀ n, (P12535237468457707251.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P15753201132631328530

`∩[A140572(n+1), A142244(n+1)]`
-/

namespace A140844.P15753201132631328530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140572 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142244 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P15753201132631328530

namespace A140844

/-- `∩[A140572(n+1), A142244(n+1)]` -/
def P15753201132631328530.Spec : Prop :=
  ∀ n, (P15753201132631328530.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P8447851022387294737

`∩[A141888(n+1), A142091(n+1)]`
-/

namespace A140844.P8447851022387294737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141888 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P8447851022387294737

namespace A140844

/-- `∩[A141888(n+1), A142091(n+1)]` -/
def P8447851022387294737.Spec : Prop :=
  ∀ n, (P8447851022387294737.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P17948093323484720224

`∩[A142091(n+1), A142244(n+1)]`
-/

namespace A140844.P17948093323484720224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142244 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P17948093323484720224

namespace A140844

/-- `∩[A142091(n+1), A142244(n+1)]` -/
def P17948093323484720224.Spec : Prop :=
  ∀ n, (P17948093323484720224.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P14956663895193517978

`∩[A132235(n+1), A140572(n+1)]`
-/

namespace A140844.P14956663895193517978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P14956663895193517978

namespace A140844

/-- `∩[A132235(n+1), A140572(n+1)]` -/
def P14956663895193517978.Spec : Prop :=
  ∀ n, (P14956663895193517978.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P16025441085846020937

`∩[A132235(n+1), A141888(n+1)]`
-/

namespace A140844.P16025441085846020937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141888 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P16025441085846020937

namespace A140844

/-- `∩[A132235(n+1), A141888(n+1)]` -/
def P16025441085846020937.Spec : Prop :=
  ∀ n, (P16025441085846020937.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P6833524078076871206

`∩[A132235(n+1), A142091(n+1)]`
-/

namespace A140844.P6833524078076871206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P6833524078076871206

namespace A140844

/-- `∩[A132235(n+1), A142091(n+1)]` -/
def P6833524078076871206.Spec : Prop :=
  ∀ n, (P6833524078076871206.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P6592507713411553532

`∩[A132235(n+1), A142244(n+1)]`
-/

namespace A140844.P6592507713411553532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142244 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P6592507713411553532

namespace A140844

/-- `∩[A132235(n+1), A142244(n+1)]` -/
def P6592507713411553532.Spec : Prop :=
  ∀ n, (P6592507713411553532.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P13437241165205389958

`p?[7*15*n+23]`
-/

namespace A140844.P13437241165205389958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (15 * n) + 23

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140844.P13437241165205389958

namespace A140844

/-- `p?[7*15*n+23]` -/
def P13437241165205389958.Spec : Prop :=
  ∀ n, (P13437241165205389958.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P14873225294600147318

`∩[A045383(n+1), A132235(n+1)]`
-/

namespace A140844.P14873225294600147318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P14873225294600147318

namespace A140844

/-- `∩[A045383(n+1), A132235(n+1)]` -/
def P14873225294600147318.Spec : Prop :=
  ∀ n, (P14873225294600147318.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P9133248687453734011

`∩[A045392(n+1), A132235(n+1)]`
-/

namespace A140844.P9133248687453734011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P9133248687453734011

namespace A140844

/-- `∩[A045392(n+1), A132235(n+1)]` -/
def P9133248687453734011.Spec : Prop :=
  ∀ n, (P9133248687453734011.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P16027124551960081562

`∩[A045383(n+1), A140572(n+1)]`
-/

namespace A140844.P16027124551960081562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P16027124551960081562

namespace A140844

/-- `∩[A045383(n+1), A140572(n+1)]` -/
def P16027124551960081562.Spec : Prop :=
  ∀ n, (P16027124551960081562.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P13967653569622439271

`∩[A045392(n+1), A140572(n+1)]`
-/

namespace A140844.P13967653569622439271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P13967653569622439271

namespace A140844

/-- `∩[A045392(n+1), A140572(n+1)]` -/
def P13967653569622439271.Spec : Prop :=
  ∀ n, (P13967653569622439271.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P11929120849313666694

`∩[A132235(n+1), A140442(n+1)]`
-/

namespace A140844.P11929120849313666694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140442 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P11929120849313666694

namespace A140844

/-- `∩[A132235(n+1), A140442(n+1)]` -/
def P11929120849313666694.Spec : Prop :=
  ∀ n, (P11929120849313666694.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P5465533253878746308

`∩[A140442(n+1), A140572(n+1)]`
-/

namespace A140844.P5465533253878746308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140442 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P5465533253878746308

namespace A140844

/-- `∩[A140442(n+1), A140572(n+1)]` -/
def P5465533253878746308.Spec : Prop :=
  ∀ n, (P5465533253878746308.a n : ℤ) = A140844 (n + 1)

end A140844

/-! ## A140844.P17809701103535224516

`∩[A045414(n+1), A140572(n+1)]`
-/

namespace A140844.P17809701103535224516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140572 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140844.P17809701103535224516

namespace A140844

/-- `∩[A045414(n+1), A140572(n+1)]` -/
def P17809701103535224516.Spec : Prop :=
  ∀ n, (P17809701103535224516.a n : ℤ) = A140844 (n + 1)

end A140844

/-!
# A140845: Primes of the form 210k + 29.

The programs for A140845, the canonical program `A140845.P2138074440688167939` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140845 has offset 1).

The definition of A140845 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4993 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140845.P2138074440688167939

`∩[A140573(n+1), A142095(n+1)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A140845

/-- `∩[A140573(n+1), A142095(n+1)]` -/
def P2138074440688167939.Spec : Prop :=
  ∀ n, (P2138074440688167939.a n : ℤ) = A140845 (n + 1)

theorem P2138074440688167939.correct : P2138074440688167939.Spec := by
  intro n
  simp only [A140845, Nat.add_sub_cancel]

end A140845

/-! ## A140845.P4195669311496433562

`∩[A030433(n+1), A140573(n+1)]`
-/

namespace A140845.P4195669311496433562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140573 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P4195669311496433562

namespace A140845

/-- `∩[A030433(n+1), A140573(n+1)]` -/
def P4195669311496433562.Spec : Prop :=
  ∀ n, (P4195669311496433562.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P11107972410492678424

`∩[A030433(n+1), A141891(n+1)]`
-/

namespace A140845.P11107972410492678424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P11107972410492678424

namespace A140845

/-- `∩[A030433(n+1), A141891(n+1)]` -/
def P11107972410492678424.Spec : Prop :=
  ∀ n, (P11107972410492678424.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P11662904750944970802

`∩[A140573(n+1), A141891(n+1)]`
-/

namespace A140845.P11662904750944970802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140573 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P11662904750944970802

namespace A140845

/-- `∩[A140573(n+1), A141891(n+1)]` -/
def P11662904750944970802.Spec : Prop :=
  ∀ n, (P11662904750944970802.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P7350926694682046889

`∩[A141891(n+1), A142095(n+1)]`
-/

namespace A140845.P7350926694682046889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142095 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P7350926694682046889

namespace A140845

/-- `∩[A141891(n+1), A142095(n+1)]` -/
def P7350926694682046889.Spec : Prop :=
  ∀ n, (P7350926694682046889.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P13764376830012578095

`∩[A089724(n+1), A140573(n+1)]`
-/

namespace A140845.P13764376830012578095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089724 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140573 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P13764376830012578095

namespace A140845

/-- `∩[A089724(n+1), A140573(n+1)]` -/
def P13764376830012578095.Spec : Prop :=
  ∀ n, (P13764376830012578095.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P10432105622102841839

`∩[A089724(n+1), A141891(n+1)]`
-/

namespace A140845.P10432105622102841839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089724 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P10432105622102841839

namespace A140845

/-- `∩[A089724(n+1), A141891(n+1)]` -/
def P10432105622102841839.Spec : Prop :=
  ∀ n, (P10432105622102841839.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P13435153862248901988

`∩[A132236(n+1), A140573(n+1)]`
-/

namespace A140845.P13435153862248901988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140573 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P13435153862248901988

namespace A140845

/-- `∩[A132236(n+1), A140573(n+1)]` -/
def P13435153862248901988.Spec : Prop :=
  ∀ n, (P13435153862248901988.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P5407031197642434070

`∩[A132236(n+1), A141891(n+1)]`
-/

namespace A140845.P5407031197642434070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P5407031197642434070

namespace A140845

/-- `∩[A132236(n+1), A141891(n+1)]` -/
def P5407031197642434070.Spec : Prop :=
  ∀ n, (P5407031197642434070.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P9705661627155494794

`∩[A132236(n+1), A142095(n+1)]`
-/

namespace A140845.P9705661627155494794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142095 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P9705661627155494794

namespace A140845

/-- `∩[A132236(n+1), A142095(n+1)]` -/
def P9705661627155494794.Spec : Prop :=
  ∀ n, (P9705661627155494794.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P2478530966417640644

`p?[7*15*n+29]`
-/

namespace A140845.P2478530966417640644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (15 * n) + 29

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140845.P2478530966417640644

namespace A140845

/-- `p?[7*15*n+29]` -/
def P2478530966417640644.Spec : Prop :=
  ∀ n, (P2478530966417640644.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P2649429587684062326

`∩[A045465(n+1), A132236(n+1)]`
-/

namespace A140845.P2649429587684062326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045465 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132236 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P2649429587684062326

namespace A140845

/-- `∩[A045465(n+1), A132236(n+1)]` -/
def P2649429587684062326.Spec : Prop :=
  ∀ n, (P2649429587684062326.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P14468301908791607435

`∩[A045465(n+1), A140573(n+1)]`
-/

namespace A140845.P14468301908791607435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045465 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140573 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P14468301908791607435

namespace A140845

/-- `∩[A045465(n+1), A140573(n+1)]` -/
def P14468301908791607435.Spec : Prop :=
  ∀ n, (P14468301908791607435.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P17770087629236599174

`∩[A132236(n+1), A140444(n+1)]`
-/

namespace A140845.P17770087629236599174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140444 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P17770087629236599174

namespace A140845

/-- `∩[A132236(n+1), A140444(n+1)]` -/
def P17770087629236599174.Spec : Prop :=
  ∀ n, (P17770087629236599174.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P12744743381037607498

`∩[A140444(n+1), A140573(n+1)]`
-/

namespace A140845.P12744743381037607498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140444 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140573 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P12744743381037607498

namespace A140845

/-- `∩[A140444(n+1), A140573(n+1)]` -/
def P12744743381037607498.Spec : Prop :=
  ∀ n, (P12744743381037607498.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P7899742141204059563

`∩[A004619(n+1), A132236(n+1)]`
-/

namespace A140845.P7899742141204059563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132236 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P7899742141204059563

namespace A140845

/-- `∩[A004619(n+1), A132236(n+1)]` -/
def P7899742141204059563.Spec : Prop :=
  ∀ n, (P7899742141204059563.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P6895148413715416986

`∩[A004619(n+1), A140573(n+1)]`
-/

namespace A140845.P6895148413715416986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140573 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P6895148413715416986

namespace A140845

/-- `∩[A004619(n+1), A140573(n+1)]` -/
def P6895148413715416986.Spec : Prop :=
  ∀ n, (P6895148413715416986.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P6410521864513337048

`∩[A106881(n+1), A140573(n+1)]`
-/

namespace A140845.P6410521864513337048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106881 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140573 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P6410521864513337048

namespace A140845

/-- `∩[A106881(n+1), A140573(n+1)]` -/
def P6410521864513337048.Spec : Prop :=
  ∀ n, (P6410521864513337048.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P3045215784694334331

`∩[A045457(n+1), A140573(n+1)]`
-/

namespace A140845.P3045215784694334331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045457 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140573 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P3045215784694334331

namespace A140845

/-- `∩[A045457(n+1), A140573(n+1)]` -/
def P3045215784694334331.Spec : Prop :=
  ∀ n, (P3045215784694334331.a n : ℤ) = A140845 (n + 1)

end A140845

/-! ## A140845.P12366538171753302955

`∩[A045457(n+1), A141891(n+1)]`
-/

namespace A140845.P12366538171753302955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045457 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140845.P12366538171753302955

namespace A140845

/-- `∩[A045457(n+1), A141891(n+1)]` -/
def P12366538171753302955.Spec : Prop :=
  ∀ n, (P12366538171753302955.a n : ℤ) = A140845 (n + 1)

end A140845

/-!
# A140846: Primes of the form 210k + 31.

The programs for A140846, the canonical program `A140846.P12576340371996529633` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140846 has offset 1).

The definition of A140846 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5004 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140846.P12576340371996529633

`∩[A140587(n+1), A142096(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140846

/-- `∩[A140587(n+1), A142096(n+1)]` -/
def P12576340371996529633.Spec : Prop :=
  ∀ n, (P12576340371996529633.a n : ℤ) = A140846 (n + 1)

theorem P12576340371996529633.correct : P12576340371996529633.Spec := by
  intro n
  simp only [A140846, Nat.add_sub_cancel]

end A140846

/-! ## A140846.P12213782764781067057

`∩[A030430(n+1), A140587(n+1)]`
-/

namespace A140846.P12213782764781067057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140587 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P12213782764781067057

namespace A140846

/-- `∩[A030430(n+1), A140587(n+1)]` -/
def P12213782764781067057.Spec : Prop :=
  ∀ n, (P12213782764781067057.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P4401685249174557133

`∩[A030430(n+1), A141892(n+1)]`
-/

namespace A140846.P4401685249174557133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141892 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P4401685249174557133

namespace A140846

/-- `∩[A030430(n+1), A141892(n+1)]` -/
def P4401685249174557133.Spec : Prop :=
  ∀ n, (P4401685249174557133.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P13308730906851469060

`∩[A140587(n+1), A141892(n+1)]`
-/

namespace A140846.P13308730906851469060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140587 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141892 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P13308730906851469060

namespace A140846

/-- `∩[A140587(n+1), A141892(n+1)]` -/
def P13308730906851469060.Spec : Prop :=
  ∀ n, (P13308730906851469060.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P16596029171479661614

`∩[A141892(n+1), A142096(n+1)]`
-/

namespace A140846.P16596029171479661614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141892 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P16596029171479661614

namespace A140846

/-- `∩[A141892(n+1), A142096(n+1)]` -/
def P16596029171479661614.Spec : Prop :=
  ∀ n, (P16596029171479661614.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P16718387352356165460

`∩[A132230(n+1), A140587(n+1)]`
-/

namespace A140846.P16718387352356165460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140587 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P16718387352356165460

namespace A140846

/-- `∩[A132230(n+1), A140587(n+1)]` -/
def P16718387352356165460.Spec : Prop :=
  ∀ n, (P16718387352356165460.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P3339692211734552559

`∩[A132230(n+1), A141892(n+1)]`
-/

namespace A140846.P3339692211734552559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141892 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P3339692211734552559

namespace A140846

/-- `∩[A132230(n+1), A141892(n+1)]` -/
def P3339692211734552559.Spec : Prop :=
  ∀ n, (P3339692211734552559.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P12792752273055695816

`∩[A132230(n+1), A142096(n+1)]`
-/

namespace A140846.P12792752273055695816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P12792752273055695816

namespace A140846

/-- `∩[A132230(n+1), A142096(n+1)]` -/
def P12792752273055695816.Spec : Prop :=
  ∀ n, (P12792752273055695816.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P1053995775361335776

`p?[7*15*n+31]`
-/

namespace A140846.P1053995775361335776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (15 * n) + 31

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140846.P1053995775361335776

namespace A140846

/-- `p?[7*15*n+31]` -/
def P1053995775361335776.Spec : Prop :=
  ∀ n, (P1053995775361335776.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P18258930533786454186

`∩[A089721(n+1), A140587(n+1)]`
-/

namespace A140846.P18258930533786454186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089721 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140587 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P18258930533786454186

namespace A140846

/-- `∩[A089721(n+1), A140587(n+1)]` -/
def P18258930533786454186.Spec : Prop :=
  ∀ n, (P18258930533786454186.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P14487204130370285013

`∩[A089721(n+1), A141892(n+1)]`
-/

namespace A140846.P14487204130370285013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089721 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141892 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P14487204130370285013

namespace A140846

/-- `∩[A089721(n+1), A141892(n+1)]` -/
def P14487204130370285013.Spec : Prop :=
  ∀ n, (P14487204130370285013.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P821932363932138222

`∩[A045425(n+1), A132230(n+1)]`
-/

namespace A140846.P821932363932138222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P821932363932138222

namespace A140846

/-- `∩[A045425(n+1), A132230(n+1)]` -/
def P821932363932138222.Spec : Prop :=
  ∀ n, (P821932363932138222.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P4596167785280905329

`∩[A045437(n+1), A132230(n+1)]`
-/

namespace A140846.P4596167785280905329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P4596167785280905329

namespace A140846

/-- `∩[A045437(n+1), A132230(n+1)]` -/
def P4596167785280905329.Spec : Prop :=
  ∀ n, (P4596167785280905329.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P753764956474509891

`∩[A045425(n+1), A140587(n+1)]`
-/

namespace A140846.P753764956474509891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140587 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P753764956474509891

namespace A140846

/-- `∩[A045425(n+1), A140587(n+1)]` -/
def P753764956474509891.Spec : Prop :=
  ∀ n, (P753764956474509891.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P17069376010502639165

`∩[A045437(n+1), A140587(n+1)]`
-/

namespace A140846.P17069376010502639165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140587 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P17069376010502639165

namespace A140846

/-- `∩[A045437(n+1), A140587(n+1)]` -/
def P17069376010502639165.Spec : Prop :=
  ∀ n, (P17069376010502639165.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P12545134314769236316

`∩[A067826(n+1), A140587(n+1)]`
-/

namespace A140846.P12545134314769236316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140587 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P12545134314769236316

namespace A140846

/-- `∩[A067826(n+1), A140587(n+1)]` -/
def P12545134314769236316.Spec : Prop :=
  ∀ n, (P12545134314769236316.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P2092628659540281189

`∩[A067826(n+1), A142096(n+1)]`
-/

namespace A140846.P2092628659540281189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P2092628659540281189

namespace A140846

/-- `∩[A067826(n+1), A142096(n+1)]` -/
def P2092628659540281189.Spec : Prop :=
  ∀ n, (P2092628659540281189.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P7595428424076586956

`∩[A033212(n+1), A140587(n+1)]`
-/

namespace A140846.P7595428424076586956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140587 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P7595428424076586956

namespace A140846

/-- `∩[A033212(n+1), A140587(n+1)]` -/
def P7595428424076586956.Spec : Prop :=
  ∀ n, (P7595428424076586956.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P14817146110665857052

`∩[A033212(n+1), A142096(n+1)]`
-/

namespace A140846.P14817146110665857052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142096 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P14817146110665857052

namespace A140846

/-- `∩[A033212(n+1), A142096(n+1)]` -/
def P14817146110665857052.Spec : Prop :=
  ∀ n, (P14817146110665857052.a n : ℤ) = A140846 (n + 1)

end A140846

/-! ## A140846.P183740642029322149

`∩[A132240(n+1), A141892(n+1)]`
-/

namespace A140846.P183740642029322149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141892 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140846.P183740642029322149

namespace A140846

/-- `∩[A132240(n+1), A141892(n+1)]` -/
def P183740642029322149.Spec : Prop :=
  ∀ n, (P183740642029322149.a n : ℤ) = A140846 (n + 1)

end A140846

/-!
# A140847: Primes of the form 210k + 37.

The programs for A140847, the canonical program `A140847.P3135573964198693593` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140847 has offset 1).

The definition of A140847 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4994 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140847.P3135573964198693593

`∩[A140593(n+1), A142077(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140847

/-- `∩[A140593(n+1), A142077(n+1)]` -/
def P3135573964198693593.Spec : Prop :=
  ∀ n, (P3135573964198693593.a n : ℤ) = A140847 (n + 1)

theorem P3135573964198693593.correct : P3135573964198693593.Spec := by
  intro n
  simp only [A140847, Nat.add_sub_cancel]

end A140847

/-! ## A140847.P14026411740080276732

`∩[A030432(n+1), A140593(n+1)]`
-/

namespace A140847.P14026411740080276732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P14026411740080276732

namespace A140847

/-- `∩[A030432(n+1), A140593(n+1)]` -/
def P14026411740080276732.Spec : Prop :=
  ∀ n, (P14026411740080276732.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P15855810599131655989

`∩[A030432(n+1), A141895(n+1)]`
-/

namespace A140847.P15855810599131655989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141895 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P15855810599131655989

namespace A140847

/-- `∩[A030432(n+1), A141895(n+1)]` -/
def P15855810599131655989.Spec : Prop :=
  ∀ n, (P15855810599131655989.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P5948134421923656251

`∩[A140593(n+1), A141895(n+1)]`
-/

namespace A140847.P5948134421923656251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141895 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P5948134421923656251

namespace A140847

/-- `∩[A140593(n+1), A141895(n+1)]` -/
def P5948134421923656251.Spec : Prop :=
  ∀ n, (P5948134421923656251.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P17247085217407591894

`∩[A141895(n+1), A142077(n+1)]`
-/

namespace A140847.P17247085217407591894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141895 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P17247085217407591894

namespace A140847

/-- `∩[A141895(n+1), A142077(n+1)]` -/
def P17247085217407591894.Spec : Prop :=
  ∀ n, (P17247085217407591894.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P7490928722481832521

`∩[A132231(n+1), A140593(n+1)]`
-/

namespace A140847.P7490928722481832521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P7490928722481832521

namespace A140847

/-- `∩[A132231(n+1), A140593(n+1)]` -/
def P7490928722481832521.Spec : Prop :=
  ∀ n, (P7490928722481832521.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P7664985897638113093

`∩[A132231(n+1), A141895(n+1)]`
-/

namespace A140847.P7664985897638113093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141895 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P7664985897638113093

namespace A140847

/-- `∩[A132231(n+1), A141895(n+1)]` -/
def P7664985897638113093.Spec : Prop :=
  ∀ n, (P7664985897638113093.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P16803295366966312709

`∩[A132231(n+1), A142077(n+1)]`
-/

namespace A140847.P16803295366966312709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P16803295366966312709

namespace A140847

/-- `∩[A132231(n+1), A142077(n+1)]` -/
def P16803295366966312709.Spec : Prop :=
  ∀ n, (P16803295366966312709.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P15112881236127936349

`p?[3*35*n+37]`
-/

namespace A140847.P15112881236127936349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (35 * n) + 37

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140847.P15112881236127936349

namespace A140847

/-- `p?[3*35*n+37]` -/
def P15112881236127936349.Spec : Prop :=
  ∀ n, (P15112881236127936349.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P7267324752310562866

`∩[A132231(n+1), A216145(n+1)]`
-/

namespace A140847.P7267324752310562866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P7267324752310562866

namespace A140847

/-- `∩[A132231(n+1), A216145(n+1)]` -/
def P7267324752310562866.Spec : Prop :=
  ∀ n, (P7267324752310562866.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P3277157337142867416

`∩[A140593(n+1), A216145(n+1)]`
-/

namespace A140847.P3277157337142867416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P3277157337142867416

namespace A140847

/-- `∩[A140593(n+1), A216145(n+1)]` -/
def P3277157337142867416.Spec : Prop :=
  ∀ n, (P3277157337142867416.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P5738356777034482068

`∩[A141895(n+1), A216145(n+1)]`
-/

namespace A140847.P5738356777034482068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141895 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P5738356777034482068

namespace A140847

/-- `∩[A141895(n+1), A216145(n+1)]` -/
def P5738356777034482068.Spec : Prop :=
  ∀ n, (P5738356777034482068.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P16748189270425815787

`∩[A045392(n+1), A132231(n+1)]`
-/

namespace A140847.P16748189270425815787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132231 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P16748189270425815787

namespace A140847

/-- `∩[A045392(n+1), A132231(n+1)]` -/
def P16748189270425815787.Spec : Prop :=
  ∀ n, (P16748189270425815787.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P10413430009057544355

`∩[A045383(n+1), A140593(n+1)]`
-/

namespace A140847.P10413430009057544355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P10413430009057544355

namespace A140847

/-- `∩[A045383(n+1), A140593(n+1)]` -/
def P10413430009057544355.Spec : Prop :=
  ∀ n, (P10413430009057544355.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P12947181898880842446

`∩[A045392(n+1), A140593(n+1)]`
-/

namespace A140847.P12947181898880842446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P12947181898880842446

namespace A140847

/-- `∩[A045392(n+1), A140593(n+1)]` -/
def P12947181898880842446.Spec : Prop :=
  ∀ n, (P12947181898880842446.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P2786720993277499959

`∩[A132231(n+1), A140442(n+1)]`
-/

namespace A140847.P2786720993277499959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140442 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P2786720993277499959

namespace A140847

/-- `∩[A132231(n+1), A140442(n+1)]` -/
def P2786720993277499959.Spec : Prop :=
  ∀ n, (P2786720993277499959.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P12914624845842537854

`∩[A140442(n+1), A140593(n+1)]`
-/

namespace A140847.P12914624845842537854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140442 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P12914624845842537854

namespace A140847

/-- `∩[A140442(n+1), A140593(n+1)]` -/
def P12914624845842537854.Spec : Prop :=
  ∀ n, (P12914624845842537854.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P4293201648039106955

`∩[A067826(n+1), A140593(n+1)]`
-/

namespace A140847.P4293201648039106955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P4293201648039106955

namespace A140847

/-- `∩[A067826(n+1), A140593(n+1)]` -/
def P4293201648039106955.Spec : Prop :=
  ∀ n, (P4293201648039106955.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P1677612366636636066

`∩[A139492(n+1), A140593(n+1)]`
-/

namespace A140847.P1677612366636636066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P1677612366636636066

namespace A140847

/-- `∩[A139492(n+1), A140593(n+1)]` -/
def P1677612366636636066.Spec : Prop :=
  ∀ n, (P1677612366636636066.a n : ℤ) = A140847 (n + 1)

end A140847

/-! ## A140847.P1400942547428662597

`∩[A139492(n+1), A142077(n+1)]`
-/

namespace A140847.P1400942547428662597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140847.P1400942547428662597

namespace A140847

/-- `∩[A139492(n+1), A142077(n+1)]` -/
def P1400942547428662597.Spec : Prop :=
  ∀ n, (P1400942547428662597.a n : ℤ) = A140847 (n + 1)

end A140847

/-!
# A140848: Primes of the form 210k + 41.

The programs for A140848, the canonical program `A140848.P9126836863826732284` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140848 has offset 1).

The definition of A140848 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4992 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140848.P9126836863826732284

`∩[A140634(n+1), A142080(n+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140848

/-- `∩[A140634(n+1), A142080(n+1)]` -/
def P9126836863826732284.Spec : Prop :=
  ∀ n, (P9126836863826732284.a n : ℤ) = A140848 (n + 1)

theorem P9126836863826732284.correct : P9126836863826732284.Spec := by
  intro n
  simp only [A140848, Nat.add_sub_cancel]

end A140848

/-! ## A140848.P8280203644504621057

`∩[A030430(n+1), A140634(n+1)]`
-/

namespace A140848.P8280203644504621057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140634 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P8280203644504621057

namespace A140848

/-- `∩[A030430(n+1), A140634(n+1)]` -/
def P8280203644504621057.Spec : Prop :=
  ∀ n, (P8280203644504621057.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P9128170225290121550

`∩[A030430(n+1), A141898(n+1)]`
-/

namespace A140848.P9128170225290121550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141898 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P9128170225290121550

namespace A140848

/-- `∩[A030430(n+1), A141898(n+1)]` -/
def P9128170225290121550.Spec : Prop :=
  ∀ n, (P9128170225290121550.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P6587453730430967078

`∩[A140634(n+1), A141898(n+1)]`
-/

namespace A140848.P6587453730430967078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140634 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141898 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P6587453730430967078

namespace A140848

/-- `∩[A140634(n+1), A141898(n+1)]` -/
def P6587453730430967078.Spec : Prop :=
  ∀ n, (P6587453730430967078.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P6231198319609749687

`∩[A141898(n+1), A142080(n+1)]`
-/

namespace A140848.P6231198319609749687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141898 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P6231198319609749687

namespace A140848

/-- `∩[A141898(n+1), A142080(n+1)]` -/
def P6231198319609749687.Spec : Prop :=
  ∀ n, (P6231198319609749687.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P7170597665108183938

`∩[A132232(n+1), A140634(n+1)]`
-/

namespace A140848.P7170597665108183938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140634 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P7170597665108183938

namespace A140848

/-- `∩[A132232(n+1), A140634(n+1)]` -/
def P7170597665108183938.Spec : Prop :=
  ∀ n, (P7170597665108183938.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P10910988704015540266

`∩[A132232(n+1), A141898(n+1)]`
-/

namespace A140848.P10910988704015540266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141898 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P10910988704015540266

namespace A140848

/-- `∩[A132232(n+1), A141898(n+1)]` -/
def P10910988704015540266.Spec : Prop :=
  ∀ n, (P10910988704015540266.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P2841503517987670867

`∩[A132232(n+1), A142080(n+1)]`
-/

namespace A140848.P2841503517987670867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P2841503517987670867

namespace A140848

/-- `∩[A132232(n+1), A142080(n+1)]` -/
def P2841503517987670867.Spec : Prop :=
  ∀ n, (P2841503517987670867.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P3045565493809485914

`p?[5*21*n-64]`
-/

namespace A140848.P3045565493809485914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * (21 * n) : ℤ) - 64

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140848.P3045565493809485914

namespace A140848

/-- `p?[5*21*n-64]` -/
def P3045565493809485914.Spec : Prop :=
  ∀ n, P3045565493809485914.a n = A140848 (n + 1)

end A140848

/-! ## A140848.P12218558048514264313

`∩[A045473(n+1), A132232(n+1)]`
-/

namespace A140848.P12218558048514264313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P12218558048514264313

namespace A140848

/-- `∩[A045473(n+1), A132232(n+1)]` -/
def P12218558048514264313.Spec : Prop :=
  ∀ n, (P12218558048514264313.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P16861742248599391201

`∩[A045473(n+1), A140634(n+1)]`
-/

namespace A140848.P16861742248599391201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140634 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P16861742248599391201

namespace A140848

/-- `∩[A045473(n+1), A140634(n+1)]` -/
def P16861742248599391201.Spec : Prop :=
  ∀ n, (P16861742248599391201.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P4371418528272308370

`∩[A045464(n+1), A132232(n+1)]`
-/

namespace A140848.P4371418528272308370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045464 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P4371418528272308370

namespace A140848

/-- `∩[A045464(n+1), A132232(n+1)]` -/
def P4371418528272308370.Spec : Prop :=
  ∀ n, (P4371418528272308370.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P16108360707667808291

`∩[A045464(n+1), A140634(n+1)]`
-/

namespace A140848.P16108360707667808291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045464 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140634 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P16108360707667808291

namespace A140848

/-- `∩[A045464(n+1), A140634(n+1)]` -/
def P16108360707667808291.Spec : Prop :=
  ∀ n, (P16108360707667808291.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P9807242728176618646

`∩[A089721(n+1), A140634(n+1)]`
-/

namespace A140848.P9807242728176618646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089721 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140634 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P9807242728176618646

namespace A140848

/-- `∩[A089721(n+1), A140634(n+1)]` -/
def P9807242728176618646.Spec : Prop :=
  ∀ n, (P9807242728176618646.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P6831062361254174941

`∩[A089721(n+1), A141898(n+1)]`
-/

namespace A140848.P6831062361254174941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089721 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141898 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P6831062361254174941

namespace A140848

/-- `∩[A089721(n+1), A141898(n+1)]` -/
def P6831062361254174941.Spec : Prop :=
  ∀ n, (P6831062361254174941.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P8861894488108210272

`∩[A004624(n+1), A132232(n+1)]`
-/

namespace A140848.P8861894488108210272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P8861894488108210272

namespace A140848

/-- `∩[A004624(n+1), A132232(n+1)]` -/
def P8861894488108210272.Spec : Prop :=
  ∀ n, (P8861894488108210272.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P14245575311061895504

`∩[A004624(n+1), A140634(n+1)]`
-/

namespace A140848.P14245575311061895504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140634 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P14245575311061895504

namespace A140848

/-- `∩[A004624(n+1), A140634(n+1)]` -/
def P14245575311061895504.Spec : Prop :=
  ∀ n, (P14245575311061895504.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P18090067172961381687

`∩[A140506(n+1), A141898(n+1)]`
-/

namespace A140848.P18090067172961381687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140506 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141898 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P18090067172961381687

namespace A140848

/-- `∩[A140506(n+1), A141898(n+1)]` -/
def P18090067172961381687.Spec : Prop :=
  ∀ n, (P18090067172961381687.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P13847214980070535334

`∩[A140506(n+1), A142080(n+1)]`
-/

namespace A140848.P13847214980070535334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140506 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142080 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P13847214980070535334

namespace A140848

/-- `∩[A140506(n+1), A142080(n+1)]` -/
def P13847214980070535334.Spec : Prop :=
  ∀ n, (P13847214980070535334.a n : ℤ) = A140848 (n + 1)

end A140848

/-! ## A140848.P13781169280266972040

`∩[A045453(n+1), A140634(n+1)]`
-/

namespace A140848.P13781169280266972040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140634 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140848.P13781169280266972040

namespace A140848

/-- `∩[A045453(n+1), A140634(n+1)]` -/
def P13781169280266972040.Spec : Prop :=
  ∀ n, (P13781169280266972040.a n : ℤ) = A140848 (n + 1)

end A140848

/-!
# A140849: Primes of the form 210k + 43.

The programs for A140849, the canonical program `A140849.P15281982838425384881` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140849 has offset 1).

The definition of A140849 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4990 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140849.P15281982838425384881

`∩[A140640(n+1), A142081(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140849

/-- `∩[A140640(n+1), A142081(n+1)]` -/
def P15281982838425384881.Spec : Prop :=
  ∀ n, (P15281982838425384881.a n : ℤ) = A140849 (n + 1)

theorem P15281982838425384881.correct : P15281982838425384881.Spec := by
  intro n
  simp only [A140849, Nat.add_sub_cancel]

end A140849

/-! ## A140849.P7439188234673984714

`∩[A030431(n+1), A140640(n+1)]`
-/

namespace A140849.P7439188234673984714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P7439188234673984714

namespace A140849

/-- `∩[A030431(n+1), A140640(n+1)]` -/
def P7439188234673984714.Spec : Prop :=
  ∀ n, (P7439188234673984714.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P6485524694360458385

`∩[A030431(n+1), A124826(n+1)]`
-/

namespace A140849.P6485524694360458385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124826 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P6485524694360458385

namespace A140849

/-- `∩[A030431(n+1), A124826(n+1)]` -/
def P6485524694360458385.Spec : Prop :=
  ∀ n, (P6485524694360458385.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P18415034272404087300

`∩[A124826(n+1), A140640(n+1)]`
-/

namespace A140849.P18415034272404087300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P18415034272404087300

namespace A140849

/-- `∩[A124826(n+1), A140640(n+1)]` -/
def P18415034272404087300.Spec : Prop :=
  ∀ n, (P18415034272404087300.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P7648922678221884938

`∩[A124826(n+1), A142081(n+1)]`
-/

namespace A140849.P7648922678221884938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142081 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P7648922678221884938

namespace A140849

/-- `∩[A124826(n+1), A142081(n+1)]` -/
def P7648922678221884938.Spec : Prop :=
  ∀ n, (P7648922678221884938.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P1045184084838100449

`∩[A124826(n+1), A132233(n+1)]`
-/

namespace A140849.P1045184084838100449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P1045184084838100449

namespace A140849

/-- `∩[A124826(n+1), A132233(n+1)]` -/
def P1045184084838100449.Spec : Prop :=
  ∀ n, (P1045184084838100449.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P8457690398497052844

`∩[A132233(n+1), A140640(n+1)]`
-/

namespace A140849.P8457690398497052844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P8457690398497052844

namespace A140849

/-- `∩[A132233(n+1), A140640(n+1)]` -/
def P8457690398497052844.Spec : Prop :=
  ∀ n, (P8457690398497052844.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P10624575528876180062

`∩[A132233(n+1), A142081(n+1)]`
-/

namespace A140849.P10624575528876180062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142081 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P10624575528876180062

namespace A140849

/-- `∩[A132233(n+1), A142081(n+1)]` -/
def P10624575528876180062.Spec : Prop :=
  ∀ n, (P10624575528876180062.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P14580006342448322690

`p?[7*15*n+43]`
-/

namespace A140849.P14580006342448322690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (15 * n) + 43

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140849.P14580006342448322690

namespace A140849

/-- `p?[7*15*n+43]` -/
def P14580006342448322690.Spec : Prop :=
  ∀ n, (P14580006342448322690.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P17740392604584831534

`∩[A045465(n+1), A132233(n+1)]`
-/

namespace A140849.P17740392604584831534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045465 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P17740392604584831534

namespace A140849

/-- `∩[A045465(n+1), A132233(n+1)]` -/
def P17740392604584831534.Spec : Prop :=
  ∀ n, (P17740392604584831534.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P12212023381082606394

`∩[A045465(n+1), A140640(n+1)]`
-/

namespace A140849.P12212023381082606394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045465 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P12212023381082606394

namespace A140849

/-- `∩[A045465(n+1), A140640(n+1)]` -/
def P12212023381082606394.Spec : Prop :=
  ∀ n, (P12212023381082606394.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P922502595470061911

`∩[A132233(n+1), A140444(n+1)]`
-/

namespace A140849.P922502595470061911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140444 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P922502595470061911

namespace A140849

/-- `∩[A132233(n+1), A140444(n+1)]` -/
def P922502595470061911.Spec : Prop :=
  ∀ n, (P922502595470061911.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P11813650696077024089

`∩[A140444(n+1), A140640(n+1)]`
-/

namespace A140849.P11813650696077024089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140444 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P11813650696077024089

namespace A140849

/-- `∩[A140444(n+1), A140640(n+1)]` -/
def P11813650696077024089.Spec : Prop :=
  ∀ n, (P11813650696077024089.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P12478811609722932307

`∩[A004619(n+1), A132233(n+1)]`
-/

namespace A140849.P12478811609722932307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P12478811609722932307

namespace A140849

/-- `∩[A004619(n+1), A132233(n+1)]` -/
def P12478811609722932307.Spec : Prop :=
  ∀ n, (P12478811609722932307.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P12149423621634755440

`∩[A004619(n+1), A140640(n+1)]`
-/

namespace A140849.P12149423621634755440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P12149423621634755440

namespace A140849

/-- `∩[A004619(n+1), A140640(n+1)]` -/
def P12149423621634755440.Spec : Prop :=
  ∀ n, (P12149423621634755440.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P10536601574665466917

`∩[A139492(n+1), A140640(n+1)]`
-/

namespace A140849.P10536601574665466917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P10536601574665466917

namespace A140849

/-- `∩[A139492(n+1), A140640(n+1)]` -/
def P10536601574665466917.Spec : Prop :=
  ∀ n, (P10536601574665466917.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P1486455306169237095

`∩[A139492(n+1), A142081(n+1)]`
-/

namespace A140849.P1486455306169237095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142081 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P1486455306169237095

namespace A140849

/-- `∩[A139492(n+1), A142081(n+1)]` -/
def P1486455306169237095.Spec : Prop :=
  ∀ n, (P1486455306169237095.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P12034172270955476556

`∩[A045414(n+1), A124826(n+1)]`
-/

namespace A140849.P12034172270955476556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124826 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P12034172270955476556

namespace A140849

/-- `∩[A045414(n+1), A124826(n+1)]` -/
def P12034172270955476556.Spec : Prop :=
  ∀ n, (P12034172270955476556.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P16486146616759308169

`∩[A045414(n+1), A140640(n+1)]`
-/

namespace A140849.P16486146616759308169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P16486146616759308169

namespace A140849

/-- `∩[A045414(n+1), A140640(n+1)]` -/
def P16486146616759308169.Spec : Prop :=
  ∀ n, (P16486146616759308169.a n : ℤ) = A140849 (n + 1)

end A140849

/-! ## A140849.P12720030334024432021

`∩[A124826(n+1), A140533(n+1)]`
-/

namespace A140849.P12720030334024432021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140533 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140849.P12720030334024432021

namespace A140849

/-- `∩[A124826(n+1), A140533(n+1)]` -/
def P12720030334024432021.Spec : Prop :=
  ∀ n, (P12720030334024432021.a n : ℤ) = A140849 (n + 1)

end A140849

/-!
# A140850: Primes of the form 210k + 47.

The programs for A140850, the canonical program `A140850.P1912603944725706303` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140850 has offset 1).

The definition of A140850 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5011 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140850.P1912603944725706303

`∩[A140641(n+1), A142084(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140850

/-- `∩[A140641(n+1), A142084(n+1)]` -/
def P1912603944725706303.Spec : Prop :=
  ∀ n, (P1912603944725706303.a n : ℤ) = A140850 (n + 1)

theorem P1912603944725706303.correct : P1912603944725706303.Spec := by
  intro n
  simp only [A140850, Nat.add_sub_cancel]

end A140850

/-! ## A140850.P16974734764709662507

`∩[A030432(n+1), A140641(n+1)]`
-/

namespace A140850.P16974734764709662507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P16974734764709662507

namespace A140850

/-- `∩[A030432(n+1), A140641(n+1)]` -/
def P16974734764709662507.Spec : Prop :=
  ∀ n, (P16974734764709662507.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P17739225310098803294

`∩[A030432(n+1), A141890(n+1)]`
-/

namespace A140850.P17739225310098803294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141890 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P17739225310098803294

namespace A140850

/-- `∩[A030432(n+1), A141890(n+1)]` -/
def P17739225310098803294.Spec : Prop :=
  ∀ n, (P17739225310098803294.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P8809992003139634825

`∩[A140641(n+1), A141890(n+1)]`
-/

namespace A140850.P8809992003139634825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141890 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P8809992003139634825

namespace A140850

/-- `∩[A140641(n+1), A141890(n+1)]` -/
def P8809992003139634825.Spec : Prop :=
  ∀ n, (P8809992003139634825.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P8255604730311950591

`∩[A141890(n+1), A142084(n+1)]`
-/

namespace A140850.P8255604730311950591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141890 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142084 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P8255604730311950591

namespace A140850

/-- `∩[A141890(n+1), A142084(n+1)]` -/
def P8255604730311950591.Spec : Prop :=
  ∀ n, (P8255604730311950591.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P13982199902017802601

`∩[A039949(n+1), A140641(n+1)]`
-/

namespace A140850.P13982199902017802601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P13982199902017802601

namespace A140850

/-- `∩[A039949(n+1), A140641(n+1)]` -/
def P13982199902017802601.Spec : Prop :=
  ∀ n, (P13982199902017802601.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P3941735511881971786

`∩[A039949(n+1), A141890(n+1)]`
-/

namespace A140850.P3941735511881971786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141890 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P3941735511881971786

namespace A140850

/-- `∩[A039949(n+1), A141890(n+1)]` -/
def P3941735511881971786.Spec : Prop :=
  ∀ n, (P3941735511881971786.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P11113539372359820062

`∩[A039949(n+1), A142084(n+1)]`
-/

namespace A140850.P11113539372359820062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142084 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P11113539372359820062

namespace A140850

/-- `∩[A039949(n+1), A142084(n+1)]` -/
def P11113539372359820062.Spec : Prop :=
  ∀ n, (P11113539372359820062.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P2238941811843125134

`∩[A140641(n+1), A141860(n+1)]`
-/

namespace A140850.P2238941811843125134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141860 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P2238941811843125134

namespace A140850

/-- `∩[A140641(n+1), A141860(n+1)]` -/
def P2238941811843125134.Spec : Prop :=
  ∀ n, (P2238941811843125134.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P12394477078582683341

`∩[A141860(n+1), A141890(n+1)]`
-/

namespace A140850.P12394477078582683341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141860 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141890 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P12394477078582683341

namespace A140850

/-- `∩[A141860(n+1), A141890(n+1)]` -/
def P12394477078582683341.Spec : Prop :=
  ∀ n, (P12394477078582683341.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P3933692614223040403

`∩[A141860(n+1), A142084(n+1)]`
-/

namespace A140850.P3933692614223040403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141860 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142084 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P3933692614223040403

namespace A140850

/-- `∩[A141860(n+1), A142084(n+1)]` -/
def P3933692614223040403.Spec : Prop :=
  ∀ n, (P3933692614223040403.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P4483587983912485112

`p?[7*15*n+47]`
-/

namespace A140850.P4483587983912485112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (15 * n) + 47

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140850.P4483587983912485112

namespace A140850

/-- `p?[7*15*n+47]` -/
def P4483587983912485112.Spec : Prop :=
  ∀ n, (P4483587983912485112.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P2289479517633440040

`∩[A039949(n+1), A045447(n+1)]`
-/

namespace A140850.P2289479517633440040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P2289479517633440040

namespace A140850

/-- `∩[A039949(n+1), A045447(n+1)]` -/
def P2289479517633440040.Spec : Prop :=
  ∀ n, (P2289479517633440040.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P17834318151053004163

`∩[A039949(n+1), A045458(n+1)]`
-/

namespace A140850.P17834318151053004163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045458 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P17834318151053004163

namespace A140850

/-- `∩[A039949(n+1), A045458(n+1)]` -/
def P17834318151053004163.Spec : Prop :=
  ∀ n, (P17834318151053004163.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P15049548406659989990

`∩[A045447(n+1), A140641(n+1)]`
-/

namespace A140850.P15049548406659989990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P15049548406659989990

namespace A140850

/-- `∩[A045447(n+1), A140641(n+1)]` -/
def P15049548406659989990.Spec : Prop :=
  ∀ n, (P15049548406659989990.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P14894591801010011505

`∩[A045458(n+1), A140641(n+1)]`
-/

namespace A140850.P14894591801010011505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045458 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P14894591801010011505

namespace A140850

/-- `∩[A045458(n+1), A140641(n+1)]` -/
def P14894591801010011505.Spec : Prop :=
  ∀ n, (P14894591801010011505.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P17583031328137184408

`∩[A045447(n+1), A141860(n+1)]`
-/

namespace A140850.P17583031328137184408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141860 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P17583031328137184408

namespace A140850

/-- `∩[A045447(n+1), A141860(n+1)]` -/
def P17583031328137184408.Spec : Prop :=
  ∀ n, (P17583031328137184408.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P1890124071465798434

`∩[A045458(n+1), A141860(n+1)]`
-/

namespace A140850.P1890124071465798434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045458 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141860 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P1890124071465798434

namespace A140850

/-- `∩[A045458(n+1), A141860(n+1)]` -/
def P1890124071465798434.Spec : Prop :=
  ∀ n, (P1890124071465798434.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P2451270843150730625

`∩[A039949(n+1), A114646(n+1)]`
-/

namespace A140850.P2451270843150730625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039949 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114646 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P2451270843150730625

namespace A140850

/-- `∩[A039949(n+1), A114646(n+1)]` -/
def P2451270843150730625.Spec : Prop :=
  ∀ n, (P2451270843150730625.a n : ℤ) = A140850 (n + 1)

end A140850

/-! ## A140850.P9969153057238930284

`∩[A114646(n+1), A140641(n+1)]`
-/

namespace A140850.P9969153057238930284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114646 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140850.P9969153057238930284

namespace A140850

/-- `∩[A114646(n+1), A140641(n+1)]` -/
def P9969153057238930284.Spec : Prop :=
  ∀ n, (P9969153057238930284.a n : ℤ) = A140850 (n + 1)

end A140850

/-!
# A140851: Primes of the form 210k + 53.

The programs for A140851, the canonical program `A140851.P6553668124277126355` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140851 has offset 1).

The definition of A140851 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4975 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140851.P6553668124277126355

`∩[A140655(n+1), A142088(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140851

/-- `∩[A140655(n+1), A142088(n+1)]` -/
def P6553668124277126355.Spec : Prop :=
  ∀ n, (P6553668124277126355.a n : ℤ) = A140851 (n + 1)

theorem P6553668124277126355.correct : P6553668124277126355.Spec := by
  intro n
  simp only [A140851, Nat.add_sub_cancel]

end A140851

/-! ## A140851.P7068708914241481307

`∩[A030431(n+1), A140655(n+1)]`
-/

namespace A140851.P7068708914241481307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P7068708914241481307

namespace A140851

/-- `∩[A030431(n+1), A140655(n+1)]` -/
def P7068708914241481307.Spec : Prop :=
  ∀ n, (P7068708914241481307.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P13567733124832244761

`∩[A030431(n+1), A141893(n+1)]`
-/

namespace A140851.P13567733124832244761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141893 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P13567733124832244761

namespace A140851

/-- `∩[A030431(n+1), A141893(n+1)]` -/
def P13567733124832244761.Spec : Prop :=
  ∀ n, (P13567733124832244761.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P15670711113410780341

`∩[A140655(n+1), A141893(n+1)]`
-/

namespace A140851.P15670711113410780341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140655 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141893 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P15670711113410780341

namespace A140851

/-- `∩[A140655(n+1), A141893(n+1)]` -/
def P15670711113410780341.Spec : Prop :=
  ∀ n, (P15670711113410780341.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P7926888912569640338

`∩[A141893(n+1), A142088(n+1)]`
-/

namespace A140851.P7926888912569640338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141893 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P7926888912569640338

namespace A140851

/-- `∩[A141893(n+1), A142088(n+1)]` -/
def P7926888912569640338.Spec : Prop :=
  ∀ n, (P7926888912569640338.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P10812683136042829271

`∩[A132235(n+1), A140655(n+1)]`
-/

namespace A140851.P10812683136042829271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P10812683136042829271

namespace A140851

/-- `∩[A132235(n+1), A140655(n+1)]` -/
def P10812683136042829271.Spec : Prop :=
  ∀ n, (P10812683136042829271.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P2899660807961477770

`∩[A132235(n+1), A141893(n+1)]`
-/

namespace A140851.P2899660807961477770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141893 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P2899660807961477770

namespace A140851

/-- `∩[A132235(n+1), A141893(n+1)]` -/
def P2899660807961477770.Spec : Prop :=
  ∀ n, (P2899660807961477770.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P9182088379946925340

`∩[A132235(n+1), A142088(n+1)]`
-/

namespace A140851.P9182088379946925340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P9182088379946925340

namespace A140851

/-- `∩[A132235(n+1), A142088(n+1)]` -/
def P9182088379946925340.Spec : Prop :=
  ∀ n, (P9182088379946925340.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P12328189865805625200

`p?[7*15*n-52]`
-/

namespace A140851.P12328189865805625200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * (15 * n) : ℤ) - 52

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140851.P12328189865805625200

namespace A140851

/-- `p?[7*15*n-52]` -/
def P12328189865805625200.Spec : Prop :=
  ∀ n, P12328189865805625200.a n = A140851 (n + 1)

end A140851

/-! ## A140851.P9459042758543136497

`∩[A045462(n+1), A132235(n+1)]`
-/

namespace A140851.P9459042758543136497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P9459042758543136497

namespace A140851

/-- `∩[A045462(n+1), A132235(n+1)]` -/
def P9459042758543136497.Spec : Prop :=
  ∀ n, (P9459042758543136497.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P16435869912040096474

`∩[A045471(n+1), A132235(n+1)]`
-/

namespace A140851.P16435869912040096474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045471 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P16435869912040096474

namespace A140851

/-- `∩[A045471(n+1), A132235(n+1)]` -/
def P16435869912040096474.Spec : Prop :=
  ∀ n, (P16435869912040096474.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P2901598199293580682

`∩[A045462(n+1), A140655(n+1)]`
-/

namespace A140851.P2901598199293580682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P2901598199293580682

namespace A140851

/-- `∩[A045462(n+1), A140655(n+1)]` -/
def P2901598199293580682.Spec : Prop :=
  ∀ n, (P2901598199293580682.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P11045314617163079412

`∩[A045471(n+1), A140655(n+1)]`
-/

namespace A140851.P11045314617163079412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045471 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P11045314617163079412

namespace A140851

/-- `∩[A045471(n+1), A140655(n+1)]` -/
def P11045314617163079412.Spec : Prop :=
  ∀ n, (P11045314617163079412.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P16912614003836868628

`∩[A001836(n+1), A140655(n+1)]`
-/

namespace A140851.P16912614003836868628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001836 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P16912614003836868628

namespace A140851

/-- `∩[A001836(n+1), A140655(n+1)]` -/
def P16912614003836868628.Spec : Prop :=
  ∀ n, (P16912614003836868628.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P13287511559395868206

`∩[A001836(n+1), A142088(n+1)]`
-/

namespace A140851.P13287511559395868206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001836 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P13287511559395868206

namespace A140851

/-- `∩[A001836(n+1), A142088(n+1)]` -/
def P13287511559395868206.Spec : Prop :=
  ∀ n, (P13287511559395868206.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P16173578517084380152

`∩[A004622(n+1), A132235(n+1)]`
-/

namespace A140851.P16173578517084380152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004622 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P16173578517084380152

namespace A140851

/-- `∩[A004622(n+1), A132235(n+1)]` -/
def P16173578517084380152.Spec : Prop :=
  ∀ n, (P16173578517084380152.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P10310846493230688454

`∩[A004622(n+1), A140655(n+1)]`
-/

namespace A140851.P10310846493230688454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004622 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P10310846493230688454

namespace A140851

/-- `∩[A004622(n+1), A140655(n+1)]` -/
def P10310846493230688454.Spec : Prop :=
  ∀ n, (P10310846493230688454.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P1082585869509882483

`∩[A106859(n+1), A140655(n+1)]`
-/

namespace A140851.P1082585869509882483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106859 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P1082585869509882483

namespace A140851

/-- `∩[A106859(n+1), A140655(n+1)]` -/
def P1082585869509882483.Spec : Prop :=
  ∀ n, (P1082585869509882483.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P11562627905077268557

`∩[A106927(n+1), A140655(n+1)]`
-/

namespace A140851.P11562627905077268557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106927 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P11562627905077268557

namespace A140851

/-- `∩[A106927(n+1), A140655(n+1)]` -/
def P11562627905077268557.Spec : Prop :=
  ∀ n, (P11562627905077268557.a n : ℤ) = A140851 (n + 1)

end A140851

/-! ## A140851.P13692048241273904478

`∩[A106859(n+1), A142088(n+1)]`
-/

namespace A140851.P13692048241273904478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106859 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140851.P13692048241273904478

namespace A140851

/-- `∩[A106859(n+1), A142088(n+1)]` -/
def P13692048241273904478.Spec : Prop :=
  ∀ n, (P13692048241273904478.a n : ℤ) = A140851 (n + 1)

end A140851

/-!
# A140852: Primes of the form 210k + 59.

The programs for A140852, the canonical program `A140852.P12170253662013968918` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140852 has offset 1).

The definition of A140852 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5042 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140852.P12170253662013968918

`∩[A140687(n+1), A142092(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140852

/-- `∩[A140687(n+1), A142092(n+1)]` -/
def P12170253662013968918.Spec : Prop :=
  ∀ n, (P12170253662013968918.a n : ℤ) = A140852 (n + 1)

theorem P12170253662013968918.correct : P12170253662013968918.Spec := by
  intro n
  simp only [A140852, Nat.add_sub_cancel]

end A140852

/-! ## A140852.P5555787032217261158

`∩[A030433(n+1), A140687(n+1)]`
-/

namespace A140852.P5555787032217261158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140687 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P5555787032217261158

namespace A140852

/-- `∩[A030433(n+1), A140687(n+1)]` -/
def P5555787032217261158.Spec : Prop :=
  ∀ n, (P5555787032217261158.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P12244330787025895289

`∩[A030433(n+1), A141896(n+1)]`
-/

namespace A140852.P12244330787025895289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P12244330787025895289

namespace A140852

/-- `∩[A030433(n+1), A141896(n+1)]` -/
def P12244330787025895289.Spec : Prop :=
  ∀ n, (P12244330787025895289.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P11749796238036569413

`∩[A140687(n+1), A141896(n+1)]`
-/

namespace A140852.P11749796238036569413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P11749796238036569413

namespace A140852

/-- `∩[A140687(n+1), A141896(n+1)]` -/
def P11749796238036569413.Spec : Prop :=
  ∀ n, (P11749796238036569413.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P16508403888419094524

`∩[A141896(n+1), A142092(n+1)]`
-/

namespace A140852.P16508403888419094524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141896 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P16508403888419094524

namespace A140852

/-- `∩[A141896(n+1), A142092(n+1)]` -/
def P16508403888419094524.Spec : Prop :=
  ∀ n, (P16508403888419094524.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P5602244840964379571

`∩[A132236(n+1), A140687(n+1)]`
-/

namespace A140852.P5602244840964379571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140687 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P5602244840964379571

namespace A140852

/-- `∩[A132236(n+1), A140687(n+1)]` -/
def P5602244840964379571.Spec : Prop :=
  ∀ n, (P5602244840964379571.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P1888335819956701388

`∩[A132236(n+1), A141896(n+1)]`
-/

namespace A140852.P1888335819956701388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P1888335819956701388

namespace A140852

/-- `∩[A132236(n+1), A141896(n+1)]` -/
def P1888335819956701388.Spec : Prop :=
  ∀ n, (P1888335819956701388.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P3243566720480825046

`∩[A132236(n+1), A142092(n+1)]`
-/

namespace A140852.P3243566720480825046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P3243566720480825046

namespace A140852

/-- `∩[A132236(n+1), A142092(n+1)]` -/
def P3243566720480825046.Spec : Prop :=
  ∀ n, (P3243566720480825046.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P10241477475867006538

`p?[7*15*n+59]`
-/

namespace A140852.P10241477475867006538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (15 * n) + 59

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A140852.P10241477475867006538

namespace A140852

/-- `p?[7*15*n+59]` -/
def P10241477475867006538.Spec : Prop :=
  ∀ n, (P10241477475867006538.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P6680228183927599855

`record[∑{p}[7*15*n+59, #]]`
-/

namespace A140852.P6680228183927599855
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * (15 * n) + 59

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140852.P6680228183927599855

namespace A140852

/-- `record[∑{p}[7*15*n+59, #]]` -/
def P6680228183927599855.Spec : Prop :=
  ∀ n, (P6680228183927599855.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P7397911247736691362

`∩[A045425(n+1), A132236(n+1)]`
-/

namespace A140852.P7397911247736691362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132236 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P7397911247736691362

namespace A140852

/-- `∩[A045425(n+1), A132236(n+1)]` -/
def P7397911247736691362.Spec : Prop :=
  ∀ n, (P7397911247736691362.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P18123050548188572445

`∩[A045437(n+1), A132236(n+1)]`
-/

namespace A140852.P18123050548188572445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132236 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P18123050548188572445

namespace A140852

/-- `∩[A045437(n+1), A132236(n+1)]` -/
def P18123050548188572445.Spec : Prop :=
  ∀ n, (P18123050548188572445.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P9864207184129852873

`∩[A045425(n+1), A140687(n+1)]`
-/

namespace A140852.P9864207184129852873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140687 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P9864207184129852873

namespace A140852

/-- `∩[A045425(n+1), A140687(n+1)]` -/
def P9864207184129852873.Spec : Prop :=
  ∀ n, (P9864207184129852873.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P14441012711715298914

`∩[A045437(n+1), A140687(n+1)]`
-/

namespace A140852.P14441012711715298914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140687 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P14441012711715298914

namespace A140852

/-- `∩[A045437(n+1), A140687(n+1)]` -/
def P14441012711715298914.Spec : Prop :=
  ∀ n, (P14441012711715298914.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P639041765315116292

`∩[A045457(n+1), A140687(n+1)]`
-/

namespace A140852.P639041765315116292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045457 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140687 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P639041765315116292

namespace A140852

/-- `∩[A045457(n+1), A140687(n+1)]` -/
def P639041765315116292.Spec : Prop :=
  ∀ n, (P639041765315116292.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P7272468731436067863

`∩[A045457(n+1), A141896(n+1)]`
-/

namespace A140852.P7272468731436067863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045457 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P7272468731436067863

namespace A140852

/-- `∩[A045457(n+1), A141896(n+1)]` -/
def P7272468731436067863.Spec : Prop :=
  ∀ n, (P7272468731436067863.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P15003085505392978317

`∩[A132240(n+1), A141896(n+1)]`
-/

namespace A140852.P15003085505392978317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141896 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P15003085505392978317

namespace A140852

/-- `∩[A132240(n+1), A141896(n+1)]` -/
def P15003085505392978317.Spec : Prop :=
  ∀ n, (P15003085505392978317.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P5540095500856844742

`∩[A132240(n+1), A142092(n+1)]`
-/

namespace A140852.P5540095500856844742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P5540095500856844742

namespace A140852

/-- `∩[A132240(n+1), A142092(n+1)]` -/
def P5540095500856844742.Spec : Prop :=
  ∀ n, (P5540095500856844742.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P11482686264029701151

`∩[A140687(n+1), A141160(n+1)]`
-/

namespace A140852.P11482686264029701151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141160 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P11482686264029701151

namespace A140852

/-- `∩[A140687(n+1), A141160(n+1)]` -/
def P11482686264029701151.Spec : Prop :=
  ∀ n, (P11482686264029701151.a n : ℤ) = A140852 (n + 1)

end A140852

/-! ## A140852.P1758421795843066176

`∩[A140687(n+1), A141785(n+1)]`
-/

namespace A140852.P1758421795843066176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140852.P1758421795843066176

namespace A140852

/-- `∩[A140687(n+1), A141785(n+1)]` -/
def P1758421795843066176.Spec : Prop :=
  ∀ n, (P1758421795843066176.a n : ℤ) = A140852 (n + 1)

end A140852

/-!
# A140853: a(n) = prime(prime(n) - 1) - 1, where prime(n) is the n-th prime.

The programs for A140853, the canonical program `A140853.P12533604689105357758` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140853 has offset 1).

The definition of A140853 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(A000040(n+1)-1)-1` (program `A140853.P12533604689105357758`, by `A140853.P12533604689105357758.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140853.P323441421693498327

`A055003(n+1)-1`
-/

namespace A140853.P323441421693498327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055003 (n + 1) - 1

end

end A140853.P323441421693498327

namespace A140853

/-- `A055003(n+1)-1` -/
def P323441421693498327.Spec : Prop :=
  ∀ n, P323441421693498327.a n = A140853 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P323441421693498327.correct : P323441421693498327.Spec := by
  sequence_tactic Tactics.offset_window_closers [A140853] [A140853.P323441421693498327.a, A140853.P12533604689105357758.a] []

end A140853

/-! ## A140853.P12533604689105357758

`A000040(A000040(n+1)-1)-1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140853

/-- `A000040(A000040(n+1)-1)-1` -/
def P12533604689105357758.Spec : Prop :=
  ∀ n, P12533604689105357758.a n = A140853 (n + 1)

theorem P12533604689105357758.correct : P12533604689105357758.Spec := by
  intro n
  simp only [A140853, Nat.add_sub_cancel]

end A140853

/-! ## A140853.P16742908093701966271

`A275990(n+1)+A006093(n+1)`
-/

namespace A140853.P16742908093701966271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275990 (n + 1) + A006093 (n + 1)

end

end A140853.P16742908093701966271

namespace A140853

/-- `A275990(n+1)+A006093(n+1)` -/
def P16742908093701966271.Spec : Prop :=
  ∀ n, P16742908093701966271.a n = A140853 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16742908093701966271.correct : P16742908093701966271.Spec := by
  intro n
  simp only [A140853, Nat.add_sub_cancel, A140853.P16742908093701966271.a, A140853.P12533604689105357758.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A275990, A275990.P17639656408816641302.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A140853

/-! ## A140853.P2901588327594184683

`A175248(2+n)-1`
-/

namespace A140853.P2901588327594184683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175248 (2 + n) - 1

end

end A140853.P2901588327594184683

namespace A140853

/-- `A175248(2+n)-1` -/
def P2901588327594184683.Spec : Prop :=
  ∀ n, P2901588327594184683.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P13899897877799193927

`A275990(n+1)+record[A000010(n+1)]`
-/

namespace A140853.P13899897877799193927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275990 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140853.P13899897877799193927

namespace A140853

/-- `A275990(n+1)+record[A000010(n+1)]` -/
def P13899897877799193927.Spec : Prop :=
  ∀ n, P13899897877799193927.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P17639611820179160479

`A275990(n+1)+record[A285702(n+1)]`
-/

namespace A140853.P17639611820179160479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275990 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140853.P17639611820179160479

namespace A140853

/-- `A275990(n+1)+record[A285702(n+1)]` -/
def P17639611820179160479.Spec : Prop :=
  ∀ n, P17639611820179160479.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P16717353986702766251

`A156037(A156037(n+1))+char[1]`
-/

namespace A140853.P16717353986702766251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (A156037 (n + 1)).toNat + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A140853.P16717353986702766251

namespace A140853

/-- `A156037(A156037(n+1))+char[1]` -/
def P16717353986702766251.Spec : Prop :=
  ∀ n, P16717353986702766251.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P6180603555497928067

`record[A048848(n+1)-1]`
-/

namespace A140853.P6180603555497928067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048848 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140853.P6180603555497928067

namespace A140853

/-- `record[A048848(n+1)-1]` -/
def P6180603555497928067.Spec : Prop :=
  ∀ n, P6180603555497928067.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P10057004926138070276

`p?[A290641(n+1)]-1`
-/

namespace A140853.P10057004926138070276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290641 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1

end

end A140853.P10057004926138070276

namespace A140853

/-- `p?[A290641(n+1)]-1` -/
def P10057004926138070276.Spec : Prop :=
  ∀ n, P10057004926138070276.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P6609032880820605505

`p?[record[A143444(n+1)]]-1`
-/

namespace A140853.P6609032880820605505
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143444 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1

end

end A140853.P6609032880820605505

namespace A140853

/-- `p?[record[A143444(n+1)]]-1` -/
def P6609032880820605505.Spec : Prop :=
  ∀ n, P6609032880820605505.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P2216495262765194930

`A006093(A006093(n+1))`
-/

namespace A140853.P2216495262765194930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A006093 (n + 1)).toNat

end

end A140853.P2216495262765194930

namespace A140853

/-- `A006093(A006093(n+1))` -/
def P2216495262765194930.Spec : Prop :=
  ∀ n, P2216495262765194930.a n = A140853 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2216495262765194930.correct : P2216495262765194930.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140853] [A140853.P2216495262765194930.a, A140853.P12533604689105357758.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A140853

/-! ## A140853.P2549658332821539208

`A030013(A000040(n+1))`
-/

namespace A140853.P2549658332821539208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030013 (A000040 (n + 1)).toNat

end

end A140853.P2549658332821539208

namespace A140853

/-- `A030013(A000040(n+1))` -/
def P2549658332821539208.Spec : Prop :=
  ∀ n, P2549658332821539208.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P18117173624620989049

`A008578(Δ[A007504(n)])-1`
-/

namespace A140853.P18117173624620989049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (f1 (n + 1) - f1 n).toNat - 1

end

end A140853.P18117173624620989049

namespace A140853

/-- `A008578(Δ[A007504(n)])-1` -/
def P18117173624620989049.Spec : Prop :=
  ∀ n, P18117173624620989049.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P8069169832126837128

`A182986(Δ[A007504(n)])-1`
-/

namespace A140853.P8069169832126837128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (f1 (n + 1) - f1 n).toNat - 1

end

end A140853.P8069169832126837128

namespace A140853

/-- `A182986(Δ[A007504(n)])-1` -/
def P8069169832126837128.Spec : Prop :=
  ∀ n, P8069169832126837128.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P2796972587638885657

`A158611(A008864(n+1))-1`
-/

namespace A140853.P2796972587638885657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A008864 (n + 1)).toNat - 1

end

end A140853.P2796972587638885657

namespace A140853

/-- `A158611(A008864(n+1))-1` -/
def P2796972587638885657.Spec : Prop :=
  ∀ n, P2796972587638885657.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P13501835740200374057

`A008578(A008578(n+2))-1`
-/

namespace A140853.P13501835740200374057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A008578 (n + 2)).toNat - 1

end

end A140853.P13501835740200374057

namespace A140853

/-- `A008578(A008578(n+2))-1` -/
def P13501835740200374057.Spec : Prop :=
  ∀ n, P13501835740200374057.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P1604743319624284236

`A182986(A182986(n+2))-1`
-/

namespace A140853.P1604743319624284236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A182986 (n + 2)).toNat - 1

end

end A140853.P1604743319624284236

namespace A140853

/-- `A182986(A182986(n+2))-1` -/
def P1604743319624284236.Spec : Prop :=
  ∀ n, P1604743319624284236.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P3460975577195136620

`A158611(A299763(n+2))-1`
-/

namespace A140853.P3460975577195136620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A299763 (n + 2)).toNat - 1

end

end A140853.P3460975577195136620

namespace A140853

/-- `A158611(A299763(n+2))-1` -/
def P3460975577195136620.Spec : Prop :=
  ∀ n, P3460975577195136620.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P2573049584878853141

`A000010(A055003(n+1))`
-/

namespace A140853.P2573049584878853141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A055003 (n + 1)).toNat

end

end A140853.P2573049584878853141

namespace A140853

/-- `A000010(A055003(n+1))` -/
def P2573049584878853141.Spec : Prop :=
  ∀ n, P2573049584878853141.a n = A140853 (n + 1)

end A140853

/-! ## A140853.P16776596754454775073

`A066249(A037168(n+1))`
-/

namespace A140853.P16776596754454775073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066249 (A037168 (n + 1)).toNat

end

end A140853.P16776596754454775073

namespace A140853

/-- `A066249(A037168(n+1))` -/
def P16776596754454775073.Spec : Prop :=
  ∀ n, P16776596754454775073.a n = A140853 (n + 1)

end A140853

/-!
# A140854: Primes of the form 210k + 61.

The programs for A140854, the canonical program `A140854.P16545780512389553731` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140854 has offset 1).

The definition of A140854 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5002 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140854.P16545780512389553731

`∩[A140726(n+1), A142093(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140854

/-- `∩[A140726(n+1), A142093(n+1)]` -/
def P16545780512389553731.Spec : Prop :=
  ∀ n, (P16545780512389553731.a n : ℤ) = A140854 (n + 1)

theorem P16545780512389553731.correct : P16545780512389553731.Spec := by
  intro n
  simp only [A140854, Nat.add_sub_cancel]

end A140854

/-! ## A140854.P15285314052934794080

`∩[A030430(n+1), A140726(n+1)]`
-/

namespace A140854.P15285314052934794080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140726 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P15285314052934794080

namespace A140854

/-- `∩[A030430(n+1), A140726(n+1)]` -/
def P15285314052934794080.Spec : Prop :=
  ∀ n, (P15285314052934794080.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P10209001901731357083

`∩[A030430(n+1), A141897(n+1)]`
-/

namespace A140854.P10209001901731357083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P10209001901731357083

namespace A140854

/-- `∩[A030430(n+1), A141897(n+1)]` -/
def P10209001901731357083.Spec : Prop :=
  ∀ n, (P10209001901731357083.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P4313767390635351852

`∩[A140726(n+1), A141897(n+1)]`
-/

namespace A140854.P4313767390635351852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140726 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P4313767390635351852

namespace A140854

/-- `∩[A140726(n+1), A141897(n+1)]` -/
def P4313767390635351852.Spec : Prop :=
  ∀ n, (P4313767390635351852.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P7995398361658776590

`∩[A141897(n+1), A142093(n+1)]`
-/

namespace A140854.P7995398361658776590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141897 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142093 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P7995398361658776590

namespace A140854

/-- `∩[A141897(n+1), A142093(n+1)]` -/
def P7995398361658776590.Spec : Prop :=
  ∀ n, (P7995398361658776590.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P13601039419574446961

`∩[A132230(n+1), A140726(n+1)]`
-/

namespace A140854.P13601039419574446961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140726 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P13601039419574446961

namespace A140854

/-- `∩[A132230(n+1), A140726(n+1)]` -/
def P13601039419574446961.Spec : Prop :=
  ∀ n, (P13601039419574446961.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P802591452250321131

`∩[A132230(n+1), A141897(n+1)]`
-/

namespace A140854.P802591452250321131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P802591452250321131

namespace A140854

/-- `∩[A132230(n+1), A141897(n+1)]` -/
def P802591452250321131.Spec : Prop :=
  ∀ n, (P802591452250321131.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P9795332582531547560

`∩[A132230(n+1), A142093(n+1)]`
-/

namespace A140854.P9795332582531547560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142093 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P9795332582531547560

namespace A140854

/-- `∩[A132230(n+1), A142093(n+1)]` -/
def P9795332582531547560.Spec : Prop :=
  ∀ n, (P9795332582531547560.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P15230431093558034990

`p?[7*15*n-44]`
-/

namespace A140854.P15230431093558034990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * (15 * n) : ℤ) - 44

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140854.P15230431093558034990

namespace A140854

/-- `p?[7*15*n-44]` -/
def P15230431093558034990.Spec : Prop :=
  ∀ n, P15230431093558034990.a n = A140854 (n + 1)

end A140854

/-! ## A140854.P13590909628775289559

`∩[A045458(n+1), A132230(n+1)]`
-/

namespace A140854.P13590909628775289559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045458 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P13590909628775289559

namespace A140854

/-- `∩[A045458(n+1), A132230(n+1)]` -/
def P13590909628775289559.Spec : Prop :=
  ∀ n, (P13590909628775289559.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P9793040910007825362

`∩[A045458(n+1), A140726(n+1)]`
-/

namespace A140854.P9793040910007825362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045458 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140726 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P9793040910007825362

namespace A140854

/-- `∩[A045458(n+1), A140726(n+1)]` -/
def P9793040910007825362.Spec : Prop :=
  ∀ n, (P9793040910007825362.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P2696525729633263439

`∩[A045447(n+1), A132230(n+1)]`
-/

namespace A140854.P2696525729633263439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P2696525729633263439

namespace A140854

/-- `∩[A045447(n+1), A132230(n+1)]` -/
def P2696525729633263439.Spec : Prop :=
  ∀ n, (P2696525729633263439.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P4813172778740427090

`∩[A045447(n+1), A140726(n+1)]`
-/

namespace A140854.P4813172778740427090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045447 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140726 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P4813172778740427090

namespace A140854

/-- `∩[A045447(n+1), A140726(n+1)]` -/
def P4813172778740427090.Spec : Prop :=
  ∀ n, (P4813172778740427090.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P2334213020429535641

`∩[A089721(n+1), A140726(n+1)]`
-/

namespace A140854.P2334213020429535641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089721 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140726 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P2334213020429535641

namespace A140854

/-- `∩[A089721(n+1), A140726(n+1)]` -/
def P2334213020429535641.Spec : Prop :=
  ∀ n, (P2334213020429535641.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P10987531360510827574

`∩[A089721(n+1), A141897(n+1)]`
-/

namespace A140854.P10987531360510827574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089721 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P10987531360510827574

namespace A140854

/-- `∩[A089721(n+1), A141897(n+1)]` -/
def P10987531360510827574.Spec : Prop :=
  ∀ n, (P10987531360510827574.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P12781316126365487239

`∩[A140726(n+1), A243174(n+1)]`
-/

namespace A140854.P12781316126365487239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140726 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P12781316126365487239

namespace A140854

/-- `∩[A140726(n+1), A243174(n+1)]` -/
def P12781316126365487239.Spec : Prop :=
  ∀ n, (P12781316126365487239.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P15883515374225582798

`∩[A142093(n+1), A243174(n+1)]`
-/

namespace A140854.P15883515374225582798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142093 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P15883515374225582798

namespace A140854

/-- `∩[A142093(n+1), A243174(n+1)]` -/
def P15883515374225582798.Spec : Prop :=
  ∀ n, (P15883515374225582798.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P5734502368193764034

`∩[A140726(n+1), A179446(n+1)]`
-/

namespace A140854.P5734502368193764034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140726 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P5734502368193764034

namespace A140854

/-- `∩[A140726(n+1), A179446(n+1)]` -/
def P5734502368193764034.Spec : Prop :=
  ∀ n, (P5734502368193764034.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P4266906586184767681

`∩[A141897(n+1), A179446(n+1)]`
-/

namespace A140854.P4266906586184767681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141897 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179446 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P4266906586184767681

namespace A140854

/-- `∩[A141897(n+1), A179446(n+1)]` -/
def P4266906586184767681.Spec : Prop :=
  ∀ n, (P4266906586184767681.a n : ℤ) = A140854 (n + 1)

end A140854

/-! ## A140854.P2000945751559835964

`∩[A033212(n+1), A140726(n+1)]`
-/

namespace A140854.P2000945751559835964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140726 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140854.P2000945751559835964

namespace A140854

/-- `∩[A033212(n+1), A140726(n+1)]` -/
def P2000945751559835964.Spec : Prop :=
  ∀ n, (P2000945751559835964.a n : ℤ) = A140854 (n + 1)

end A140854

/-!
# A140855: Primes of the form 210k + 67.

The programs for A140855, the canonical program `A140855.P12155307500454723385` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140855 has offset 1).

The definition of A140855 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4991 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140855.P12155307500454723385

`∩[A140731(n+1), A142097(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140855

/-- `∩[A140731(n+1), A142097(n+1)]` -/
def P12155307500454723385.Spec : Prop :=
  ∀ n, (P12155307500454723385.a n : ℤ) = A140855 (n + 1)

theorem P12155307500454723385.correct : P12155307500454723385.Spec := by
  intro n
  simp only [A140855, Nat.add_sub_cancel]

end A140855

/-! ## A140855.P11024866471792896417

`∩[A030432(n+1), A140731(n+1)]`
-/

namespace A140855.P11024866471792896417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P11024866471792896417

namespace A140855

/-- `∩[A030432(n+1), A140731(n+1)]` -/
def P11024866471792896417.Spec : Prop :=
  ∀ n, (P11024866471792896417.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P12113791668105842901

`∩[A030432(n+1), A141889(n+1)]`
-/

namespace A140855.P12113791668105842901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141889 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P12113791668105842901

namespace A140855

/-- `∩[A030432(n+1), A141889(n+1)]` -/
def P12113791668105842901.Spec : Prop :=
  ∀ n, (P12113791668105842901.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P8296427865438889096

`∩[A140731(n+1), A141889(n+1)]`
-/

namespace A140855.P8296427865438889096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140731 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141889 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P8296427865438889096

namespace A140855

/-- `∩[A140731(n+1), A141889(n+1)]` -/
def P8296427865438889096.Spec : Prop :=
  ∀ n, (P8296427865438889096.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P11620932032273245811

`∩[A141889(n+1), A142097(n+1)]`
-/

namespace A140855.P11620932032273245811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141889 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142097 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P11620932032273245811

namespace A140855

/-- `∩[A141889(n+1), A142097(n+1)]` -/
def P11620932032273245811.Spec : Prop :=
  ∀ n, (P11620932032273245811.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P2055802265702437871

`∩[A132231(n+1), A140731(n+1)]`
-/

namespace A140855.P2055802265702437871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P2055802265702437871

namespace A140855

/-- `∩[A132231(n+1), A140731(n+1)]` -/
def P2055802265702437871.Spec : Prop :=
  ∀ n, (P2055802265702437871.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P7062547823776593849

`∩[A132231(n+1), A141889(n+1)]`
-/

namespace A140855.P7062547823776593849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141889 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P7062547823776593849

namespace A140855

/-- `∩[A132231(n+1), A141889(n+1)]` -/
def P7062547823776593849.Spec : Prop :=
  ∀ n, (P7062547823776593849.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P13514026541437873072

`∩[A132231(n+1), A142097(n+1)]`
-/

namespace A140855.P13514026541437873072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142097 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P13514026541437873072

namespace A140855

/-- `∩[A132231(n+1), A142097(n+1)]` -/
def P13514026541437873072.Spec : Prop :=
  ∀ n, (P13514026541437873072.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P4372563414126093356

`p?[7*15*n-38]`
-/

namespace A140855.P4372563414126093356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * (15 * n) : ℤ) - 38

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140855.P4372563414126093356

namespace A140855

/-- `p?[7*15*n-38]` -/
def P4372563414126093356.Spec : Prop :=
  ∀ n, P4372563414126093356.a n = A140855 (n + 1)

end A140855

/-! ## A140855.P9376522793551011842

`∩[A045471(n+1), A132231(n+1)]`
-/

namespace A140855.P9376522793551011842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045471 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132231 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P9376522793551011842

namespace A140855

/-- `∩[A045471(n+1), A132231(n+1)]` -/
def P9376522793551011842.Spec : Prop :=
  ∀ n, (P9376522793551011842.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P3244114512554772289

`∩[A045462(n+1), A140731(n+1)]`
-/

namespace A140855.P3244114512554772289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P3244114512554772289

namespace A140855

/-- `∩[A045462(n+1), A140731(n+1)]` -/
def P3244114512554772289.Spec : Prop :=
  ∀ n, (P3244114512554772289.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P5677576420081424204

`∩[A045471(n+1), A140731(n+1)]`
-/

namespace A140855.P5677576420081424204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045471 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P5677576420081424204

namespace A140855

/-- `∩[A045471(n+1), A140731(n+1)]` -/
def P5677576420081424204.Spec : Prop :=
  ∀ n, (P5677576420081424204.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P588661451912192573

`∩[A004622(n+1), A132231(n+1)]`
-/

namespace A140855.P588661451912192573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004622 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132231 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P588661451912192573

namespace A140855

/-- `∩[A004622(n+1), A132231(n+1)]` -/
def P588661451912192573.Spec : Prop :=
  ∀ n, (P588661451912192573.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P11533938194172384222

`∩[A004622(n+1), A140731(n+1)]`
-/

namespace A140855.P11533938194172384222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004622 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P11533938194172384222

namespace A140855

/-- `∩[A004622(n+1), A140731(n+1)]` -/
def P11533938194172384222.Spec : Prop :=
  ∀ n, (P11533938194172384222.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P501508983269180473

`∩[A067826(n+1), A140731(n+1)]`
-/

namespace A140855.P501508983269180473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P501508983269180473

namespace A140855

/-- `∩[A067826(n+1), A140731(n+1)]` -/
def P501508983269180473.Spec : Prop :=
  ∀ n, (P501508983269180473.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P132185564531536399

`∩[A139492(n+1), A140731(n+1)]`
-/

namespace A140855.P132185564531536399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P132185564531536399

namespace A140855

/-- `∩[A139492(n+1), A140731(n+1)]` -/
def P132185564531536399.Spec : Prop :=
  ∀ n, (P132185564531536399.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P18362912474798904845

`∩[A139492(n+1), A142097(n+1)]`
-/

namespace A140855.P18362912474798904845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142097 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P18362912474798904845

namespace A140855

/-- `∩[A139492(n+1), A142097(n+1)]` -/
def P18362912474798904845.Spec : Prop :=
  ∀ n, (P18362912474798904845.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P5575022663445153164

`∩[A132237(n+1), A141889(n+1)]`
-/

namespace A140855.P5575022663445153164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132237 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141889 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P5575022663445153164

namespace A140855

/-- `∩[A132237(n+1), A141889(n+1)]` -/
def P5575022663445153164.Spec : Prop :=
  ∀ n, (P5575022663445153164.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P7351735600052657742

`∩[A132237(n+1), A142097(n+1)]`
-/

namespace A140855.P7351735600052657742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132237 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142097 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P7351735600052657742

namespace A140855

/-- `∩[A132237(n+1), A142097(n+1)]` -/
def P7351735600052657742.Spec : Prop :=
  ∀ n, (P7351735600052657742.a n : ℤ) = A140855 (n + 1)

end A140855

/-! ## A140855.P6359816130773498500

`∩[A045357(n+1), A140731(n+1)]`
-/

namespace A140855.P6359816130773498500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045357 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140731 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140855.P6359816130773498500

namespace A140855

/-- `∩[A045357(n+1), A140731(n+1)]` -/
def P6359816130773498500.Spec : Prop :=
  ∀ n, (P6359816130773498500.a n : ℤ) = A140855 (n + 1)

end A140855

/-!
# A140856: Primes of the form 210n+71.

The programs for A140856, the canonical program `A140856.P9183042723212956771` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140856 has offset 1).

The definition of A140856 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2506 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140856.P2597278562118827893

`∩[A140732(n+1), A142076(n+1)]`
-/

namespace A140856.P2597278562118827893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140732 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142076 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P2597278562118827893

namespace A140856

/-- `∩[A140732(n+1), A142076(n+1)]` -/
def P2597278562118827893.Spec : Prop :=
  ∀ n, (P2597278562118827893.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P6039128740270140668

`∩[A030430(n+1), A140732(n+1)]`
-/

namespace A140856.P6039128740270140668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140732 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P6039128740270140668

namespace A140856

/-- `∩[A030430(n+1), A140732(n+1)]` -/
def P6039128740270140668.Spec : Prop :=
  ∀ n, (P6039128740270140668.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P9183042723212956771

`∩[A089720(n+1), A140732(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140856

/-- `∩[A089720(n+1), A140732(n+1)]` -/
def P9183042723212956771.Spec : Prop :=
  ∀ n, (P9183042723212956771.a n : ℤ) = A140856 (n + 1)

theorem P9183042723212956771.correct : P9183042723212956771.Spec := by
  intro n
  simp only [A140856, Nat.add_sub_cancel]

end A140856

/-! ## A140856.P7202331963257490966

`∩[A030430(n+1), A141891(n+1)]`
-/

namespace A140856.P7202331963257490966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P7202331963257490966

namespace A140856

/-- `∩[A030430(n+1), A141891(n+1)]` -/
def P7202331963257490966.Spec : Prop :=
  ∀ n, (P7202331963257490966.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P12288887062334638851

`∩[A089720(n+1), A141891(n+1)]`
-/

namespace A140856.P12288887062334638851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089720 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P12288887062334638851

namespace A140856

/-- `∩[A089720(n+1), A141891(n+1)]` -/
def P12288887062334638851.Spec : Prop :=
  ∀ n, (P12288887062334638851.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P11461987091169069180

`∩[A111092(n+1), A141891(n+1)]`
-/

namespace A140856.P11461987091169069180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P11461987091169069180

namespace A140856

/-- `∩[A111092(n+1), A141891(n+1)]` -/
def P11461987091169069180.Spec : Prop :=
  ∀ n, (P11461987091169069180.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P5636792054568828044

`∩[A140732(n+1), A141891(n+1)]`
-/

namespace A140856.P5636792054568828044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140732 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P5636792054568828044

namespace A140856

/-- `∩[A140732(n+1), A141891(n+1)]` -/
def P5636792054568828044.Spec : Prop :=
  ∀ n, (P5636792054568828044.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P3470839048048453828

`∩[A141891(n+1), A142076(n+1)]`
-/

namespace A140856.P3470839048048453828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142076 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P3470839048048453828

namespace A140856

/-- `∩[A141891(n+1), A142076(n+1)]` -/
def P3470839048048453828.Spec : Prop :=
  ∀ n, (P3470839048048453828.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P9032094572685467591

`∩[A111092(n+1), A132232(n+1)]`
-/

namespace A140856.P9032094572685467591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P9032094572685467591

namespace A140856

/-- `∩[A111092(n+1), A132232(n+1)]` -/
def P9032094572685467591.Spec : Prop :=
  ∀ n, (P9032094572685467591.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P10004659274443525755

`∩[A132232(n+1), A140732(n+1)]`
-/

namespace A140856.P10004659274443525755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140732 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P10004659274443525755

namespace A140856

/-- `∩[A132232(n+1), A140732(n+1)]` -/
def P10004659274443525755.Spec : Prop :=
  ∀ n, (P10004659274443525755.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P8063447516490256011

`∩[A132232(n+1), A141891(n+1)]`
-/

namespace A140856.P8063447516490256011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P8063447516490256011

namespace A140856

/-- `∩[A132232(n+1), A141891(n+1)]` -/
def P8063447516490256011.Spec : Prop :=
  ∀ n, (P8063447516490256011.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P15271683270490983006

`∩[A132232(n+1), A142076(n+1)]`
-/

namespace A140856.P15271683270490983006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142076 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P15271683270490983006

namespace A140856

/-- `∩[A132232(n+1), A142076(n+1)]` -/
def P15271683270490983006.Spec : Prop :=
  ∀ n, (P15271683270490983006.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P4083794326077572609

`p?[7*15*n-34]`
-/

namespace A140856.P4083794326077572609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * (15 * n) : ℤ) - 34

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140856.P4083794326077572609

namespace A140856

/-- `p?[7*15*n-34]` -/
def P4083794326077572609.Spec : Prop :=
  ∀ n, P4083794326077572609.a n = A140856 (n + 1)

end A140856

/-! ## A140856.P8727318493954074271

`∩[A045465(n+1), A132232(n+1)]`
-/

namespace A140856.P8727318493954074271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045465 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P8727318493954074271

namespace A140856

/-- `∩[A045465(n+1), A132232(n+1)]` -/
def P8727318493954074271.Spec : Prop :=
  ∀ n, (P8727318493954074271.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P16053575884202846596

`∩[A045465(n+1), A140732(n+1)]`
-/

namespace A140856.P16053575884202846596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045465 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140732 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P16053575884202846596

namespace A140856

/-- `∩[A045465(n+1), A140732(n+1)]` -/
def P16053575884202846596.Spec : Prop :=
  ∀ n, (P16053575884202846596.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P11031314092762027233

`∩[A132232(n+1), A140444(n+1)]`
-/

namespace A140856.P11031314092762027233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140444 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P11031314092762027233

namespace A140856

/-- `∩[A132232(n+1), A140444(n+1)]` -/
def P11031314092762027233.Spec : Prop :=
  ∀ n, (P11031314092762027233.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P11479846381429301869

`∩[A140444(n+1), A140732(n+1)]`
-/

namespace A140856.P11479846381429301869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140444 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140732 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P11479846381429301869

namespace A140856

/-- `∩[A140444(n+1), A140732(n+1)]` -/
def P11479846381429301869.Spec : Prop :=
  ∀ n, (P11479846381429301869.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P1189188260597869930

`∩[A132232(n+1), A216145(n+1)]`
-/

namespace A140856.P1189188260597869930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132232 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P1189188260597869930

namespace A140856

/-- `∩[A132232(n+1), A216145(n+1)]` -/
def P1189188260597869930.Spec : Prop :=
  ∀ n, (P1189188260597869930.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P8222011275432222109

`∩[A140732(n+1), A216145(n+1)]`
-/

namespace A140856.P8222011275432222109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140732 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P8222011275432222109

namespace A140856

/-- `∩[A140732(n+1), A216145(n+1)]` -/
def P8222011275432222109.Spec : Prop :=
  ∀ n, (P8222011275432222109.a n : ℤ) = A140856 (n + 1)

end A140856

/-! ## A140856.P5642962772411303479

`∩[A141891(n+1), A216145(n+1)]`
-/

namespace A140856.P5642962772411303479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141891 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140856.P5642962772411303479

namespace A140856

/-- `∩[A141891(n+1), A216145(n+1)]` -/
def P5642962772411303479.Spec : Prop :=
  ∀ n, (P5642962772411303479.a n : ℤ) = A140856 (n + 1)

end A140856

/-!
# A140857: Primes of the form 210k + 73.

The programs for A140857, the canonical program `A140857.P17096779143594867496` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140857 has offset 1).

The definition of A140857 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4988 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140857.P17096779143594867496

`∩[A140742(n+1), A142078(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140857

/-- `∩[A140742(n+1), A142078(n+1)]` -/
def P17096779143594867496.Spec : Prop :=
  ∀ n, (P17096779143594867496.a n : ℤ) = A140857 (n + 1)

theorem P17096779143594867496.correct : P17096779143594867496.Spec := by
  intro n
  simp only [A140857, Nat.add_sub_cancel]

end A140857

/-! ## A140857.P12343089060263796941

`∩[A030431(n+1), A140742(n+1)]`
-/

namespace A140857.P12343089060263796941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140742 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P12343089060263796941

namespace A140857

/-- `∩[A030431(n+1), A140742(n+1)]` -/
def P12343089060263796941.Spec : Prop :=
  ∀ n, (P12343089060263796941.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P11623545959662908449

`∩[A030431(n+1), A141892(n+1)]`
-/

namespace A140857.P11623545959662908449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141892 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P11623545959662908449

namespace A140857

/-- `∩[A030431(n+1), A141892(n+1)]` -/
def P11623545959662908449.Spec : Prop :=
  ∀ n, (P11623545959662908449.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P11909523880497331163

`∩[A140742(n+1), A141892(n+1)]`
-/

namespace A140857.P11909523880497331163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140742 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141892 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P11909523880497331163

namespace A140857

/-- `∩[A140742(n+1), A141892(n+1)]` -/
def P11909523880497331163.Spec : Prop :=
  ∀ n, (P11909523880497331163.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P2993469416071493106

`∩[A141892(n+1), A142078(n+1)]`
-/

namespace A140857.P2993469416071493106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141892 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142078 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P2993469416071493106

namespace A140857

/-- `∩[A141892(n+1), A142078(n+1)]` -/
def P2993469416071493106.Spec : Prop :=
  ∀ n, (P2993469416071493106.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P3288127341639464628

`∩[A132233(n+1), A140742(n+1)]`
-/

namespace A140857.P3288127341639464628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140742 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P3288127341639464628

namespace A140857

/-- `∩[A132233(n+1), A140742(n+1)]` -/
def P3288127341639464628.Spec : Prop :=
  ∀ n, (P3288127341639464628.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P15923644284788588754

`∩[A132233(n+1), A141892(n+1)]`
-/

namespace A140857.P15923644284788588754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141892 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P15923644284788588754

namespace A140857

/-- `∩[A132233(n+1), A141892(n+1)]` -/
def P15923644284788588754.Spec : Prop :=
  ∀ n, (P15923644284788588754.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P16872563908643452679

`∩[A132233(n+1), A142078(n+1)]`
-/

namespace A140857.P16872563908643452679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142078 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P16872563908643452679

namespace A140857

/-- `∩[A132233(n+1), A142078(n+1)]` -/
def P16872563908643452679.Spec : Prop :=
  ∀ n, (P16872563908643452679.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P8943115085043325044

`p?[7*15*n-32]`
-/

namespace A140857.P8943115085043325044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * (15 * n) : ℤ) - 32

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A140857.P8943115085043325044

namespace A140857

/-- `p?[7*15*n-32]` -/
def P8943115085043325044.Spec : Prop :=
  ∀ n, P8943115085043325044.a n = A140857 (n + 1)

end A140857

/-! ## A140857.P13166062607755364105

`∩[A132233(n+1), A216145(n+1)]`
-/

namespace A140857.P13166062607755364105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P13166062607755364105

namespace A140857

/-- `∩[A132233(n+1), A216145(n+1)]` -/
def P13166062607755364105.Spec : Prop :=
  ∀ n, (P13166062607755364105.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P3668740326850069870

`∩[A140742(n+1), A216145(n+1)]`
-/

namespace A140857.P3668740326850069870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140742 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P3668740326850069870

namespace A140857

/-- `∩[A140742(n+1), A216145(n+1)]` -/
def P3668740326850069870.Spec : Prop :=
  ∀ n, (P3668740326850069870.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P9809544411654937206

`∩[A141892(n+1), A216145(n+1)]`
-/

namespace A140857.P9809544411654937206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141892 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216145 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P9809544411654937206

namespace A140857

/-- `∩[A141892(n+1), A216145(n+1)]` -/
def P9809544411654937206.Spec : Prop :=
  ∀ n, (P9809544411654937206.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P14070069142759072658

`∩[A045425(n+1), A132233(n+1)]`
-/

namespace A140857.P14070069142759072658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P14070069142759072658

namespace A140857

/-- `∩[A045425(n+1), A132233(n+1)]` -/
def P14070069142759072658.Spec : Prop :=
  ∀ n, (P14070069142759072658.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P4670398603958973724

`∩[A045437(n+1), A132233(n+1)]`
-/

namespace A140857.P4670398603958973724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P4670398603958973724

namespace A140857

/-- `∩[A045437(n+1), A132233(n+1)]` -/
def P4670398603958973724.Spec : Prop :=
  ∀ n, (P4670398603958973724.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P11772807370390550094

`∩[A045425(n+1), A140742(n+1)]`
-/

namespace A140857.P11772807370390550094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140742 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P11772807370390550094

namespace A140857

/-- `∩[A045425(n+1), A140742(n+1)]` -/
def P11772807370390550094.Spec : Prop :=
  ∀ n, (P11772807370390550094.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P2408288804279613147

`∩[A045437(n+1), A140742(n+1)]`
-/

namespace A140857.P2408288804279613147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140742 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P2408288804279613147

namespace A140857

/-- `∩[A045437(n+1), A140742(n+1)]` -/
def P2408288804279613147.Spec : Prop :=
  ∀ n, (P2408288804279613147.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P7453603370993041402

`∩[A067826(n+1), A142078(n+1)]`
-/

namespace A140857.P7453603370993041402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142078 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P7453603370993041402

namespace A140857

/-- `∩[A067826(n+1), A142078(n+1)]` -/
def P7453603370993041402.Spec : Prop :=
  ∀ n, (P7453603370993041402.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P2915214989472574066

`∩[A045414(n+1), A140742(n+1)]`
-/

namespace A140857.P2915214989472574066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140742 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P2915214989472574066

namespace A140857

/-- `∩[A045414(n+1), A140742(n+1)]` -/
def P2915214989472574066.Spec : Prop :=
  ∀ n, (P2915214989472574066.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P7307780239025341510

`∩[A045414(n+1), A141892(n+1)]`
-/

namespace A140857.P7307780239025341510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141892 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P7307780239025341510

namespace A140857

/-- `∩[A045414(n+1), A141892(n+1)]` -/
def P7307780239025341510.Spec : Prop :=
  ∀ n, (P7307780239025341510.a n : ℤ) = A140857 (n + 1)

end A140857

/-! ## A140857.P6833951543672683950

`∩[A106878(n+1), A140742(n+1)]`
-/

namespace A140857.P6833951543672683950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140742 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A140857.P6833951543672683950

namespace A140857

/-- `∩[A106878(n+1), A140742(n+1)]` -/
def P6833951543672683950.Spec : Prop :=
  ∀ n, (P6833951543672683950.a n : ℤ) = A140857 (n + 1)

end A140857

/-!
# A140863: Odd numbers k such that sigma(m) = 2m+k has a solution in m, where sigma is the sum-of-divisors function A000203.

The programs for A140863, there is no canonical definition to state claims against.
-/

/-! ## A140863.P2413204047198438353

`lt[acot(A082731(n)), A000035(n)]`
-/

namespace A140863.P2413204047198438353
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A082731 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A140863.P2413204047198438353

/-! ## A140863.P14648719870594788880

`A054024(A380866(n+1))`
-/

namespace A140863.P14648719870594788880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054024 (A380866 (n + 1)).toNat

end

end A140863.P14648719870594788880

/-! ## A140863.P9699644117146822340

`eq[A003982(A082731(n)), A035363(n)]`
-/

namespace A140863.P9699644117146822340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 (A082731 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A140863.P9699644117146822340

/-! ## A140863.P13522390097041047751

`eq[A036987(A082731(n)), A059841(n)]`
-/

namespace A140863.P13522390097041047751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A082731 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A140863.P13522390097041047751

/-!
# A140864: Smallest odd number with same number of divisors as 3*a(n-1).

The programs for A140864, there is no canonical definition to state claims against.
-/

/-! ## A140864.P5166477993046722728

`A038547(A000005(3*a(n-1)))` with `a(0)=1`
-/

namespace A140864.P5166477993046722728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038547 (A000005 (3 * a (n - 1)).toNat).toNat

end

end A140864.P5166477993046722728

/-! ## A140864.P10722503070634525908

`A053624(lt[A343097(2*(n+2)), A183992(3*n+1)])`
-/

namespace A140864.P10722503070634525908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343097 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183992 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053624 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A140864.P10722503070634525908

/-! ## A140864.P14488318954760587700

`A119239(∑[A339780(n)!])`
-/

namespace A140864.P14488318954760587700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A339780 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119239 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A140864.P14488318954760587700

/-! ## A140864.P7639923960345295555

`record[A000265(A307763(n+1)/2)]`
-/

namespace A140864.P7639923960345295555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (SequenceMachineLib.roundAway ((A307763 (n + 1) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140864.P7639923960345295555

/-!
# A140865: Square array read by upward antidiagonals. Modified Redheffer matrix for which the first 6 values of A008683 are given as determinants of T(n,k).

The programs for A140865, there is no canonical definition to state claims against.
-/

/-! ## A140865.P12611119965404181819

`A057944(A130191(n)+1)%3`
-/

namespace A140865.P12611119965404181819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A057944 (A130191 n + 1).toNat) 3

end

end A140865.P12611119965404181819

/-! ## A140865.P7552603517051208795

`A010054(and(A291063(n+2), A330964(n)))`
-/

namespace A140865.P7552603517051208795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (Int.land (A291063 (n + 2)) (A330964 n)).toNat

end

end A140865.P7552603517051208795

/-! ## A140865.P15261820798324502138

`A266502(A062503(n+1)*A132896(n))`
-/

namespace A140865.P15261820798324502138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266502 (A062503 (n + 1) * A132896 n).toNat

end

end A140865.P15261820798324502138

/-! ## A140865.P8382556685228790470

`A051731(lcm(A000005(n+1), A153479(n)))`
-/

namespace A140865.P8382556685228790470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (Int.lcm (A000005 (n + 1)) (A153479 n))

end

end A140865.P8382556685228790470

/-! ## A140865.P8729511553850716923

`A100204(A309010(n+1))`
-/

namespace A140865.P8729511553850716923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100204 (A309010 (n + 1)).toNat

end

end A140865.P8729511553850716923

/-!
# A140866: Number of Niven numbers <= 10^n.

The programs for A140866, there is no canonical definition to state claims against.
-/

/-! ## A140866.P487719382937386531

`∑[A066008(n+1)]+1`
-/

namespace A140866.P487719382937386531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066008 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A140866.P487719382937386531

/-!
# A140868: a(n) = floor(floor(n*alpha)*alpha) where alpha = 1+sqrt(2) = A014176.

The programs for A140868, the canonical program `A140868.P7032624597065670371` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140868 has offset 1).

The definition of A140868 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140868.P4604587924346903934

`floor((1+sqrt(2))*floor((n+1)*(1+sqrt(2))))`
-/

namespace A140868.P4604587924346903934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + Real.sqrt (2 : ℝ)) * (⌊(n + 1 : ℝ) * (1 + Real.sqrt (2 : ℝ))⌋ : ℝ)⌋

end

end A140868.P4604587924346903934

namespace A140868

/-- `floor((1+sqrt(2))*floor((n+1)*(1+sqrt(2))))` -/
def P4604587924346903934.Spec : Prop :=
  ∀ n, P4604587924346903934.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P7032624597065670371

`A003151(A003151(n+1))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140868

/-- `A003151(A003151(n+1))` -/
def P7032624597065670371.Spec : Prop :=
  ∀ n, P7032624597065670371.a n = A140868 (n + 1)

theorem P7032624597065670371.correct : P7032624597065670371.Spec := by
  intro n
  simp only [A140868, Nat.add_sub_cancel]

end A140868

/-! ## A140868.P4754510826725215606

`A098021(1+n)-1`
-/

namespace A140868.P4754510826725215606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098021 (1 + n) - 1

end

end A140868.P4754510826725215606

namespace A140868

/-- `A098021(1+n)-1` -/
def P4754510826725215606.Spec : Prop :=
  ∀ n, P4754510826725215606.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P10388243389800893860

`A022804(n+1)+n`
-/

namespace A140868.P10388243389800893860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022804 (n + 1) + (n : ℤ)

end

end A140868.P10388243389800893860

namespace A140868

/-- `A022804(n+1)+n` -/
def P10388243389800893860.Spec : Prop :=
  ∀ n, P10388243389800893860.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P18107970066615240476

`A286690(n+1)-(n+1)`
-/

namespace A140868.P18107970066615240476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286690 (n + 1) - (n + 1 : ℤ)

end

end A140868.P18107970066615240476

namespace A140868

/-- `A286690(n+1)-(n+1)` -/
def P18107970066615240476.Spec : Prop :=
  ∀ n, P18107970066615240476.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P60609168632349609

`A286927(n+1)-(n+2)`
-/

namespace A140868.P60609168632349609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286927 (n + 1) - (n + 2 : ℤ)

end

end A140868.P60609168632349609

namespace A140868

/-- `A286927(n+1)-(n+2)` -/
def P60609168632349609.Spec : Prop :=
  ∀ n, P60609168632349609.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P7688305380812734593

`2*A003151(n+1)+n`
-/

namespace A140868.P7688305380812734593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003151 (n + 1) + (n : ℤ)

end

end A140868.P7688305380812734593

namespace A140868

/-- `2*A003151(n+1)+n` -/
def P7688305380812734593.Spec : Prop :=
  ∀ n, P7688305380812734593.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P11218270688183327810

`2*A184922(n+1)-n`
-/

namespace A140868.P11218270688183327810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A184922 (n + 1) - (n : ℤ)

end

end A140868.P11218270688183327810

namespace A140868

/-- `2*A184922(n+1)-n` -/
def P11218270688183327810.Spec : Prop :=
  ∀ n, P11218270688183327810.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P15482991456469911966

`A189380(n+1)+Δ[n²]`
-/

namespace A140868.P15482991456469911966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189380 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A140868.P15482991456469911966

namespace A140868

/-- `A189380(n+1)+Δ[n²]` -/
def P15482991456469911966.Spec : Prop :=
  ∀ n, P15482991456469911966.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P1404613071802147838

`2*(A001952(n+1)-1)-n`
-/

namespace A140868.P1404613071802147838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A001952 (n + 1) - 1) - (n : ℤ)

end

end A140868.P1404613071802147838

namespace A140868

/-- `2*(A001952(n+1)-1)-n` -/
def P1404613071802147838.Spec : Prop :=
  ∀ n, P1404613071802147838.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P674016054788072279

`A000027(2*comp[floor(n/sqrt(2))+n]+n)`
-/

namespace A140868.P674016054788072279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.sqrt (2 : ℝ)⌋ + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + n)

end

end A140868.P674016054788072279

namespace A140868

/-- `A000027(2*comp[floor(n/sqrt(2))+n]+n)` -/
def P674016054788072279.Spec : Prop :=
  ∀ n, P674016054788072279.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P11590471779754016221

`A286905(n+1)+A004767(n)`
-/

namespace A140868.P11590471779754016221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286905 (n + 1) + A004767 n

end

end A140868.P11590471779754016221

namespace A140868

/-- `A286905(n+1)+A004767(n)` -/
def P11590471779754016221.Spec : Prop :=
  ∀ n, P11590471779754016221.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P14071608650676048879

`A286909(n+1)+A016789(n)`
-/

namespace A140868.P14071608650676048879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286909 (n + 1) + A016789 n

end

end A140868.P14071608650676048879

namespace A140868

/-- `A286909(n+1)+A016789(n)` -/
def P14071608650676048879.Spec : Prop :=
  ∀ n, P14071608650676048879.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P6345563014451275298

`A004771(n)-A286806(n+1)`
-/

namespace A140868.P6345563014451275298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004771 n - A286806 (n + 1)

end

end A140868.P6345563014451275298

namespace A140868

/-- `A004771(n)-A286806(n+1)` -/
def P6345563014451275298.Spec : Prop :=
  ∀ n, P6345563014451275298.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P9624381061182108792

`A286923(n+1)+A001951(n+1)`
-/

namespace A140868.P9624381061182108792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286923 (n + 1) + A001951 (n + 1)

end

end A140868.P9624381061182108792

namespace A140868

/-- `A286923(n+1)+A001951(n+1)` -/
def P9624381061182108792.Spec : Prop :=
  ∀ n, P9624381061182108792.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P1728992655748382080

`A188039(n+2)-3`
-/

namespace A140868.P1728992655748382080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188039 (n + 2) - 3

end

end A140868.P1728992655748382080

namespace A140868

/-- `A188039(n+2)-3` -/
def P1728992655748382080.Spec : Prop :=
  ∀ n, P1728992655748382080.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P8975032574021524016

`A341239(A081477(n+1))`
-/

namespace A140868.P8975032574021524016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341239 (A081477 (n + 1)).toNat

end

end A140868.P8975032574021524016

namespace A140868

/-- `A341239(A081477(n+1))` -/
def P8975032574021524016.Spec : Prop :=
  ∀ n, P8975032574021524016.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P12968082593119099149

`A187973(Δ[n²])+1`
-/

namespace A140868.P12968082593119099149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187973 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A140868.P12968082593119099149

namespace A140868

/-- `A187973(Δ[n²])+1` -/
def P12968082593119099149.Spec : Prop :=
  ∀ n, P12968082593119099149.a n = A140868 (n + 1)

end A140868

/-! ## A140868.P7805548250967089801

`A189457(2*(n+1))-1`
-/

namespace A140868.P7805548250967089801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189457 (2 * (n + 1)) - 1

end

end A140868.P7805548250967089801

namespace A140868

/-- `A189457(2*(n+1))-1` -/
def P7805548250967089801.Spec : Prop :=
  ∀ n, P7805548250967089801.a n = A140868 (n + 1)

end A140868

/-!
# A140869: Triangle read by rows where T(m,n) = floor((2mn+m+n-2)/2), m >= n >= 1.

The programs for A140869, the canonical program `A140869.P3370632073201460038` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140869 has offset 1).

The definition of A140869 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5050 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140869.P11511024769946721468

`A144652(1+n)-1`
-/

namespace A140869.P11511024769946721468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144652 (1 + n) - 1

end

end A140869.P11511024769946721468

namespace A140869

/-- `A144652(1+n)-1` -/
def P11511024769946721468.Spec : Prop :=
  ∀ n, P11511024769946721468.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P3370632073201460038

`floor(A154680(1+n)/2)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140869

/-- `floor(A154680(1+n)/2)` -/
def P3370632073201460038.Spec : Prop :=
  ∀ n, P3370632073201460038.a n = A140869 (n + 1)

theorem P3370632073201460038.correct : P3370632073201460038.Spec := by
  intro n
  simp only [A140869, Nat.add_sub_cancel]

end A140869

/-! ## A140869.P5346264112113274476

`ceil(A154684(1+n)/2)`
-/

namespace A140869.P5346264112113274476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A154684 (1 + n) : ℚ) / 2⌉

end

end A140869.P5346264112113274476

namespace A140869

/-- `ceil(A154684(1+n)/2)` -/
def P5346264112113274476.Spec : Prop :=
  ∀ n, P5346264112113274476.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P15607486324298913105

`round(A154684(n+1)/2)`
-/

namespace A140869.P15607486324298913105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A154684 (n + 1) : ℚ) / 2)

end

end A140869.P15607486324298913105

namespace A140869

/-- `round(A154684(n+1)/2)` -/
def P15607486324298913105.Spec : Prop :=
  ∀ n, P15607486324298913105.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P13924644503448229846

`floor(A155724(n+1)/2)+1`
-/

namespace A140869.P13924644503448229846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A155724 (n + 1) : ℚ) / 2⌋ + 1

end

end A140869.P13924644503448229846

namespace A140869

/-- `floor(A155724(n+1)/2)+1` -/
def P13924644503448229846.Spec : Prop :=
  ∀ n, P13924644503448229846.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P12687016954368440066

`floor(A083487(n+1)/2)-1`
-/

namespace A140869.P12687016954368440066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A083487 (n + 1) : ℚ) / 2⌋ - 1

end

end A140869.P12687016954368440066

namespace A140869

/-- `floor(A083487(n+1)/2)-1` -/
def P12687016954368440066.Spec : Prop :=
  ∀ n, P12687016954368440066.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P11029078955389622161

`floor((A144562(n+1)-1)/2)`
-/

namespace A140869.P11029078955389622161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A144562 (n + 1) - 1 : ℚ) / 2⌋

end

end A140869.P11029078955389622161

namespace A140869

/-- `floor((A144562(n+1)-1)/2)` -/
def P11029078955389622161.Spec : Prop :=
  ∀ n, P11029078955389622161.a n = A140869 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11029078955389622161.correct : P11029078955389622161.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140869] [A140869.P11029078955389622161.a, A140869.P3370632073201460038.a] [A144562, A144562.P16025350127225318845.a, A154680, A154680.P11179278242672813373.a]

end A140869

/-! ## A140869.P11006159883577991353

`ceil(A155546(n+1)/2)+1`
-/

namespace A140869.P11006159883577991353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A155546 (n + 1) : ℚ) / 2⌉ + 1

end

end A140869.P11006159883577991353

namespace A140869

/-- `ceil(A155546(n+1)/2)+1` -/
def P11006159883577991353.Spec : Prop :=
  ∀ n, P11006159883577991353.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P6490903581384129685

`floor(A155550(n+1)/2)+2`
-/

namespace A140869.P6490903581384129685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A155550 (n + 1) : ℚ) / 2⌋ + 2

end

end A140869.P6490903581384129685

namespace A140869

/-- `floor(A155550(n+1)/2)+2` -/
def P6490903581384129685.Spec : Prop :=
  ∀ n, P6490903581384129685.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P8638733517099899008

`round(A144650(n+1)/2)-2`
-/

namespace A140869.P8638733517099899008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A144650 (n + 1) : ℚ) / 2) - 2

end

end A140869.P8638733517099899008

namespace A140869

/-- `round(A144650(n+1)/2)-2` -/
def P8638733517099899008.Spec : Prop :=
  ∀ n, P8638733517099899008.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P4776155216217991582

`floor(A075362(n+1)+A051162(n)/2)`
-/

namespace A140869.P4776155216217991582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A075362 (n + 1) : ℚ) + (A051162 n : ℚ) / 2⌋

end

end A140869.P4776155216217991582

namespace A140869

/-- `floor(A075362(n+1)+A051162(n)/2)` -/
def P4776155216217991582.Spec : Prop :=
  ∀ n, P4776155216217991582.a n = A140869 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4776155216217991582.correct : P4776155216217991582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A140869] [A140869.P4776155216217991582.a, A140869.P3370632073201460038.a] [A051162, A051162.P4484969187050632534.a, A075362, A075362.P14519753816398962141.a, A154680, A154680.P11179278242672813373.a]

end A140869

/-! ## A140869.P1764906780730249411

`A023443(A144652(n+1))`
-/

namespace A140869.P1764906780730249411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A144652 (n + 1)).toNat

end

end A140869.P1764906780730249411

namespace A140869

/-- `A023443(A144652(n+1))` -/
def P1764906780730249411.Spec : Prop :=
  ∀ n, P1764906780730249411.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P4930276499952892949

`A004526(A154680(n+1))`
-/

namespace A140869.P4930276499952892949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A154680 (n + 1)).toNat

end

end A140869.P4930276499952892949

namespace A140869

/-- `A004526(A154680(n+1))` -/
def P4930276499952892949.Spec : Prop :=
  ∀ n, P4930276499952892949.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P4054868822545456641

`A008619(A155724(n+1))`
-/

namespace A140869.P4054868822545456641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A155724 (n + 1)).toNat

end

end A140869.P4054868822545456641

namespace A140869

/-- `A008619(A155724(n+1))` -/
def P4054868822545456641.Spec : Prop :=
  ∀ n, P4054868822545456641.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P17943003372785143440

`A065033(A154684(n+1))`
-/

namespace A140869.P17943003372785143440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A154684 (n + 1)).toNat

end

end A140869.P17943003372785143440

namespace A140869

/-- `A065033(A154684(n+1))` -/
def P17943003372785143440.Spec : Prop :=
  ∀ n, P17943003372785143440.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P3726846495880114181

`A140106(A083487(n+1))`
-/

namespace A140869.P3726846495880114181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (A083487 (n + 1)).toNat

end

end A140869.P3726846495880114181

namespace A140869

/-- `A140106(A083487(n+1))` -/
def P3726846495880114181.Spec : Prop :=
  ∀ n, P3726846495880114181.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P3657698008616402687

`A065033(A144562(n+1))-1`
-/

namespace A140869.P3657698008616402687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A144562 (n + 1)).toNat - 1

end

end A140869.P3657698008616402687

namespace A140869

/-- `A065033(A144562(n+1))-1` -/
def P3657698008616402687.Spec : Prop :=
  ∀ n, P3657698008616402687.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P370769334448667546

`A140106(A155705(n+1))-1`
-/

namespace A140869.P370769334448667546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (A155705 (n + 1)).toNat - 1

end

end A140869.P370769334448667546

namespace A140869

/-- `A140106(A155705(n+1))-1` -/
def P370769334448667546.Spec : Prop :=
  ∀ n, P370769334448667546.a n = A140869 (n + 1)

end A140869

/-! ## A140869.P9944747412167008046

`A004526(A144650(n+1)+1)-2`
-/

namespace A140869.P9944747412167008046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A144650 (n + 1) + 1).toNat - 2

end

end A140869.P9944747412167008046

namespace A140869

/-- `A004526(A144650(n+1)+1)-2` -/
def P9944747412167008046.Spec : Prop :=
  ∀ n, P9944747412167008046.a n = A140869 (n + 1)

end A140869

/-!
# A140870: 8*P_4(2n), 8 times the Legendre Polynomial of order 4 at 2n.

The programs for A140870, the canonical program `A140870.P10440958436431510399` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140870 has offset 0).

The definition of A140870 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140870.P10440958436431510399

`560*n^4-120*n²+3`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140870

/-- `560*n^4-120*n²+3` -/
def P10440958436431510399.Spec : Prop :=
  ∀ n, P10440958436431510399.a n = A140870 n

theorem P10440958436431510399.correct : P10440958436431510399.Spec := by
  intro n
  simp only [A140870]

end A140870

/-!
# A140874: Triangle T(n,k) = binomial(n,k+2)-2*binomial(n,k+1)-binomial(n,k) read by rows, 0<=k<=n-2, n>=2.

The programs for A140874, the canonical program `A140874.P6691662635771918061` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140874 has offset 2).

The definition of A140874 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140874.P6691662635771918061

`A104712(n+2)-(A209518(n)+A028327(n))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140874

/-- `A104712(n+2)-(A209518(n)+A028327(n))` -/
def P6691662635771918061.Spec : Prop :=
  ∀ n, P6691662635771918061.a n = A140874 (n + 2)

theorem P6691662635771918061.correct : P6691662635771918061.Spec := by
  intro n
  simp only [A140874, Nat.add_sub_cancel]

end A140874

/-! ## A140874.P17806469409345757537

`A194118(n)-A028327(A007401(n+1))`
-/

namespace A140874.P17806469409345757537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194118 n - A028327 (A007401 (n + 1)).toNat

end

end A140874.P17806469409345757537

namespace A140874

/-- `A194118(n)-A028327(A007401(n+1))` -/
def P17806469409345757537.Spec : Prop :=
  ∀ n, P17806469409345757537.a n = A140874 (n + 2)

end A140874

/-! ## A140874.P12076206103303782116

`A051601(A014132(n+1))-A028276(A007401(n+1))`
-/

namespace A140874.P12076206103303782116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051601 (A014132 (n + 1)).toNat - A028276 (A007401 (n + 1)).toNat

end

end A140874.P12076206103303782116

namespace A140874

/-- `A051601(A014132(n+1))-A028276(A007401(n+1))` -/
def P12076206103303782116.Spec : Prop :=
  ∀ n, P12076206103303782116.a n = A140874 (n + 2)

end A140874

/-! ## A140874.P16410517147507640719

`2*A104712(n+2)-A144394(n+4)`
-/

namespace A140874.P16410517147507640719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A104712 (n + 2) - A144394 (n + 4)

end

end A140874.P16410517147507640719

namespace A140874

/-- `2*A104712(n+2)-A144394(n+4)` -/
def P16410517147507640719.Spec : Prop :=
  ∀ n, P16410517147507640719.a n = A140874 (n + 2)

end A140874

/-!
# A140879: Half the number of n X n binary matrices, symmetric about the diagonal and under 90-degree rotation, having equal row sums.

The programs for A140879, there is no canonical definition to state claims against.
-/

/-! ## A140879.P3218818695760086591

`A322698(gcd(xor(1, -n), ∑[n]))/2`
-/

namespace A140879.P3218818695760086591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322698 (Int.gcd (Int.xor 1 (-(n : ℤ))) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) : ℚ) / 2

end

end A140879.P3218818695760086591

/-! ## A140879.P16463376023777525893

`A322698(gcd(n+1, ceil(n/2)))/2`
-/

namespace A140879.P16463376023777525893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322698 (Int.gcd (n + 1 : ℤ) ⌈(n : ℚ) / 2⌉) : ℚ) / 2

end

end A140879.P16463376023777525893

/-! ## A140879.P10894983695234768267

`A140988((n+1)/(gcd(n, n%2)+1))`
-/

namespace A140879.P10894983695234768267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140988 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.gcd n (n % 2) + 1 : ℚ))).toNat

end

end A140879.P10894983695234768267

/-!
# A140880: Triangle read by rows, T(n,k) = Gamma(n+3)/(Gamma(k+1)*Gamma(n-k+1)) for n>=0 and 0<=k<=n.

The programs for A140880, the canonical program `A140880.P7790259496823977085` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140880 has offset 0).

The definition of A140880 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140880.P16339790250667512441

`(2/row(n)+1)*(T(n-1,k)+T(n-1,k-1))` with `a(0)=2`
-/

namespace A140880.P16339790250667512441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  (2 / (SequenceMachineLib.triRow n : ℚ) + 1) * (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A140880.P16339790250667512441

namespace A140880

/-- `(2/row(n)+1)*(T(n-1,k)+T(n-1,k-1))` -/
def P16339790250667512441.Spec : Prop :=
  ∀ n, P16339790250667512441.a n = (A140880 n : ℚ)

end A140880

/-! ## A140880.P6847227076620263566

`2*A094305(n)`
-/

namespace A140880.P6847227076620263566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094305 n

end

end A140880.P6847227076620263566

namespace A140880

/-- `2*A094305(n)` -/
def P6847227076620263566.Spec : Prop :=
  ∀ n, P6847227076620263566.a n = A140880 n

end A140880

/-! ## A140880.P3666531058288103532

`(row(n)+2)*A003506(n+1)`
-/

namespace A140880.P3666531058288103532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 2 : ℤ) * A003506 (n + 1)

end

end A140880.P3666531058288103532

namespace A140880

/-- `(row(n)+2)*A003506(n+1)` -/
def P3666531058288103532.Spec : Prop :=
  ∀ n, P3666531058288103532.a n = A140880 n

end A140880

/-! ## A140880.P9241489053206678406

`C(comp[∑[n]]-n, 2)*A028326(n)`
-/

namespace A140880.P9241489053206678406
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) * A028326 n

end

end A140880.P9241489053206678406

namespace A140880

/-- `C(comp[∑[n]]-n, 2)*A028326(n)` -/
def P9241489053206678406.Spec : Prop :=
  ∀ n, P9241489053206678406.a n = A140880 n

end A140880

/-! ## A140880.P9380719648071822591

`2*C(comp[∑[n]]-n, 2)*A007318(n)`
-/

namespace A140880.P9380719648071822591
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) * A007318 n)

end

end A140880.P9380719648071822591

namespace A140880

/-- `2*C(comp[∑[n]]-n, 2)*A007318(n)` -/
def P9380719648071822591.Spec : Prop :=
  ∀ n, P9380719648071822591.a n = A140880 n

end A140880

/-! ## A140880.P6747193087169638855

`A135065(n)+A003506(n+1)`
-/

namespace A140880.P6747193087169638855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135065 n + A003506 (n + 1)

end

end A140880.P6747193087169638855

namespace A140880

/-- `A135065(n)+A003506(n+1)` -/
def P6747193087169638855.Spec : Prop :=
  ∀ n, P6747193087169638855.a n = A140880 n

end A140880

/-! ## A140880.P7790259496823977085

`A063929(n+1)*A074909(n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140880

/-- `A063929(n+1)*A074909(n)` -/
def P7790259496823977085.Spec : Prop :=
  ∀ n, P7790259496823977085.a n = A140880 n

theorem P7790259496823977085.correct : P7790259496823977085.Spec := by
  intro n
  simp only [A140880]

end A140880

/-! ## A140880.P7853924610859963258

`A028326(n)*A127739(n+1)`
-/

namespace A140880.P7853924610859963258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n * A127739 (n + 1)

end

end A140880.P7853924610859963258

namespace A140880

/-- `A028326(n)*A127739(n+1)` -/
def P7853924610859963258.Spec : Prop :=
  ∀ n, P7853924610859963258.a n = A140880 n

end A140880

/-! ## A140880.P10711512943136287524

`2*(A347056(n)-A121547(n))`
-/

namespace A140880.P10711512943136287524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A347056 n - A121547 n)

end

end A140880.P10711512943136287524

namespace A140880

/-- `2*(A347056(n)-A121547(n))` -/
def P10711512943136287524.Spec : Prop :=
  ∀ n, P10711512943136287524.a n = A140880 n

end A140880

/-! ## A140880.P2029232566367652656

`(A014430(n)+1)*A003991(n+1)`
-/

namespace A140880.P2029232566367652656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014430 n + 1) * A003991 (n + 1)

end

end A140880.P2029232566367652656

namespace A140880

/-- `(A014430(n)+1)*A003991(n+1)` -/
def P2029232566367652656.Spec : Prop :=
  ∀ n, P2029232566367652656.a n = A140880 n

end A140880

/-! ## A140880.P4655460035356729079

`A003057(n+2)*A003506(n+1)`
-/

namespace A140880.P4655460035356729079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003057 (n + 2) * A003506 (n + 1)

end

end A140880.P4655460035356729079

namespace A140880

/-- `A003057(n+2)*A003506(n+1)` -/
def P4655460035356729079.Spec : Prop :=
  ∀ n, P4655460035356729079.a n = A140880 n

end A140880

/-! ## A140880.P11410829733376717719

`A003991(n+1)*A014410(n+2)`
-/

namespace A140880.P11410829733376717719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) * A014410 (n + 2)

end

end A140880.P11410829733376717719

namespace A140880

/-- `A003991(n+1)*A014410(n+2)` -/
def P11410829733376717719.Spec : Prop :=
  ∀ n, P11410829733376717719.a n = A140880 n

end A140880

/-! ## A140880.P4787988855128644795

`2*A127739(n+1)*A007318(n)`
-/

namespace A140880.P4787988855128644795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A127739 (n + 1) * A007318 n

end

end A140880.P4787988855128644795

namespace A140880

/-- `2*A127739(n+1)*A007318(n)` -/
def P4787988855128644795.Spec : Prop :=
  ∀ n, P4787988855128644795.a n = A140880 n

end A140880

/-! ## A140880.P4855797269938100032

`(A004736(n+1)+n)*A028326(n)`
-/

namespace A140880.P4855797269938100032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004736 (n + 1) + (n : ℤ)) * A028326 n

end

end A140880.P4855797269938100032

namespace A140880

/-- `(A004736(n+1)+n)*A028326(n)` -/
def P4855797269938100032.Spec : Prop :=
  ∀ n, P4855797269938100032.a n = A140880 n

end A140880

/-! ## A140880.P17800196800580220673

`(A002260(n+1)+1)*A127717(n+1)`
-/

namespace A140880.P17800196800580220673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002260 (n + 1) + 1) * A127717 (n + 1)

end

end A140880.P17800196800580220673

namespace A140880

/-- `(A002260(n+1)+1)*A127717(n+1)` -/
def P17800196800580220673.Spec : Prop :=
  ∀ n, P17800196800580220673.a n = A140880 n

end A140880

/-! ## A140880.P13829277940550489910

`(A061579(n)+A014132(n+1))*A007318(n)`
-/

namespace A140880.P13829277940550489910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A061579 n + A014132 (n + 1)) * A007318 n

end

end A140880.P13829277940550489910

namespace A140880

/-- `(A061579(n)+A014132(n+1))*A007318(n)` -/
def P13829277940550489910.Spec : Prop :=
  ∀ n, P13829277940550489910.a n = A140880 n

end A140880

/-! ## A140880.P5841583405242332122

`A135065(n)+A135065(n)/A002024(n+1)`
-/

namespace A140880.P5841583405242332122
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135065 n : ℚ) + (A135065 n : ℚ) / (A002024 (n + 1) : ℚ)

end

end A140880.P5841583405242332122

namespace A140880

/-- `A135065(n)+A135065(n)/A002024(n+1)` -/
def P5841583405242332122.Spec : Prop :=
  ∀ n, P5841583405242332122.a n = (A140880 n : ℚ)

end A140880

/-! ## A140880.P7475176563904636267

`A002260(n+1)*A003057(n+2)*A135278(n)`
-/

namespace A140880.P7475176563904636267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A003057 (n + 2) * A135278 n

end

end A140880.P7475176563904636267

namespace A140880

/-- `A002260(n+1)*A003057(n+2)*A135278(n)` -/
def P7475176563904636267.Spec : Prop :=
  ∀ n, P7475176563904636267.a n = A140880 n

end A140880

/-! ## A140880.P2061162421015500462

`A002260(n+1)*A004736(n+1)*A014410(n+2)`
-/

namespace A140880.P2061162421015500462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A004736 (n + 1) * A014410 (n + 2)

end

end A140880.P2061162421015500462

namespace A140880

/-- `A002260(n+1)*A004736(n+1)*A014410(n+2)` -/
def P2061162421015500462.Spec : Prop :=
  ∀ n, P2061162421015500462.a n = A140880 n

end A140880

/-! ## A140880.P10962771919457623866

`A155864(lt[1, T(n-1,k)+T(n-1,k-1)])` with `a(0)=1`
-/

namespace A140880.P10962771919457623866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triUp f2 n + SequenceMachineLib.triUpLeft f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155864 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A140880.P10962771919457623866

namespace A140880

/-- `A155864(lt[1, T(n-1,k)+T(n-1,k-1)])` -/
def P10962771919457623866.Spec : Prop :=
  ∀ n, P10962771919457623866.a n = A140880 n

end A140880

/-!
# A140881: floor((log(4)/log(3))^n).

The programs for A140881, there is no canonical definition to state claims against.
-/

/-! ## A140881.P9840938269518985302

`A034888(A172471(record[A000032(n)]))`
-/

namespace A140881.P9840938269518985302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034888 (A172471 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat).toNat

end

end A140881.P9840938269518985302

/-! ## A140881.P16632800078232237393

`A000196(A060961(n)+A000045(n))`
-/

namespace A140881.P16632800078232237393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A060961 n + A000045 n).toNat

end

end A140881.P16632800078232237393

/-! ## A140881.P6008261711447815724

`A000194(A241506(n)+A000045(n+1))`
-/

namespace A140881.P6008261711447815724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A241506 n + A000045 (n + 1)).toNat

end

end A140881.P6008261711447815724

/-! ## A140881.P1794272280580996115

`A085141(A017987(n+1))`
-/

namespace A140881.P1794272280580996115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085141 (A017987 (n + 1)).toNat

end

end A140881.P1794272280580996115

/-! ## A140881.P8888581477240870454

`A351846(A222123(n+1))`
-/

namespace A140881.P8888581477240870454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351846 (A222123 (n + 1)).toNat

end

end A140881.P8888581477240870454

/-!
# A140882: Triangle by rows with row n formed by coefficients of the characteristic polynomial of the n X n tridiagonal matrix with m_{i,i} = 2 for i=1..n, m_{i,i-1} = m_{i,i+1} = -1 for i=2..n-1, and m_{1,2} = m_{n,n-1} = -2.

The programs for A140882, there is no canonical definition to state claims against.
-/

/-! ## A140882.P7572632832980811977

`A023532(A006356(n))*A136674(n)`
-/

namespace A140882.P7572632832980811977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023532 (A006356 n).toNat * A136674 n

end

end A140882.P7572632832980811977

/-!
# A140883: Triangle T(n,k) = A053120(n,k)+A053120(n,n-k) of symmetrized Chebyshev coefficients, read by rows, 0<=k<=n.

The programs for A140883, the canonical program `A140883.P6700071440892429776` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140883 has offset 0).

The definition of A140883 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A053120(C(row(n)+1, 2)+col(n))+A053120(C(row(n)+1, 2)+row(n)-col(n))` (program `A140883.P6700071440892429776`, by `A140883.P6700071440892429776.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140883.P6700071440892429776

`A053120(C(row(n)+1, 2)+col(n))+A053120(C(row(n)+1, 2)+row(n)-col(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140883

/-- `A053120(C(row(n)+1, 2)+col(n))+A053120(C(row(n)+1, 2)+row(n)-col(n))` -/
def P6700071440892429776.Spec : Prop :=
  ∀ n, P6700071440892429776.a n = A140883 n

theorem P6700071440892429776.correct : P6700071440892429776.Spec := by
  intro n
  simp only [A140883]

end A140883

/-! ## A140883.P3464849529659587462

`A053120(n)+A039991(n)`
-/

namespace A140883.P3464849529659587462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053120 n + A039991 n

end

end A140883.P3464849529659587462

namespace A140883

/-- `A053120(n)+A039991(n)` -/
def P3464849529659587462.Spec : Prop :=
  ∀ n, P3464849529659587462.a n = A140883 n

end A140883

/-! ## A140883.P12814395462095875943

`A039991(n)+A137423(n)-A007318(n)`
-/

namespace A140883.P12814395462095875943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039991 n + (A137423 n - A007318 n)

end

end A140883.P12814395462095875943

namespace A140883

/-- `A039991(n)+A137423(n)-A007318(n)` -/
def P12814395462095875943.Spec : Prop :=
  ∀ n, P12814395462095875943.a n = A140883 n

end A140883

/-! ## A140883.P1858924929018990912

`A039991(∑[2*n]%comp[∑[n]])+A039991(n)`
-/

namespace A140883.P1858924929018990912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039991 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n) + A039991 n

end

end A140883.P1858924929018990912

namespace A140883

/-- `A039991(∑[2*n]%comp[∑[n]])+A039991(n)` -/
def P1858924929018990912.Spec : Prop :=
  ∀ n, P1858924929018990912.a n = A140883 n

end A140883

/-! ## A140883.P4707798281754274314

`A039991(row(n)-2*col(n)+n)+A039991(n)`
-/

namespace A140883.P4707798281754274314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039991 ((SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + (n : ℤ)).toNat + A039991 n

end

end A140883.P4707798281754274314

namespace A140883

/-- `A039991(row(n)-2*col(n)+n)+A039991(n)` -/
def P4707798281754274314.Spec : Prop :=
  ∀ n, P4707798281754274314.a n = A140883 n

end A140883

/-! ## A140883.P15150238112330965486

`A039991(n)+A039991(A061579(n))`
-/

namespace A140883.P15150238112330965486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039991 n + A039991 (A061579 n).toNat

end

end A140883.P15150238112330965486

namespace A140883

/-- `A039991(n)+A039991(A061579(n))` -/
def P15150238112330965486.Spec : Prop :=
  ∀ n, P15150238112330965486.a n = A140883 n

end A140883

/-! ## A140883.P11216059136269672096

`A053120(n)+A053120(A061579(n))`
-/

namespace A140883.P11216059136269672096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053120 n + A053120 (A061579 n).toNat

end

end A140883.P11216059136269672096

namespace A140883

/-- `A053120(n)+A053120(A061579(n))` -/
def P11216059136269672096.Spec : Prop :=
  ∀ n, P11216059136269672096.a n = A140883 n

end A140883

/-! ## A140883.P17773134575180180192

`A039991(n)+A039991(A114327(n)+n)`
-/

namespace A140883.P17773134575180180192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039991 n + A039991 (A114327 n + (n : ℤ)).toNat

end

end A140883.P17773134575180180192

namespace A140883

/-- `A039991(n)+A039991(A114327(n)+n)` -/
def P17773134575180180192.Spec : Prop :=
  ∀ n, P17773134575180180192.a n = A140883 n

end A140883

/-! ## A140883.P16572490268021357003

`A053120(n)+A053120(A114327(n)+n)`
-/

namespace A140883.P16572490268021357003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053120 n + A053120 (A114327 n + (n : ℤ)).toNat

end

end A140883.P16572490268021357003

namespace A140883

/-- `A053120(n)+A053120(A114327(n)+n)` -/
def P16572490268021357003.Spec : Prop :=
  ∀ n, P16572490268021357003.a n = A140883 n

end A140883

/-! ## A140883.P17138612569664112447

`2*A155997(n)-A155993(n)`
-/

namespace A140883.P17138612569664112447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A155997 n - A155993 n

end

end A140883.P17138612569664112447

namespace A140883

/-- `2*A155997(n)-A155993(n)` -/
def P17138612569664112447.Spec : Prop :=
  ∀ n, P17138612569664112447.a n = A140883 n

end A140883

/-!
# A140885: Triangle T(n,k) read by rows: the coefficient [x^k] ( Phi(n,x)+x^n*Phi(n,1/x)) related to cyclotomic polynomials Phi(n,x).

The programs for A140885, there is no canonical definition to state claims against.
-/

/-! ## A140885.P8490117026655484657

`A113407(A119687(n))%or(1, -n)`
-/

namespace A140885.P8490117026655484657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113407 (A119687 n).toNat) (Int.lor 1 (-(n : ℤ)))

end

end A140885.P8490117026655484657

/-! ## A140885.P9387965434659178899

`A113407(A119687(n))%A000837(n)`
-/

namespace A140885.P9387965434659178899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113407 (A119687 n).toNat) (A000837 n)

end

end A140885.P9387965434659178899

/-! ## A140885.P2157512903747095051

`A113407(A119687(n))-char[A024225(n)]`
-/

namespace A140885.P2157512903747095051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024225 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113407 (A119687 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A140885.P2157512903747095051

/-! ## A140885.P12535675012498771857

`char[A051359(n)]*A113407(A119687(n))`
-/

namespace A140885.P12535675012498771857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051359 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A113407 (A119687 n).toNat

end

end A140885.P12535675012498771857

/-! ## A140885.P15280737858754404426

`A113407(A119687(n))-A129186(C(n, 2))`
-/

namespace A140885.P15280737858754404426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113407 (A119687 n).toNat - A129186 (Nat.choose n 2)

end

end A140885.P15280737858754404426

/-!
# A140887: Number of nonprimes in [30n - 30, 30n] coprime to 30.

The programs for A140887, the canonical program `A140887.P4805063022566980461` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140887 has offset 1).

The definition of A140887 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140887.P11528118009915161946

`8-A098592(round(acot(n)+n))`
-/

namespace A140887.P11528118009915161946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 - A098592 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

end

end A140887.P11528118009915161946

namespace A140887

/-- `8-A098592(round(acot(n)+n))` -/
def P11528118009915161946.Spec : Prop :=
  ∀ n, P11528118009915161946.a n = A140887 (n + 1)

end A140887

/-! ## A140887.P13798944670235520870

`8-A098592(round(sqrt(n²+1)))`
-/

namespace A140887.P13798944670235520870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 - A098592 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A140887.P13798944670235520870

namespace A140887

/-- `8-A098592(round(sqrt(n²+1)))` -/
def P13798944670235520870.Spec : Prop :=
  ∀ n, P13798944670235520870.a n = A140887 (n + 1)

end A140887

/-! ## A140887.P9469018914702095618

`(8-A098592(n))^(1-floor(acot(n)))`
-/

namespace A140887.P9469018914702095618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 - A098592 n : ℚ) ^ (1 - ⌊SequenceMachineLib.acot (n : ℝ)⌋ : ℤ)

end

end A140887.P9469018914702095618

namespace A140887

/-- `(8-A098592(n))^(1-floor(acot(n)))` -/
def P9469018914702095618.Spec : Prop :=
  ∀ n, P9469018914702095618.a n = (A140887 (n + 1) : ℚ)

end A140887

/-! ## A140887.P4805063022566980461

`(8-A098592(n))*a(A007706(n))` with `a(0)=1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A140887

/-- `(8-A098592(n))*a(A007706(n))` -/
def P4805063022566980461.Spec : Prop :=
  ∀ n, P4805063022566980461.a n = A140887 (n + 1)

theorem P4805063022566980461.correct : P4805063022566980461.Spec := by
  intro n
  simp only [A140887, Nat.add_sub_cancel]

end A140887

/-! ## A140887.P8566832401084105265

`(8-A098592(n))*a(A054977(n))` with `a(0)=1, a(1)=1`
-/

namespace A140887.P8566832401084105265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (8 - A098592 n) * a (A054977 n).toNat

end

end A140887.P8566832401084105265

namespace A140887

/-- `(8-A098592(n))*a(A054977(n))` -/
def P8566832401084105265.Spec : Prop :=
  ∀ n, P8566832401084105265.a n = A140887 (n + 1)

end A140887

/-! ## A140887.P1723995461486421419

`(8-A098592(n))*a(A000007(n)/2)` with `a(0)=1`
-/

namespace A140887.P1723995461486421419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (8 - A098592 n) * a (SequenceMachineLib.roundAway ((A000007 n : ℚ) / 2)).toNat

end

end A140887.P1723995461486421419

namespace A140887

/-- `(8-A098592(n))*a(A000007(n)/2)` -/
def P1723995461486421419.Spec : Prop :=
  ∀ n, P1723995461486421419.a n = A140887 (n + 1)

end A140887

/-! ## A140887.P18096927561216027463

`(8-A098592(n))*a(n-A028310(n))` with `a(0)=1`
-/

namespace A140887.P18096927561216027463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (8 - A098592 n) * a ((n : ℤ) - A028310 n).toNat

end

end A140887.P18096927561216027463

namespace A140887

/-- `(8-A098592(n))*a(n-A028310(n))` -/
def P18096927561216027463.Spec : Prop :=
  ∀ n, P18096927561216027463.a n = A140887 (n + 1)

end A140887

/-! ## A140887.P4702704129057584175

`(8-A098592(n))*a(ceil(A024155(n+1)/98))` with `a(0)=1`
-/

namespace A140887.P4702704129057584175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (8 - A098592 n) * a ⌈(A024155 (n + 1) : ℚ) / 98⌉.toNat

end

end A140887.P4702704129057584175

namespace A140887

/-- `(8-A098592(n))*a(ceil(A024155(n+1)/98))` -/
def P4702704129057584175.Spec : Prop :=
  ∀ n, P4702704129057584175.a n = A140887 (n + 1)

end A140887

/-! ## A140887.P11201238247225097952

`(8-A098592(n))*a(and(1, A000040(n+1)-1))` with `a(0)=1`
-/

namespace A140887.P11201238247225097952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (8 - A098592 n) * a (Int.land 1 (A000040 (n + 1) - 1)).toNat

end

end A140887.P11201238247225097952

namespace A140887

/-- `(8-A098592(n))*a(and(1, A000040(n+1)-1))` -/
def P11201238247225097952.Spec : Prop :=
  ∀ n, P11201238247225097952.a n = A140887 (n + 1)

end A140887

/-! ## A140887.P4734239461455512258

`(8-A098592(n))*a(2-A000032(C(2, n+2)))` with `a(0)=1`
-/

namespace A140887.P4734239461455512258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (8 - A098592 n) * a (2 - A000032 (Nat.choose 2 (n + 2))).toNat

end

end A140887.P4734239461455512258

namespace A140887

/-- `(8-A098592(n))*a(2-A000032(C(2, n+2)))` -/
def P4734239461455512258.Spec : Prop :=
  ∀ n, P4734239461455512258.a n = A140887 (n + 1)

end A140887

/-! ## A140887.P10677774798386915504

`(8-A098592(n))*a(floor(A000010(n+1)/n))` with `a(0)=1, a(1)=1`
-/

namespace A140887.P10677774798386915504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (8 - A098592 n) * a ⌊(A000010 (n + 1) : ℚ) / (n : ℚ)⌋.toNat

end

end A140887.P10677774798386915504

namespace A140887

/-- `(8-A098592(n))*a(floor(A000010(n+1)/n))` -/
def P10677774798386915504.Spec : Prop :=
  ∀ n, P10677774798386915504.a n = A140887 (n + 1)

end A140887

/-! ## A140887.P18142072985325880178

`(8-A098592(n))*a(ceil((A113303(n)+1)/98)-1)` with `a(0)=1`
-/

namespace A140887.P18142072985325880178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (8 - A098592 n) * a (⌈(A113303 n + 1 : ℚ) / 98⌉ - 1).toNat

end

end A140887.P18142072985325880178

namespace A140887

/-- `(8-A098592(n))*a(ceil((A113303(n)+1)/98)-1)` -/
def P18142072985325880178.Spec : Prop :=
  ∀ n, P18142072985325880178.a n = A140887 (n + 1)

end A140887

/-!
# A140888: Number of nonprimes in [210n - 210, 210n] coprime to 210.

The programs for A140888, there is no canonical definition to state claims against.
-/

/-! ## A140888.P9195712125551794764

`A141864(2*(n+1))+A141864(2*n+1)`
-/

namespace A140888.P9195712125551794764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141864 (2 * (n + 1)) + A141864 (2 * n + 1)

end

end A140888.P9195712125551794764

/-!
# A140889: Lengths of runs of consecutive primes and composites in A008364.

The programs for A140889, the canonical program `A140889.P3525305605276052891` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140889 has offset 1).

The definition of A140889 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 104 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A140889.P3525305605276052891

`runs[A001222(A008364(n+1))]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A140889

/-- `runs[A001222(A008364(n+1))]` -/
def P3525305605276052891.Spec : Prop :=
  ∀ n, (P3525305605276052891.a n : ℤ) = A140889 (n + 1)

theorem P3525305605276052891.correct : P3525305605276052891.Spec := by
  intro n
  simp only [A140889, Nat.add_sub_cancel]

end A140889

/-! ## A140889.P5628187737632109658

`runs[A001222(A084969(1+n))]`
-/

namespace A140889.P5628187737632109658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A084969 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A140889.P5628187737632109658

namespace A140889

/-- `runs[A001222(A084969(1+n))]` -/
def P5628187737632109658.Spec : Prop :=
  ∀ n, (P5628187737632109658.a n : ℤ) = A140889 (n + 1)

end A140889

/-! ## A140889.P15701899852747533622

`runs[A284257(record[A284254(2*n+1)])]`
-/

namespace A140889.P15701899852747533622
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284254 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284257 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A140889.P15701899852747533622

namespace A140889

/-- `runs[A284257(record[A284254(2*n+1)])]` -/
def P15701899852747533622.Spec : Prop :=
  ∀ n, (P15701899852747533622.a n : ℤ) = A140889 (n + 1)

end A140889

/-! ## A140889.P17513544596665415530

`runs[A001222(lt[7, A102457(n+2)]+1)]`
-/

namespace A140889.P17513544596665415530
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102457 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A140889.P17513544596665415530

namespace A140889

/-- `runs[A001222(lt[7, A102457(n+2)]+1)]` -/
def P17513544596665415530.Spec : Prop :=
  ∀ n, (P17513544596665415530.a n : ℤ) = A140889 (n + 1)

end A140889

/-! ## A140889.P1280857397241830572

`runs[A000005(A008364(n+1)²)]`
-/

namespace A140889.P1280857397241830572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A008364 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A140889.P1280857397241830572

namespace A140889

/-- `runs[A000005(A008364(n+1)²)]` -/
def P1280857397241830572.Spec : Prop :=
  ∀ n, (P1280857397241830572.a n : ℤ) = A140889 (n + 1)

end A140889

/-!
# A140890: a(n) = sum of primes in {10*n-9, 10*n-7, 10*n-3, 10*n-1}.

The programs for A140890, there is no canonical definition to state claims against.
-/

/-! ## A140890.P9175571540973406529

`A179816(n)-7*floor(acot(n))`
-/

namespace A140890.P9175571540973406529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n - 7 * ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A140890.P9175571540973406529

/-! ## A140890.P7436005962453843924

`A179816(n)-7*A000007(n)`
-/

namespace A140890.P7436005962453843924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n - 7 * A000007 n

end

end A140890.P7436005962453843924

/-! ## A140890.P3680707903394875409

`A179816(n)-C(7, A005897(n))`
-/

namespace A140890.P3680707903394875409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n - (Nat.choose 7 (A005897 n).toNat : ℤ)

end

end A140890.P3680707903394875409

/-! ## A140890.P1515668086407155005

`A179816(A028310(n))%(3*n+5)²`
-/

namespace A140890.P1515668086407155005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A179816 (A028310 n).toNat) ((3 * n + 5) ^ 2 : ℤ)

end

end A140890.P1515668086407155005

/-! ## A140890.P15988176081655537085

`A179816(A137734(n²))%p?[4*n+1]²`
-/

namespace A140890.P15988176081655537085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A179816 (A137734 (n ^ 2)).toNat) (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2 : ℤ)

end

end A140890.P15988176081655537085

/-! ## A140890.P16494011505078185335

`A179816(A137734(n²))%A043979(n+1)`
-/

namespace A140890.P16494011505078185335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A179816 (A137734 (n ^ 2)).toNat) (A043979 (n + 1))

end

end A140890.P16494011505078185335

/-! ## A140890.P14043028808769543363

`Δ[A034387(A218255(n)-1)-A040042(n)]`
-/

namespace A140890.P14043028808769543363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034387 (A218255 n - 1).toNat - A040042 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A140890.P14043028808769543363

/-! ## A140890.P1486965656619894547

`A179816(n)-A184366(A315266(n+1)-n)`
-/

namespace A140890.P1486965656619894547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n - A184366 (A315266 (n + 1) - (n : ℤ)).toNat

end

end A140890.P1486965656619894547

/-! ## A140890.P11660582388874649226

`A179816(n)-A101122(2*n+1)`
-/

namespace A140890.P11660582388874649226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n - A101122 (2 * n + 1)

end

end A140890.P11660582388874649226

/-! ## A140890.P6207492158287900809

`A179816(n)-A005408(n)*A101122(A005408(n))`
-/

namespace A140890.P6207492158287900809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n - A005408 n * A101122 (A005408 n).toNat

end

end A140890.P6207492158287900809

/-!
# A140892: a(n) = (n-1)^F(n) - F(n)^(n-1), where F(n) = A000045(n).

The programs for A140892, the canonical program `A140892.P260993537782254688` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140892 has offset 1).

The definition of A140892 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A140892.anchor (n : ℕ) : (A140892 (n + 1) : ℚ) = (n : ℚ) ^ (A000045 (n + 1) : ℤ) - (A000045 (n + 1) ^ n : ℚ)` in `Proof.A140.A140892`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140892.P260993537782254688

`n^A000045(n+1)-A000045(n+1)^n`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140892

/-- `n^A000045(n+1)-A000045(n+1)^n` -/
def P260993537782254688.Spec : Prop :=
  ∀ n, P260993537782254688.a n = (A140892 (n + 1) : ℚ)

end A140892

/-!
# A140893: a(n) = prime(n)^prime(n+1) - prime(n+1)^prime(n).

The programs for A140893, the canonical program `A140893.P248299004445425841` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140893 has offset 1).

The definition of A140893 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A140893.anchor (n : ℕ) : (A140893 (n + 1) : ℚ) = (A000040 (n + 1) : ℚ) ^ (A000040 (n + 2) : ℤ) - (A000040 (n + 2) : ℚ) ^ (A000040 (n + 1) : ℤ)` in `Proof.A140.A140893`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140893.P248299004445425841

`A000040(n+1)^A000040(n+2)-A000040(n+2)^A000040(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140893

/-- `A000040(n+1)^A000040(n+2)-A000040(n+2)^A000040(n+1)` -/
def P248299004445425841.Spec : Prop :=
  ∀ n, P248299004445425841.a n = (A140893 (n + 1) : ℚ)

end A140893

/-! ## A140893.P4246291984970518170

`A053089(n+1)-A078422(n+1)`
-/

namespace A140893.P4246291984970518170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053089 (n + 1) - A078422 (n + 1)

end

end A140893.P4246291984970518170

namespace A140893

/-- `A053089(n+1)-A078422(n+1)` -/
def P4246291984970518170.Spec : Prop :=
  ∀ n, P4246291984970518170.a n = A140893 (n + 1)

end A140893

/-! ## A140893.P3047820146883256867

`A053089(n+1)-p?[2*n+1]^record[A006530(n+2)]`
-/

namespace A140893.P3047820146883256867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053089 (n + 1) : ℚ) - (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) ^ (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℤ)

end

end A140893.P3047820146883256867

namespace A140893

/-- `A053089(n+1)-p?[2*n+1]^record[A006530(n+2)]` -/
def P3047820146883256867.Spec : Prop :=
  ∀ n, P3047820146883256867.a n = (A140893 (n + 1) : ℚ)

end A140893

/-! ## A140893.P13728243480886834367

`A053089(n+1)-p?[2*n+1]^record[A014963(n+2)]`
-/

namespace A140893.P13728243480886834367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053089 (n + 1) : ℚ) - (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) ^ (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℤ)

end

end A140893.P13728243480886834367

namespace A140893

/-- `A053089(n+1)-p?[2*n+1]^record[A014963(n+2)]` -/
def P13728243480886834367.Spec : Prop :=
  ∀ n, P13728243480886834367.a n = (A140893 (n + 1) : ℚ)

end A140893

/-! ## A140893.P5885438979393388978

`A053089(n+1)-A000040(n+2)^A000040(n+1)`
-/

namespace A140893.P5885438979393388978
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053089 (n + 1) : ℚ) - (A000040 (n + 2) : ℚ) ^ (A000040 (n + 1) : ℤ)

end

end A140893.P5885438979393388978

namespace A140893

/-- `A053089(n+1)-A000040(n+2)^A000040(n+1)` -/
def P5885438979393388978.Spec : Prop :=
  ∀ n, P5885438979393388978.a n = (A140893 (n + 1) : ℚ)

end A140893

/-!
# A140894: Triangle T(n,k) = sum_{0<=j<=k/2} A034867(k,j)*prime(n)^j, read by rows, 0<=k<n.

The programs for A140894, there is no canonical definition to state claims against.
-/

/-! ## A140894.P6807666432817615705

`A297552(A266183(n+1))`
-/

namespace A140894.P6807666432817615705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297552 (A266183 (n + 1)).toNat

end

end A140894.P6807666432817615705

/-! ## A140894.P9584870781165551782

`A331409(2^A333571(n+1))`
-/

namespace A140894.P9584870781165551782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331409 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A333571 (n + 1) : ℤ))).toNat

end

end A140894.P9584870781165551782

/-! ## A140894.P14785678727299348692

`A130341(A348798(n)+A208747(n+1))`
-/

namespace A140894.P14785678727299348692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130341 (A348798 n + A208747 (n + 1)).toNat

end

end A140894.P14785678727299348692

/-! ## A140894.P3933579614893823106

`A007740(A217954(n+1)%A239865(2*n+3))`
-/

namespace A140894.P3933579614893823106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007740 (Int.tmod (A217954 (n + 1)) (A239865 (2 * n + 3))).toNat

end

end A140894.P3933579614893823106

/-!
# A140895: A Lucas-Binet triangle read by rows: t(n,m)=((( 1 + Sqrt[Prime[n]]))^m + (( 1 - Sqrt[Prime[n]]))^m)/2.

The programs for A140895, the canonical program `A140895.P10867695614117619137` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140895 has offset 1).

The definition of A140895 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A140895.P10867695614117619137

`((1+sqrt(A000040(row(n)+1)))^(col(n)+1)+(1-sqrt(A000040(row(n)+1)))^(col(n)+1))/2`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A140895

/-- `((1+sqrt(A000040(row(n)+1)))^(col(n)+1)+(1-sqrt(A000040(row(n)+1)))^(col(n)+1))/2` -/
def P10867695614117619137.Spec : Prop :=
  ∀ n, P10867695614117619137.a n = (A140895 (n + 1) : ℝ)

end A140895

/-!
# A140897: Positions of hexagonal numbers in the EKG sequence.

The programs for A140897, there is no canonical definition to state claims against.
-/

/-! ## A140897.P13729127450586041512

`A064421((2*n+1)*(n+1))+1`
-/

namespace A140897.P13729127450586041512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064421 ((2 * n + 1) * (n + 1)) + 1

end

end A140897.P13729127450586041512

/-! ## A140897.P9608249236114153238

`∑{d}[∑[4*n+1], A304526(#)]`
-/

namespace A140897.P9608249236114153238
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A304526 d

end

end A140897.P9608249236114153238

/-! ## A140897.P12758019463645348424

`A064664(∑[4*n+1])`
-/

namespace A140897.P12758019463645348424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064664 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A140897.P12758019463645348424

/-! ## A140897.P17693010791021461365

`record[A064664(A000217(n^(n%2)))]`
-/

namespace A140897.P17693010791021461365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064664 (A000217 (n ^ (n % 2))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A140897.P17693010791021461365

/-!
# A140898: Expansion of -x^2/(136*x^2+2*x-1).

The programs for A140898, the canonical program `A140898.P11986650034824753783` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140898 has offset 1).

The definition of A140898 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(x/(1-2x-136x^2))` (program `A140898.P11986650034824753783`, by `A140898.P11986650034824753783.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140898.P11986650034824753783

`ogf(x/(1-2x-136x^2))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140898

/-- `ogf(x/(1-2x-136x^2))` -/
def P11986650034824753783.Spec : Prop :=
  ∀ n, P11986650034824753783.a n = A140898 (n + 1)

theorem P11986650034824753783.correct : P11986650034824753783.Spec := by
  intro n
  simp only [A140898, Nat.add_sub_cancel]

end A140898

/-! ## A140898.P2087164457580660830

`((1+sqrt(137))^n-(1-sqrt(137))^n)/(2*sqrt(137))`
-/

namespace A140898.P2087164457580660830
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 + Real.sqrt (137 : ℝ)) ^ n - (1 - Real.sqrt (137 : ℝ)) ^ n) / (2 * Real.sqrt (137 : ℝ))

end

end A140898.P2087164457580660830

namespace A140898

/-- `((1+sqrt(137))^n-(1-sqrt(137))^n)/(2*sqrt(137))` -/
def P2087164457580660830.Spec : Prop :=
  ∀ n, P2087164457580660830.a n = (A140898 (n + 1) : ℝ)

end A140898

/-! ## A140898.P10943136618446119307

`2*(a(n-1)+68*a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A140898.P10943136618446119307
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 * (a (n - 1) + 68 * a (n - 2))

end

end A140898.P10943136618446119307

namespace A140898

/-- `2*(a(n-1)+68*a(n-2))` -/
def P10943136618446119307.Spec : Prop :=
  ∀ n, (P10943136618446119307.a n : ℤ) = A140898 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10943136618446119307.correct : P10943136618446119307.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A140898, Nat.add_sub_cancel, A140898.P10943136618446119307.a, A140898.P11986650034824753783.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A140898

/-!
# A140899: Period 10: repeat [7, 9, 5, 1, 3, 3, 1, 5, 9, 7].

The programs for A140899, the canonical program `A140899.P7742577458487525964` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A140899 has offset 0).

The definition of A140899 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A140899.anchor (n : ℕ) : A140899 n = (([7, 9, 5, 1, 3, 3, 1, 5, 9, 7].getD (n % 10) 0 : ℕ) : ℤ)` in `Proof.A140.A140899`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A140899.P7742577458487525964

`a(n-10)` with `a(0)=7, a(1)=9, a(2)=5, a(3)=1, a(4)=3, a(5)=3, a(6)=1, a(7)=5, a(8)=9, a(9)=7`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A140899

/-- `a(n-10)` -/
def P7742577458487525964.Spec : Prop :=
  ∀ n, (P7742577458487525964.a n : ℤ) = A140899 n

theorem P7742577458487525964.correct : P7742577458487525964.Spec := by
  intro n
  simp only [A140899]

end A140899

