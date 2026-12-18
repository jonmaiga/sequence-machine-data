import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C023
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C051
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A397500: Distinct numbers in the order they appear in A397499.

The programs for A397500, there is no canonical definition to state claims against.
-/

/-! ## A397500.P12009275193706625953

`A003557(A398301(1+n))`
-/

namespace A397500.P12009275193706625953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (A398301 (1 + n)).toNat

end

end A397500.P12009275193706625953

/-! ## A397500.P8721393671626019505

`A396938(A398301(n+1))`
-/

namespace A397500.P8721393671626019505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396938 (A398301 (n + 1)).toNat

end

end A397500.P8721393671626019505

/-! ## A397500.P15819097059288119521

`A111701(lcm(2, A398301(n+1)))`
-/

namespace A397500.P15819097059288119521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111701 (Int.lcm 2 (A398301 (n + 1)))

end

end A397500.P15819097059288119521

/-! ## A397500.P17579925666644360523

`A357689(A028387(n)*A324525(n+1))`
-/

namespace A397500.P17579925666644360523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357689 (A028387 n * A324525 (n + 1)).toNat

end

end A397500.P17579925666644360523

/-!
# A397507: a(n) = Sum_{k=0..n} (binomial(4*n+2*k-3,k) - binomial(4*n+2*k-3,k-1)).

The programs for A397507, there is no canonical definition to state claims against.
-/

/-! ## A397507.P14232723441881678673

`A397512(n)-A397515(n)`
-/

namespace A397507.P14232723441881678673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397512 n - A397515 n

end

end A397507.P14232723441881678673

/-! ## A397507.P15213282422822407227

`2*A397512(n)-A397567(n)`
-/

namespace A397507.P15213282422822407227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A397512 n - A397567 n

end

end A397507.P15213282422822407227

/-! ## A397507.P599366441476169455

`A397567(n)-2*A397515(n)`
-/

namespace A397507.P599366441476169455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397567 n - 2 * A397515 n

end

end A397507.P599366441476169455

/-! ## A397507.P724011230946933907

`2*A397512(n)-∑{#}[n, (-1)^#*C(6*n+#, n-#)]`
-/

namespace A397507.P724011230946933907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A397512 n - ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose (6 * n + k) ((n : ℤ) - (k : ℤ)).toNat : ℤ)

end

end A397507.P724011230946933907

/-! ## A397507.P8522984765341858471

`∑{#}[n, (-1)^#*C(6*n+#, n-#)]-2*A397515(n)`
-/

namespace A397507.P8522984765341858471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose (6 * n + k) ((n : ℤ) - (k : ℤ)).toNat : ℤ) - 2 * A397515 n

end

end A397507.P8522984765341858471

/-!
# A397508: a(n) = Sum_{k=0..n} (binomial(5*n+2*k-3,k) - binomial(5*n+2*k-3,k-1)).

The programs for A397508, there is no canonical definition to state claims against.
-/

/-! ## A397508.P13267581484188549268

`A397513(n)-A397516(n)`
-/

namespace A397508.P13267581484188549268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397513 n - A397516 n

end

end A397508.P13267581484188549268

/-!
# A397509: a(n) = Sum_{k=0..n} binomial(n+2*k-3,k).

The programs for A397509, there is no canonical definition to state claims against.
-/

/-! ## A397509.P17607281277328376777

`A101402(A179237(n))`
-/

namespace A397509.P17607281277328376777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101402 (A179237 n).toNat

end

end A397509.P17607281277328376777

/-! ## A397509.P8631671332982860567

`A263017(lcm(floor(2^(n-1)), A002450(n)))`
-/

namespace A397509.P8631671332982860567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263017 (Int.lcm ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ (A002450 n))

end

end A397509.P8631671332982860567

/-!
# A397510: a(n) = Sum_{k=0..n} binomial(2*n+2*k-3,k).

The programs for A397510, there is no canonical definition to state claims against.
-/

/-! ## A397510.P12699494339841155035

`A361654(A062708(n)^A293451(n+1))`
-/

namespace A397510.P12699494339841155035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361654 (SequenceMachineLib.roundAway ((A062708 n : ℚ) ^ (A293451 (n + 1) : ℤ))).toNat

end

end A397510.P12699494339841155035

/-!
# A397511: a(n) = Sum_{k=0..n} binomial(3*n+2*k-3,k).

The programs for A397511, there is no canonical definition to state claims against.
-/

/-! ## A397511.P17585752157567697712

`A397514(n)+A396577(n)`
-/

namespace A397511.P17585752157567697712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397514 n + A396577 n

end

end A397511.P17585752157567697712

/-! ## A397511.P8923960049696450612

`A390572(n)-A397514(n)`
-/

namespace A397511.P8923960049696450612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390572 n - A397514 n

end

end A397511.P8923960049696450612

/-! ## A397511.P5884286595680853999

`A396577(n)+∑{#}[n-1, C(2*n+n-1+#+#, #)]`
-/

namespace A397511.P5884286595680853999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396577 n + ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) + ((n : ℤ) - 1) + (k : ℤ) + (k : ℤ)).toNat k : ℕ) : ℤ)

end

end A397511.P5884286595680853999

/-! ## A397511.P13821663761204364360

`A390572(n)-∑{#}[n-1, C(2*n+n-1+#+#, #)]`
-/

namespace A397511.P13821663761204364360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390572 n - ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) + ((n : ℤ) - 1) + (k : ℤ) + (k : ℤ)).toNat k : ℕ) : ℤ)

end

end A397511.P13821663761204364360

/-! ## A397511.P13847672390151455302

`A096465(A383464(n))+∑{#}[n-1, C(2*n+n-1+#+#, #)]`
-/

namespace A397511.P13847672390151455302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096465 (A383464 n).toNat + ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) + ((n : ℤ) - 1) + (k : ℤ) + (k : ℤ)).toNat k : ℕ) : ℤ)

end

end A397511.P13847672390151455302

/-!
# A397512: a(n) = Sum_{k=0..n} binomial(4*n+2*k-3,k).

The programs for A397512, there is no canonical definition to state claims against.
-/

/-! ## A397512.P2927232114458671615

`A397515(n)+A397507(n)`
-/

namespace A397512.P2927232114458671615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397515 n + A397507 n

end

end A397512.P2927232114458671615

/-! ## A397512.P1607606356108952461

`A397567(n)-A397515(n)`
-/

namespace A397512.P1607606356108952461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397567 n - A397515 n

end

end A397512.P1607606356108952461

/-! ## A397512.P11955311037872563804

`(A397567(n)+A397507(n))/2`
-/

namespace A397512.P11955311037872563804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A397567 n + A397507 n : ℚ) / 2

end

end A397512.P11955311037872563804

/-! ## A397512.P1539598703958191785

`∑{#}[n, (-1)^#*C(6*n+#, n-#)]-A397515(n)`
-/

namespace A397512.P1539598703958191785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose (6 * n + k) ((n : ℤ) - (k : ℤ)).toNat : ℤ) - A397515 n

end

end A397512.P1539598703958191785

/-! ## A397512.P7611137194019676061

`(A397507(n)+∑{#}[n, (-1)^#*C(6*n+#, n-#)])/2`
-/

namespace A397512.P7611137194019676061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A397507 n + ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose (6 * n + k) ((n : ℤ) - (k : ℤ)).toNat : ℤ) : ℤ) : ℚ) / 2

end

end A397512.P7611137194019676061

/-!
# A397513: a(n) = Sum_{k=0..n} binomial(5*n+2*k-3,k).

The programs for A397513, there is no canonical definition to state claims against.
-/

/-! ## A397513.P13750133398915624687

`A397516(n)+A397508(n)`
-/

namespace A397513.P13750133398915624687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397516 n + A397508 n

end

end A397513.P13750133398915624687

/-!
# A397514: a(n) = Sum_{k=0..n} binomial(3*n+2*k-3,k-1).

The programs for A397514, there is no canonical definition to state claims against.
-/

/-! ## A397514.P1346899308980245144

`A390572(n)-A397511(n)`
-/

namespace A397514.P1346899308980245144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390572 n - A397511 n

end

end A397514.P1346899308980245144

/-! ## A397514.P679107837581099283

`A397511(n)-A396577(n)`
-/

namespace A397514.P679107837581099283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397511 n - A396577 n

end

end A397514.P679107837581099283

/-! ## A397514.P3369298516237466042

`∑{#}[n-1, C(2*n+n-1+#+#, #)]`
-/

namespace A397514.P3369298516237466042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) + ((n : ℤ) - 1) + (k : ℤ) + (k : ℤ)).toNat k

end

end A397514.P3369298516237466042

/-! ## A397514.P14408506336391059264

`A390572(A005188(n+1))%A397511(n)`
-/

namespace A397514.P14408506336391059264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A390572 (A005188 (n + 1)).toNat) (A397511 n)

end

end A397514.P14408506336391059264

/-!
# A397515: a(n) = Sum_{k=0..n} binomial(4*n+2*k-3,k-1).

The programs for A397515, there is no canonical definition to state claims against.
-/

/-! ## A397515.P9901269714900902253

`A397512(n)-A397507(n)`
-/

namespace A397515.P9901269714900902253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397512 n - A397507 n

end

end A397515.P9901269714900902253

/-! ## A397515.P2132191020996404411

`A397567(n)-A397512(n)`
-/

namespace A397515.P2132191020996404411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397567 n - A397512 n

end

end A397515.P2132191020996404411

/-! ## A397515.P11201449772605537000

`(A397567(n)-A397507(n))/2`
-/

namespace A397515.P11201449772605537000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A397567 n - A397507 n : ℚ) / 2

end

end A397515.P11201449772605537000

/-! ## A397515.P11117653224942763653

`∑{#}[n, (-1)^#*C(6*n+#, n-#)]-A397512(n)`
-/

namespace A397515.P11117653224942763653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose (6 * n + k) ((n : ℤ) - (k : ℤ)).toNat : ℤ) - A397512 n

end

end A397515.P11117653224942763653

/-! ## A397515.P1851602553714160801

`(∑{#}[n, (-1)^#*C(6*n+#, n-#)]-A397507(n))/2`
-/

namespace A397515.P1851602553714160801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose (6 * n + k) ((n : ℤ) - (k : ℤ)).toNat : ℤ) - A397507 n : ℤ) : ℚ) / 2

end

end A397515.P1851602553714160801

/-!
# A397516: a(n) = Sum_{k=0..n} binomial(5*n+2*k-3,k-1).

The programs for A397516, there is no canonical definition to state claims against.
-/

/-! ## A397516.P7638464860227078379

`A397513(n)-A397508(n)`
-/

namespace A397516.P7638464860227078379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397513 n - A397508 n

end

end A397516.P7638464860227078379

/-! ## A397516.P13028093901234960179

`A397513(log2(A000079(n)))%A397508(n)`
-/

namespace A397516.P13028093901234960179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A397513 (SequenceMachineLib.roundAway (Real.logb 2 (A000079 n : ℝ))).toNat) (A397508 n)

end

end A397516.P13028093901234960179

/-! ## A397516.P3535555754131224030

`record[A397513(A302643(n+1))]%A397508(n)`
-/

namespace A397516.P3535555754131224030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397513 (A302643 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A397508 n)

end

end A397516.P3535555754131224030

/-! ## A397516.P17053996238900952623

`(A397513(n)%A182421(n))%A397508(n)`
-/

namespace A397516.P17053996238900952623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A397513 n) (A182421 n)) (A397508 n)

end

end A397516.P17053996238900952623

/-!
# A397518: a(n) is the number of integer solutions of x^2 + 7*y^2 = 2*n + 1.

The programs for A397518, the canonical program `A397518.P10071459291646654644` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397518 has offset 0).

The definition of A397518 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397518.P10071459291646654644

`2*A133827(n)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A397518

/-- `2*A133827(n)` -/
def P10071459291646654644.Spec : Prop :=
  ∀ n, P10071459291646654644.a n = A397518 n

theorem P10071459291646654644.correct : P10071459291646654644.Spec := by
  intro n
  simp only [A397518]

end A397518

/-! ## A397518.P11783385607033687344

`A002652(Δ[n²])`
-/

namespace A397518.P11783385607033687344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002652 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A397518.P11783385607033687344

namespace A397518

/-- `A002652(Δ[n²])` -/
def P11783385607033687344.Spec : Prop :=
  ∀ n, P11783385607033687344.a n = A397518 n

end A397518

/-! ## A397518.P14277923027156123062

`A033719(Δ[n²])`
-/

namespace A397518.P14277923027156123062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033719 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A397518.P14277923027156123062

namespace A397518

/-- `A033719(Δ[n²])` -/
def P14277923027156123062.Spec : Prop :=
  ∀ n, P14277923027156123062.a n = A397518 n

end A397518

/-! ## A397518.P15234768203835813658

`2*A035162(Δ[n²])`
-/

namespace A397518.P15234768203835813658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A035162 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A397518.P15234768203835813658

namespace A397518

/-- `2*A035162(Δ[n²])` -/
def P15234768203835813658.Spec : Prop :=
  ∀ n, P15234768203835813658.a n = A397518 n

end A397518

/-! ## A397518.P2270237679836331059

`2*A110399(Δ[n²])`
-/

namespace A397518.P2270237679836331059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A110399 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A397518.P2270237679836331059

namespace A397518

/-- `2*A110399(Δ[n²])` -/
def P2270237679836331059.Spec : Prop :=
  ∀ n, P2270237679836331059.a n = A397518 n

end A397518

/-! ## A397518.P5642463223253765450

`2*A121454(Δ[n²])`
-/

namespace A397518.P5642463223253765450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A121454 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A397518.P5642463223253765450

namespace A397518

/-- `2*A121454(Δ[n²])` -/
def P5642463223253765450.Spec : Prop :=
  ∀ n, P5642463223253765450.a n = A397518 n

end A397518

/-! ## A397518.P16069416967667913620

`2*A035182(2*n+1)`
-/

namespace A397518.P16069416967667913620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A035182 (2 * n + 1)

end

end A397518.P16069416967667913620

namespace A397518

/-- `2*A035182(2*n+1)` -/
def P16069416967667913620.Spec : Prop :=
  ∀ n, P16069416967667913620.a n = A397518 n

end A397518

/-! ## A397518.P1610878408715360954

`A035162(2*n+1)+A035162(2*n+1)`
-/

namespace A397518.P1610878408715360954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035162 (2 * n + 1) + A035162 (2 * n + 1)

end

end A397518.P1610878408715360954

namespace A397518

/-- `A035162(2*n+1)+A035162(2*n+1)` -/
def P1610878408715360954.Spec : Prop :=
  ∀ n, P1610878408715360954.a n = A397518 n

/-- Found by the tactic `unfold_references`. -/
theorem P1610878408715360954.correct : P1610878408715360954.Spec := by
  intro n
  simp only [A397518, Nat.add_sub_cancel, A397518.P1610878408715360954.a, A397518.P10071459291646654644.a, A035162, A035162.P985168465731373250.a, A133827, A133827.P13919680985496141564.a, A051000, A051000.P10741678327637826520.f1, A051000.P10741678327637826520.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A397518

/-! ## A397518.P15169183023767245277

`A110399(2*n+1)+A110399(2*n+1)`
-/

namespace A397518.P15169183023767245277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110399 (2 * n + 1) + A110399 (2 * n + 1)

end

end A397518.P15169183023767245277

namespace A397518

/-- `A110399(2*n+1)+A110399(2*n+1)` -/
def P15169183023767245277.Spec : Prop :=
  ∀ n, P15169183023767245277.a n = A397518 n

end A397518

/-! ## A397518.P9823847403323412086

`A121454(2*n+1)+A121454(2*n+1)`
-/

namespace A397518.P9823847403323412086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121454 (2 * n + 1) + A121454 (2 * n + 1)

end

end A397518.P9823847403323412086

namespace A397518

/-- `A121454(2*n+1)+A121454(2*n+1)` -/
def P9823847403323412086.Spec : Prop :=
  ∀ n, P9823847403323412086.a n = A397518 n

end A397518

/-! ## A397518.P16293582114834011991

`A035182(2+4*n)`
-/

namespace A397518.P16293582114834011991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035182 (2 + 4 * n)

end

end A397518.P16293582114834011991

namespace A397518

/-- `A035182(2+4*n)` -/
def P16293582114834011991.Spec : Prop :=
  ∀ n, P16293582114834011991.a n = A397518 n

end A397518

/-! ## A397518.P4707266767804390939

`A233431(8*n+4)`
-/

namespace A397518.P4707266767804390939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233431 (8 * n + 4)

end

end A397518.P4707266767804390939

namespace A397518

/-- `A233431(8*n+4)` -/
def P4707266767804390939.Spec : Prop :=
  ∀ n, P4707266767804390939.a n = A397518 n

end A397518

/-! ## A397518.P9649768840085141844

`A110399(A051062(n))`
-/

namespace A397518.P9649768840085141844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110399 (A051062 n).toNat

end

end A397518.P9649768840085141844

namespace A397518

/-- `A110399(A051062(n))` -/
def P9649768840085141844.Spec : Prop :=
  ∀ n, P9649768840085141844.a n = A397518 n

end A397518

/-! ## A397518.P15542875491418735004

`A209454(2*n+1)/A000129(2*n+1)`
-/

namespace A397518.P15542875491418735004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209454 (2 * n + 1) : ℚ) / (A000129 (2 * n + 1) : ℚ)

end

end A397518.P15542875491418735004

namespace A397518

/-- `A209454(2*n+1)/A000129(2*n+1)` -/
def P15542875491418735004.Spec : Prop :=
  ∀ n, P15542875491418735004.a n = (A397518 n : ℚ)

end A397518

/-! ## A397518.P17025249469504684715

`A209455(2*n+1)/A000129(2*n+1)`
-/

namespace A397518.P17025249469504684715
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209455 (2 * n + 1) : ℚ) / (A000129 (2 * n + 1) : ℚ)

end

end A397518.P17025249469504684715

namespace A397518

/-- `A209455(2*n+1)/A000129(2*n+1)` -/
def P17025249469504684715.Spec : Prop :=
  ∀ n, P17025249469504684715.a n = (A397518 n : ℚ)

end A397518

/-!
# A397524: Numbers k such that the sums of the digits of k^2, k^3 and k^4 coincide, excluding multiples of 10.

The programs for A397524, there is no canonical definition to state claims against.
-/

/-! ## A397524.P9182949463461649419

`A176760(A299205(n+1))`
-/

namespace A397524.P9182949463461649419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176760 (A299205 (n + 1)).toNat

end

end A397524.P9182949463461649419

/-!
# A397526: Number of ways to write 6*n as p + q, where p and q are primes such that 2*p+1 and 4*q+1 are also prime.

The programs for A397526, there is no canonical definition to state claims against.
-/

/-! ## A397526.P1236978373464473686

`A399607(A334496(n+2))`
-/

namespace A397526.P1236978373464473686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399607 (A334496 (n + 2)).toNat

end

end A397526.P1236978373464473686

/-! ## A397526.P4270729304496948589

`A001221(A394465(n+4)+2)`
-/

namespace A397526.P4270729304496948589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A394465 (n + 4) + 2).toNat

end

end A397526.P4270729304496948589

/-! ## A397526.P7873620273774933943

`A275806(A049417(n+1)+A003432(n))`
-/

namespace A397526.P7873620273774933943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 (A049417 (n + 1) + A003432 n).toNat

end

end A397526.P7873620273774933943

/-! ## A397526.P6478678170368465454

`A165413(A003229(n)*A043276(n+1))`
-/

namespace A397526.P6478678170368465454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165413 (A003229 n * A043276 (n + 1)).toNat

end

end A397526.P6478678170368465454

/-!
# A397535: a(n) = Sum_{k=0..n} binomial(n+3*k-4,k).

The programs for A397535, there is no canonical definition to state claims against.
-/

/-! ## A397535.P6811743961676492442

`A008612(A390414(n)+2)`
-/

namespace A397535.P6811743961676492442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (A390414 n + 2).toNat

end

end A397535.P6811743961676492442

/-!
# A397536: a(n) = Sum_{k=0..n} binomial(n+4*k-5,k).

The programs for A397536, there is no canonical definition to state claims against.
-/

/-! ## A397536.P13738157287092753849

`A368097(A014217(n))+A289616(2*n)`
-/

namespace A397536.P13738157287092753849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368097 (A014217 n).toNat + A289616 (2 * n)

end

end A397536.P13738157287092753849

/-!
# A397537: a(n) = Sum_{k=0..n} binomial(n+5*k-6,k).

The programs for A397537, there is no canonical definition to state claims against.
-/

/-! ## A397537.P2125091787627657706

`A004482(xor(A000196(n), A051560(n)))`
-/

namespace A397537.P2125091787627657706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004482 (Int.xor (A000196 n) (A051560 n)).toNat

end

end A397537.P2125091787627657706

/-!
# A397538: a(n) = Sum_{k=0..n} binomial(2*n+3*k-4,k).

The programs for A397538, there is no canonical definition to state claims against.
-/

/-! ## A397538.P4686057476113410032

`A284818(A000108(2*n)+A000108(n))-A284818(n+1)`
-/

namespace A397538.P4686057476113410032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284818 (A000108 (2 * n) + A000108 n).toNat - A284818 (n + 1)

end

end A397538.P4686057476113410032

/-!
# A397541: a(n) = Sum_{k=0..n} binomial(2*n+3*k,k).

The programs for A397541, the canonical program `A397541.P17184798670229268133` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397541 has offset 0).

The definition of A397541 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(2*n+3*#, #)]` (program `A397541.P17184798670229268133`, by `A397541.P17184798670229268133.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A397541.P17184798670229268133

`∑{#}[n, C(2*n+3*#, #)]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397541

/-- `∑{#}[n, C(2*n+3*#, #)]` -/
def P17184798670229268133.Spec : Prop :=
  ∀ n, (P17184798670229268133.a n : ℤ) = A397541 n

theorem P17184798670229268133.correct : P17184798670229268133.Spec := by
  intro n
  simp only [A397541]

end A397541

/-!
# A397546: Number of rooted unlabeled 8-gonal cacti having n blocks.

The programs for A397546, there is no canonical definition to state claims against.
-/

/-! ## A397546.P13816896420228830853

`A332648(eq[8, A004736(n+1)])`
-/

namespace A397546.P13816896420228830853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332648 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A397546.P13816896420228830853

/-!
# A397547: a(n) = numerator of A069835(n)/2^n.

The programs for A397547, there is no canonical definition to state claims against.
-/

/-! ## A397547.P6507520749417607132

`A006530(∑{#}[n, 3^#*C(n, #)²])`
-/

namespace A397547.P6507520749417607132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (∑ k ∈ Finset.range (f1 n + 1), 3 ^ k * Nat.choose n k ^ 2)

end

end A397547.P6507520749417607132

/-!
# A397549: Multiplicative with a(p^e) = (e+1)^2*(e+2)/2.

The programs for A397549, the canonical program `A397549.P9260473788895763969` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397549 has offset 1).

The definition of A397549 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397549.P9260473788895763969

`∑{d}[n+1, A061391(#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A397549

/-- `∑{d}[n+1, A061391(#)]` -/
def P9260473788895763969.Spec : Prop :=
  ∀ n, P9260473788895763969.a n = A397549 (n + 1)

theorem P9260473788895763969.correct : P9260473788895763969.Spec := by
  intro n
  simp only [A397549, Nat.add_sub_cancel]

end A397549

/-! ## A397549.P1061554617426230144

`∑{d}[n+1, A000005(#^3)*A000005((n+1)/#)]`
-/

namespace A397549.P1061554617426230144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000005 (d ^ 3) * A000005 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A397549.P1061554617426230144

namespace A397549

/-- `∑{d}[n+1, A000005(#^3)*A000005((n+1)/#)]` -/
def P1061554617426230144.Spec : Prop :=
  ∀ n, P1061554617426230144.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P14541429015138028797

`∏{e}[n+1, #+1]*A007425(n+1)`
-/

namespace A397549.P14541429015138028797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) * A007425 (n + 1)

end

end A397549.P14541429015138028797

namespace A397549

/-- `∏{e}[n+1, #+1]*A007425(n+1)` -/
def P14541429015138028797.Spec : Prop :=
  ∀ n, P14541429015138028797.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P7798726210686781116

`Δ[A006218(n)]*∏{e}[n+1, C(#+2, 2)]`
-/

namespace A397549.P7798726210686781116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * ((∏ p ∈ Nat.primeFactors (f2 n), Nat.choose (Nat.factorization (f2 n) p + 2) 2 : ℕ) : ℤ)

end

end A397549.P7798726210686781116

namespace A397549

/-- `Δ[A006218(n)]*∏{e}[n+1, C(#+2, 2)]` -/
def P7798726210686781116.Spec : Prop :=
  ∀ n, P7798726210686781116.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P12530197795285253241

`∏{e}[1+n, C(#+2, 2)]*A000005(n+1)`
-/

namespace A397549.P12530197795285253241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), Nat.choose (Nat.factorization (f1 n) p + 2) 2 : ℕ) : ℤ) * A000005 (n + 1)

end

end A397549.P12530197795285253241

namespace A397549

/-- `∏{e}[1+n, C(#+2, 2)]*A000005(n+1)` -/
def P12530197795285253241.Spec : Prop :=
  ∀ n, P12530197795285253241.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P15959230427754656466

`∑{d}[n+1, A000005(#)]*∏{e}[n+1, #+1]`
-/

namespace A397549.P15959230427754656466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), A000005 d) * ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℤ)

end

end A397549.P15959230427754656466

namespace A397549

/-- `∑{d}[n+1, A000005(#)]*∏{e}[n+1, #+1]` -/
def P15959230427754656466.Spec : Prop :=
  ∀ n, P15959230427754656466.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P17062479694936145783

`∑{d}[n+1, gcd(n, #)]*∏{e}[n+1, A253145(#)]`
-/

namespace A397549.P17062479694936145783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d : ℕ) : ℤ) * (∏ p ∈ Nat.primeFactors (f2 n), A253145 (Nat.factorization (f2 n) p))

end

end A397549.P17062479694936145783

namespace A397549

/-- `∑{d}[n+1, gcd(n, #)]*∏{e}[n+1, A253145(#)]` -/
def P17062479694936145783.Spec : Prop :=
  ∀ n, P17062479694936145783.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P7070044336630116403

`(A032741(n+1)+1)*∏{e}[n+1, C(#+2, 2)]`
-/

namespace A397549.P7070044336630116403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A032741 (n + 1) + 1) * ((∏ p ∈ Nat.primeFactors (f1 n), Nat.choose (Nat.factorization (f1 n) p + 2) 2 : ℕ) : ℤ)

end

end A397549.P7070044336630116403

namespace A397549

/-- `(A032741(n+1)+1)*∏{e}[n+1, C(#+2, 2)]` -/
def P7070044336630116403.Spec : Prop :=
  ∀ n, P7070044336630116403.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P4725918527004377691

`A000005(n+1)*A007425(n+1)`
-/

namespace A397549.P4725918527004377691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) * A007425 (n + 1)

end

end A397549.P4725918527004377691

namespace A397549

/-- `A000005(n+1)*A007425(n+1)` -/
def P4725918527004377691.Spec : Prop :=
  ∀ n, P4725918527004377691.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P8677038116113536780

`A129628(n+1)*A133700(n+1)`
-/

namespace A397549.P8677038116113536780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129628 (n + 1) * A133700 (n + 1)

end

end A397549.P8677038116113536780

namespace A397549

/-- `A129628(n+1)*A133700(n+1)` -/
def P8677038116113536780.Spec : Prop :=
  ∀ n, P8677038116113536780.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P1067316274138174665

`∑{d}[n+1, A007425(#)*A074816((n+1)/#)]`
-/

namespace A397549.P1067316274138174665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007425 d * A074816 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A397549.P1067316274138174665

namespace A397549

/-- `∑{d}[n+1, A007425(#)*A074816((n+1)/#)]` -/
def P1067316274138174665.Spec : Prop :=
  ∀ n, P1067316274138174665.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P11410058952401933897

`∑{d}[n+1, A007426(#)*A074823((n+1)/#)]`
-/

namespace A397549.P11410058952401933897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007426 d * A074823 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A397549.P11410058952401933897

namespace A397549

/-- `∑{d}[n+1, A007426(#)*A074823((n+1)/#)]` -/
def P11410058952401933897.Spec : Prop :=
  ∀ n, P11410058952401933897.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P2092011785493305100

`∑{d}[n+1, A035116(#)*A055076((n+1)/#)]`
-/

namespace A397549.P2092011785493305100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A035116 d * A055076 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A397549.P2092011785493305100

namespace A397549

/-- `∑{d}[n+1, A035116(#)*A055076((n+1)/#)]` -/
def P2092011785493305100.Spec : Prop :=
  ∀ n, P2092011785493305100.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P7920903434052824597

`∑{d}[n+1, A062367(#)*A162511((n+1)/#)]`
-/

namespace A397549.P7920903434052824597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A062367 d * A162511 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A397549.P7920903434052824597

namespace A397549

/-- `∑{d}[n+1, A062367(#)*A162511((n+1)/#)]` -/
def P7920903434052824597.Spec : Prop :=
  ∀ n, P7920903434052824597.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P13734527852675403855

`∑{d}[n+1, A322328(#)*A400140((n+1)/#)]`
-/

namespace A397549.P13734527852675403855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A322328 d * A400140 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A397549.P13734527852675403855

namespace A397549

/-- `∑{d}[n+1, A322328(#)*A400140((n+1)/#)]` -/
def P13734527852675403855.Spec : Prop :=
  ∀ n, P13734527852675403855.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P13409674903587923370

`(A006218(n+1)-A006218(n))*A007425(n+1)`
-/

namespace A397549.P13409674903587923370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006218 (n + 1) - A006218 n) * A007425 (n + 1)

end

end A397549.P13409674903587923370

namespace A397549

/-- `(A006218(n+1)-A006218(n))*A007425(n+1)` -/
def P13409674903587923370.Spec : Prop :=
  ∀ n, P13409674903587923370.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P14692648388183358153

`A007425(n+1)+A007425(n+1)*A032741(n+1)`
-/

namespace A397549.P14692648388183358153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007425 (n + 1) + A007425 (n + 1) * A032741 (n + 1)

end

end A397549.P14692648388183358153

namespace A397549

/-- `A007425(n+1)+A007425(n+1)*A032741(n+1)` -/
def P14692648388183358153.Spec : Prop :=
  ∀ n, P14692648388183358153.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P4254043678098123506

`(A238952(n+1)+A000005(n+1))*A000005(n+1)`
-/

namespace A397549.P4254043678098123506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A238952 (n + 1) + A000005 (n + 1)) * A000005 (n + 1)

end

end A397549.P4254043678098123506

namespace A397549

/-- `(A238952(n+1)+A000005(n+1))*A000005(n+1)` -/
def P4254043678098123506.Spec : Prop :=
  ∀ n, P4254043678098123506.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P12955331840411429714

`(A007429(n+1)-A069913(n+1))*A000005(n+1)`
-/

namespace A397549.P12955331840411429714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007429 (n + 1) - A069913 (n + 1)) * A000005 (n + 1)

end

end A397549.P12955331840411429714

namespace A397549

/-- `(A007429(n+1)-A069913(n+1))*A000005(n+1)` -/
def P12955331840411429714.Spec : Prop :=
  ∀ n, P12955331840411429714.a n = A397549 (n + 1)

end A397549

/-! ## A397549.P459891645678990060

`(A007425(n+1)-A238952(n+1))*A007425(n+1)`
-/

namespace A397549.P459891645678990060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007425 (n + 1) - A238952 (n + 1)) * A007425 (n + 1)

end

end A397549.P459891645678990060

namespace A397549

/-- `(A007425(n+1)-A238952(n+1))*A007425(n+1)` -/
def P459891645678990060.Spec : Prop :=
  ∀ n, P459891645678990060.a n = A397549 (n + 1)

end A397549

/-!
# A397553: Number of nonisomorphic relations on an n-set having the diamond property.

The programs for A397553, there is no canonical definition to state claims against.
-/

/-! ## A397553.P12466563269710968232

`∑[A396016(n)]`
-/

namespace A397553.P12466563269710968232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396016 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397553.P12466563269710968232

/-! ## A397553.P13929321471257764693

`∑{#}[A127379(n), A396016(#)]`
-/

namespace A397553.P13929321471257764693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127379 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A396016 k

end

end A397553.P13929321471257764693

/-! ## A397553.P13889301789619184752

`∑{#}[A130371(n), A396016(#)]`
-/

namespace A397553.P13889301789619184752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130371 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A396016 k

end

end A397553.P13889301789619184752

/-!
# A397554: a(n) is the least k such that sigma(k) > sigma(k-1)*n, where sigma(k) = A000203(k) is sum of divisors of k.

The programs for A397554, there is no canonical definition to state claims against.
-/

/-! ## A397554.P10730831797472333985

`A058197(A096570(3*n+1)*(n+1)+1)+1`
-/

namespace A397554.P10730831797472333985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058197 (A096570 (3 * n + 1) * (n + 1 : ℤ) + 1).toNat + 1

end

end A397554.P10730831797472333985

/-!
# A397556: Sequence where k is appended after every k^3 occurrences of 1, with multiple values following a 1 listed in order.

The programs for A397556, there is no canonical definition to state claims against.
-/

/-! ## A397556.P15561095580769986393

`A124010(A381542(3*n+5))`
-/

namespace A397556.P15561095580769986393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124010 (A381542 (3 * n + 5)).toNat

end

end A397556.P15561095580769986393

/-! ## A397556.P1600949138481421178

`gcd(A210840(n), A260534(n))`
-/

namespace A397556.P1600949138481421178
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A210840 n) (A260534 n)

end

end A397556.P1600949138481421178

/-! ## A397556.P10021557953068816193

`gcd(A306245(n), A392535(n+1))`
-/

namespace A397556.P10021557953068816193
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A306245 n) (A392535 (n + 1))

end

end A397556.P10021557953068816193

/-! ## A397556.P4696802177111804561

`gcd(Δ[A269319(n+5)], A290105(2*n+5))`
-/

namespace A397556.P4696802177111804561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269319 (n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A290105 (2 * n + 5))

end

end A397556.P4696802177111804561

/-! ## A397556.P17251059715309113066

`gcd(A082014(A186020(n)), A306245(n))`
-/

namespace A397556.P17251059715309113066
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A082014 (A186020 n).toNat) (A306245 n)

end

end A397556.P17251059715309113066

/-!
# A397559: a(n) is the number of inclusion-minimal balanced supports among binomial(n, 0), ..., binomial(n, floor((n-1)/2)).

The programs for A397559, there is no canonical definition to state claims against.
-/

/-! ## A397559.P15425908431150383599

`A367398(n)%A350333(A003114(n))`
-/

namespace A397559.P15425908431150383599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A367398 n) (A350333 (A003114 n).toNat)

end

end A397559.P15425908431150383599

/-! ## A397559.P1326154343608898233

`A269243(A007733(n+1)*A253564(n+1))`
-/

namespace A397559.P1326154343608898233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269243 (A007733 (n + 1) * A253564 (n + 1)).toNat

end

end A397559.P1326154343608898233

/-!
# A397560: a(n) = ceiling(8*n/7) + [n == 6 (mod 7)].

The programs for A397560, the canonical program `A397560.P10315512801496396410` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397560 has offset 0).

The definition of A397560 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397560.P3162571626032435721

`ogf((2x+x^2+x^3+x^4+x^5+2x^6)/(1-x-x^7+x^8))`
-/

namespace A397560.P3162571626032435721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1, 2] [1, -1, 0, 0, 0, 0, 0, -1, 1] n

end

end A397560.P3162571626032435721

namespace A397560

/-- `ogf((2x+x^2+x^3+x^4+x^5+2x^6)/(1-x-x^7+x^8))` -/
def P3162571626032435721.Spec : Prop :=
  ∀ n, P3162571626032435721.a n = A397560 n

/-- Found by the tactic `generating_function`. -/
theorem P3162571626032435721.correct : P3162571626032435721.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397560, Nat.add_sub_cancel, A397560.P3162571626032435721.a, A397560.P10315512801496396410.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397560

/-! ## A397560.P10315512801496396410

`a(n-1)+a(n-7)-a(n-8)` with `a(0)=0, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=8, a(7)=8`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397560

/-- `a(n-1)+a(n-7)-a(n-8)` -/
def P10315512801496396410.Spec : Prop :=
  ∀ n, P10315512801496396410.a n = A397560 n

theorem P10315512801496396410.correct : P10315512801496396410.Spec := by
  intro n
  simp only [A397560]

end A397560

/-! ## A397560.P17168383605971693075

`Δ[floor((2*n)²/7)]`
-/

namespace A397560.P17168383605971693075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 : ℚ) / 7⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A397560.P17168383605971693075

namespace A397560

/-- `Δ[floor((2*n)²/7)]` -/
def P17168383605971693075.Spec : Prop :=
  ∀ n, P17168383605971693075.a n = A397560 n

end A397560

/-! ## A397560.P12809197935144169517

`∑[row((2*n)²%7)]`
-/

namespace A397560.P12809197935144169517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow ((2 * n) ^ 2 % 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397560.P12809197935144169517

namespace A397560

/-- `∑[row((2*n)²%7)]` -/
def P12809197935144169517.Spec : Prop :=
  ∀ n, (P12809197935144169517.a n : ℤ) = A397560 n

end A397560

/-! ## A397560.P7107097623747758836

`gcd(4, a(n-1))%3+a(n-2)+1` with `a(0)=0, a(1)=2`
-/

namespace A397560.P7107097623747758836
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  Nat.gcd 4 (a (n - 1)) % 3 + (a (n - 2) + 1)

end

end A397560.P7107097623747758836

namespace A397560

/-- `gcd(4, a(n-1))%3+a(n-2)+1` -/
def P7107097623747758836.Spec : Prop :=
  ∀ n, (P7107097623747758836.a n : ℤ) = A397560 n

end A397560

/-! ## A397560.P15181178583416939167

`A109720(n)+A047595(n+1)`
-/

namespace A397560.P15181178583416939167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109720 n + A047595 (n + 1)

end

end A397560.P15181178583416939167

namespace A397560

/-- `A109720(n)+A047595(n+1)` -/
def P15181178583416939167.Spec : Prop :=
  ∀ n, P15181178583416939167.a n = A397560 n

end A397560

/-! ## A397560.P1531750408306295137

`Δ[A251418(n)]+n`
-/

namespace A397560.P1531750408306295137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251418 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A397560.P1531750408306295137

namespace A397560

/-- `Δ[A251418(n)]+n` -/
def P1531750408306295137.Spec : Prop :=
  ∀ n, P1531750408306295137.a n = A397560 n

end A397560

/-! ## A397560.P9291748838362540284

`A099479(A060107(n+1))`
-/

namespace A397560.P9291748838362540284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099479 (A060107 (n + 1)).toNat

end

end A397560.P9291748838362540284

namespace A397560

/-- `A099479(A060107(n+1))` -/
def P9291748838362540284.Spec : Prop :=
  ∀ n, P9291748838362540284.a n = A397560 n

end A397560

/-! ## A397560.P8216438859640868710

`A004523(A082977(n+2))`
-/

namespace A397560.P8216438859640868710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 (A082977 (n + 2)).toNat

end

end A397560.P8216438859640868710

namespace A397560

/-- `A004523(A082977(n+2))` -/
def P8216438859640868710.Spec : Prop :=
  ∀ n, P8216438859640868710.a n = A397560 n

end A397560

/-! ## A397560.P18104893989210062144

`A322042(A083034(n+2))`
-/

namespace A397560.P18104893989210062144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322042 (A083034 (n + 2)).toNat

end

end A397560.P18104893989210062144

namespace A397560

/-- `A322042(A083034(n+2))` -/
def P18104893989210062144.Spec : Prop :=
  ∀ n, P18104893989210062144.a n = A397560 n

end A397560

/-! ## A397560.P5762778800098009694

`A302255(2*n)`
-/

namespace A397560.P5762778800098009694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302255 (2 * n)

end

end A397560.P5762778800098009694

namespace A397560

/-- `A302255(2*n)` -/
def P5762778800098009694.Spec : Prop :=
  ∀ n, P5762778800098009694.a n = A397560 n

end A397560

/-! ## A397560.P16902301751792840688

`2*n-A057355(A057359(2*n))`
-/

namespace A397560.P16902301751792840688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A057355 (A057359 (2 * n)).toNat

end

end A397560.P16902301751792840688

namespace A397560

/-- `2*n-A057355(A057359(2*n))` -/
def P16902301751792840688.Spec : Prop :=
  ∀ n, P16902301751792840688.a n = A397560 n

end A397560

/-! ## A397560.P10758495574136251781

`A090223(2*n+1-A057356(2*n+1))`
-/

namespace A397560.P10758495574136251781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090223 ((2 * n + 1 : ℤ) - A057356 (2 * n + 1)).toNat

end

end A397560.P10758495574136251781

namespace A397560

/-- `A090223(2*n+1-A057356(2*n+1))` -/
def P10758495574136251781.Spec : Prop :=
  ∀ n, P10758495574136251781.a n = A397560 n

end A397560

/-! ## A397560.P2293928263259036500

`A173711(A310372(n+1))`
-/

namespace A397560.P2293928263259036500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173711 (A310372 (n + 1)).toNat

end

end A397560.P2293928263259036500

namespace A397560

/-- `A173711(A310372(n+1))` -/
def P2293928263259036500.Spec : Prop :=
  ∀ n, P2293928263259036500.a n = A397560 n

end A397560

/-! ## A397560.P6788884583548970060

`A313046(2*n+1)%(2*n+1)`
-/

namespace A397560.P6788884583548970060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A313046 (2 * n + 1)) (2 * n + 1 : ℤ)

end

end A397560.P6788884583548970060

namespace A397560

/-- `A313046(2*n+1)%(2*n+1)` -/
def P6788884583548970060.Spec : Prop :=
  ∀ n, P6788884583548970060.a n = A397560 n

end A397560

/-! ## A397560.P11442635293397793911

`A313051(2*n+1)%(2*n+1)`
-/

namespace A397560.P11442635293397793911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A313051 (2 * n + 1)) (2 * n + 1 : ℤ)

end

end A397560.P11442635293397793911

namespace A397560

/-- `A313051(2*n+1)%(2*n+1)` -/
def P11442635293397793911.Spec : Prop :=
  ∀ n, P11442635293397793911.a n = A397560 n

end A397560

/-! ## A397560.P9841360479210571881

`∑[1-A014016(n²)]`
-/

namespace A397560.P9841360479210571881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A014016 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397560.P9841360479210571881

namespace A397560

/-- `∑[1-A014016(n²)]` -/
def P9841360479210571881.Spec : Prop :=
  ∀ n, P9841360479210571881.a n = A397560 n

end A397560

/-! ## A397560.P12502841599323081853

`∑[1-A131372(n²)]`
-/

namespace A397560.P12502841599323081853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A131372 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397560.P12502841599323081853

namespace A397560

/-- `∑[1-A131372(n²)]` -/
def P12502841599323081853.Spec : Prop :=
  ∀ n, P12502841599323081853.a n = A397560 n

end A397560

/-!
# A397563: a(n) = Sum_{k=0..n} binomial(3*n+3*k,k).

The programs for A397563, the canonical program `A397563.P2417718872384134828` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397563 has offset 0).

The definition of A397563 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(3*n+3*#, #)]` (program `A397563.P2417718872384134828`, by `A397563.P2417718872384134828.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A397563.P2417718872384134828

`∑{#}[n, C(3*n+3*#, #)]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397563

/-- `∑{#}[n, C(3*n+3*#, #)]` -/
def P2417718872384134828.Spec : Prop :=
  ∀ n, (P2417718872384134828.a n : ℤ) = A397563 n

theorem P2417718872384134828.correct : P2417718872384134828.Spec := by
  intro n
  simp only [A397563]

end A397563

/-!
# A397564: a(n) = Sum_{k=0..n} binomial(2*n+4*k,k).

The programs for A397564, the canonical program `A397564.P1344736836338881572` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397564 has offset 0).

The definition of A397564 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(2*n+4*#, #)]` (program `A397564.P1344736836338881572`, by `A397564.P1344736836338881572.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A397564.P1344736836338881572

`∑{#}[n, C(2*n+4*#, #)]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397564

/-- `∑{#}[n, C(2*n+4*#, #)]` -/
def P1344736836338881572.Spec : Prop :=
  ∀ n, (P1344736836338881572.a n : ℤ) = A397564 n

theorem P1344736836338881572.correct : P1344736836338881572.Spec := by
  intro n
  simp only [A397564]

end A397564

/-!
# A397566: a(0) = 0; for n >= 1, a(n) is the smallest number whose Hamming distance from a(n-1) is n^2.

The programs for A397566, there is no canonical definition to state claims against.
-/

/-! ## A397566.P5903795297478422306

`2^n²-(a(n-1)+1)` with `a(0)=0`
-/

namespace A397566.P5903795297478422306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (2 ^ n ^ 2 : ℤ) - (a (n - 1) + 1)

end

end A397566.P5903795297478422306

/-! ## A397566.P8003808941681725323

`2^n²-1-a(n-1)` with `a(0)=0`
-/

namespace A397566.P8003808941681725323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (2 ^ n ^ 2 : ℤ) - 1 - a (n - 1)

end

end A397566.P8003808941681725323

/-! ## A397566.P15271797234362063325

`(2^n)^n-a(n-1)-1` with `a(0)=0`
-/

namespace A397566.P15271797234362063325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((2 ^ n) ^ n : ℤ) - a (n - 1) - 1

end

end A397566.P15271797234362063325

/-! ## A397566.P17565507619529038216

`xor(A002416(n)-1, a(n-1))` with `a(0)=0`
-/

namespace A397566.P17565507619529038216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.xor (A002416 n - 1) (a (n - 1))

end

end A397566.P17565507619529038216

/-! ## A397566.P14722539902640583332

`abs(∑[(2^n²-1)*A033999(n)])`
-/

namespace A397566.P14722539902640583332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ n ^ 2 : ℤ) - 1) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A397566.P14722539902640583332

/-!
# A397567: a(n) = Sum_{k=0..n} binomial(4*n+2*k-2,k).

The programs for A397567, the canonical program `A397567.P5368808541288953102` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397567 has offset 0).

The definition of A397567 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397567.P5368808541288953102

`∑{#}[n, (-1)^#*C(6*n+#, n-#)]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397567

/-- `∑{#}[n, (-1)^#*C(6*n+#, n-#)]` -/
def P5368808541288953102.Spec : Prop :=
  ∀ n, P5368808541288953102.a n = A397567 n

theorem P5368808541288953102.correct : P5368808541288953102.Spec := by
  intro n
  simp only [A397567]

end A397567

/-! ## A397567.P6516302766116466691

`A397515(n)+A397512(n)`
-/

namespace A397567.P6516302766116466691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397515 n + A397512 n

end

end A397567.P6516302766116466691

namespace A397567

/-- `A397515(n)+A397512(n)` -/
def P6516302766116466691.Spec : Prop :=
  ∀ n, P6516302766116466691.a n = A397567 n

end A397567

/-! ## A397567.P11541791450319996947

`A397507(n)+2*A397515(n)`
-/

namespace A397567.P11541791450319996947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397507 n + 2 * A397515 n

end

end A397567.P11541791450319996947

namespace A397567

/-- `A397507(n)+2*A397515(n)` -/
def P11541791450319996947.Spec : Prop :=
  ∀ n, P11541791450319996947.a n = A397567 n

end A397567

/-! ## A397567.P5691117010842447954

`2*A397512(n)-A397507(n)`
-/

namespace A397567.P5691117010842447954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A397512 n - A397507 n

end

end A397567.P5691117010842447954

namespace A397567

/-- `2*A397512(n)-A397507(n)` -/
def P5691117010842447954.Spec : Prop :=
  ∀ n, P5691117010842447954.a n = A397567 n

end A397567

/-! ## A397567.P14534219443799137801

`A397515(n)%A397539(n)+A397515(n)+A397507(n)`
-/

namespace A397567.P14534219443799137801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A397515 n) (A397539 n) + (A397515 n + A397507 n)

end

end A397567.P14534219443799137801

namespace A397567

/-- `A397515(n)%A397539(n)+A397515(n)+A397507(n)` -/
def P14534219443799137801.Spec : Prop :=
  ∀ n, P14534219443799137801.a n = A397567 n

end A397567

/-!
# A397568: a(n) = Sum_{k=0..n} binomial(4*n+2*k-1,k).

The programs for A397568, the canonical program `A397568.P13232104325450482709` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397568 has offset 0).

The definition of A397568 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397568.P13232104325450482709

`∑{#}[n, (-1)^#*C(6*n+#+1, n-#)]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397568

/-- `∑{#}[n, (-1)^#*C(6*n+#+1, n-#)]` -/
def P13232104325450482709.Spec : Prop :=
  ∀ n, P13232104325450482709.a n = A397568 n

theorem P13232104325450482709.correct : P13232104325450482709.Spec := by
  intro n
  simp only [A397568]

end A397568

/-!
# A397569: a(1) = 0; for n >= 2, a(n) is the smallest number whose Hamming distance from a(n-1) is Fibonacci(n).

The programs for A397569, there is no canonical definition to state claims against.
-/

/-! ## A397569.P3279670539923369769

`A063896(n+1)-a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A397569.P3279670539923369769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A063896 (n + 1) - a (n - 1)

end

end A397569.P3279670539923369769

/-! ## A397569.P15249698828715472073

`A000225(A000045(n+1))-a(n-1)` with `a(0)=0`
-/

namespace A397569.P15249698828715472073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A000225 (A000045 (n + 1)).toNat - a (n - 1)

end

end A397569.P15249698828715472073

/-!
# A397570: Number of permutations p of [n+3] such that |p(i+1)-p(i)| <> n for all 1 <= i < n+3.

The programs for A397570, there is no canonical definition to state claims against.
-/

/-! ## A397570.P17788126744668156494

`A168003(A005130(n))-A250120(n)`
-/

namespace A397570.P17788126744668156494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168003 (A005130 n).toNat - A250120 n

end

end A397570.P17788126744668156494

/-!
# A397573: Number of partitions of {1,...,4*n} into 4-element subsets {w,x,y,z} satisfying w+x=y+z.

The programs for A397573, there is no canonical definition to state claims against.
-/

/-! ## A397573.P7713050196463753271

`A121585(A058331(n+1))`
-/

namespace A397573.P7713050196463753271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121585 (A058331 (n + 1)).toNat

end

end A397573.P7713050196463753271

/-!
# A397574: Numbers m such that rad(m)^omega(m) = m.

The programs for A397574, the canonical program `A397574.P946471567119300380` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397574 has offset 1).

The definition of A397574 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1260 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397574.P131674958481631238

`∩[A072774(n+1), A212166(n+1)]`
-/

namespace A397574.P131674958481631238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212166 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397574.P131674958481631238

namespace A397574

/-- `∩[A072774(n+1), A212166(n+1)]` -/
def P131674958481631238.Spec : Prop :=
  ∀ n, (P131674958481631238.a n : ℤ) = A397574 (n + 1)

end A397574

/-! ## A397574.P2515519696245753583

`filter[A336223(n+1), A174897(#)]`
-/

namespace A397574.P2515519696245753583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P2515519696245753583

namespace A397574

/-- `filter[A336223(n+1), A174897(#)]` -/
def P2515519696245753583.Spec : Prop :=
  ∀ n, P2515519696245753583.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P5665404416871843071

`filter[A336224(n+1), A174897(#)]`
-/

namespace A397574.P5665404416871843071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P5665404416871843071

namespace A397574

/-- `filter[A336224(n+1), A174897(#)]` -/
def P5665404416871843071.Spec : Prop :=
  ∀ n, P5665404416871843071.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P5338194525121737986

`filter[A389497(n+1), A174897(#)]`
-/

namespace A397574.P5338194525121737986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389497 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P5338194525121737986

namespace A397574

/-- `filter[A389497(n+1), A174897(#)]` -/
def P5338194525121737986.Spec : Prop :=
  ∀ n, P5338194525121737986.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P141338623199964328

`filter[A389499(n+1), A174897(#)]`
-/

namespace A397574.P141338623199964328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389499 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P141338623199964328

namespace A397574

/-- `filter[A389499(n+1), A174897(#)]` -/
def P141338623199964328.Spec : Prop :=
  ∀ n, P141338623199964328.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P4306472129912705575

`filter[A004709(n+1), A174897(#)]`
-/

namespace A397574.P4306472129912705575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P4306472129912705575

namespace A397574

/-- `filter[A004709(n+1), A174897(#)]` -/
def P4306472129912705575.Spec : Prop :=
  ∀ n, P4306472129912705575.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P11113373863242677090

`filter[A382065(n+1), A174897(#)]`
-/

namespace A397574.P11113373863242677090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382065 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P11113373863242677090

namespace A397574

/-- `filter[A382065(n+1), A174897(#)]` -/
def P11113373863242677090.Spec : Prop :=
  ∀ n, P11113373863242677090.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P5991079486765119573

`filter[A382063(n+1), A174897(#)]`
-/

namespace A397574.P5991079486765119573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382063 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P5991079486765119573

namespace A397574

/-- `filter[A382063(n+1), A174897(#)]` -/
def P5991079486765119573.Spec : Prop :=
  ∀ n, P5991079486765119573.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P17433606257388952621

`filter[A138302(n+1), A174897(#)]`
-/

namespace A397574.P17433606257388952621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138302 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P17433606257388952621

namespace A397574

/-- `filter[A138302(n+1), A174897(#)]` -/
def P17433606257388952621.Spec : Prop :=
  ∀ n, P17433606257388952621.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P11602146512806345489

`filter[A270428(n+1), A174897(#)]`
-/

namespace A397574.P11602146512806345489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270428 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P11602146512806345489

namespace A397574

/-- `filter[A270428(n+1), A174897(#)]` -/
def P11602146512806345489.Spec : Prop :=
  ∀ n, P11602146512806345489.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P7520386025885330569

`filter[A212167(n+1), A174897(#)]`
-/

namespace A397574.P7520386025885330569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212167 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P7520386025885330569

namespace A397574

/-- `filter[A212167(n+1), A174897(#)]` -/
def P7520386025885330569.Spec : Prop :=
  ∀ n, P7520386025885330569.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P11277039972188007207

`filter[A382200(n+1), A174897(#)]`
-/

namespace A397574.P11277039972188007207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382200 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P11277039972188007207

namespace A397574

/-- `filter[A382200(n+1), A174897(#)]` -/
def P11277039972188007207.Spec : Prop :=
  ∀ n, P11277039972188007207.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P10289652365552011063

`filter[A344742(n+1), A174897(#)]`
-/

namespace A397574.P10289652365552011063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344742 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P10289652365552011063

namespace A397574

/-- `filter[A344742(n+1), A174897(#)]` -/
def P10289652365552011063.Spec : Prop :=
  ∀ n, P10289652365552011063.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P382819208642989311

`filter[A335433(n+1), A174897(#)]`
-/

namespace A397574.P382819208642989311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P382819208642989311

namespace A397574

/-- `filter[A335433(n+1), A174897(#)]` -/
def P382819208642989311.Spec : Prop :=
  ∀ n, P382819208642989311.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P10969711377822180935

`filter[A361395(n+1), A174897(#)]`
-/

namespace A397574.P10969711377822180935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P10969711377822180935

namespace A397574

/-- `filter[A361395(n+1), A174897(#)]` -/
def P10969711377822180935.Spec : Prop :=
  ∀ n, P10969711377822180935.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P5672641948099071220

`filter[A390538(n+1), A174897(#)]`
-/

namespace A397574.P5672641948099071220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P5672641948099071220

namespace A397574

/-- `filter[A390538(n+1), A174897(#)]` -/
def P5672641948099071220.Spec : Prop :=
  ∀ n, P5672641948099071220.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P946471567119300380

`eq[n-1, ∑{e}[n, (n-1)/#]]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397574

/-- `eq[n-1, ∑{e}[n, (n-1)/#]]` -/
def P946471567119300380.Spec : Prop :=
  ∀ n, (P946471567119300380.a n : ℤ) = A397574 (n + 1)

theorem P946471567119300380.correct : P946471567119300380.Spec := by
  intro n
  simp only [A397574, Nat.add_sub_cancel]

end A397574

/-! ## A397574.P14777909790766830241

`filter[A362854(n+1), A174897(#)]`
-/

namespace A397574.P14777909790766830241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362854 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P14777909790766830241

namespace A397574

/-- `filter[A362854(n+1), A174897(#)]` -/
def P14777909790766830241.Spec : Prop :=
  ∀ n, P14777909790766830241.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P10926827679945999388

`filter[A363331(n+1), A174897(#)]`
-/

namespace A397574.P10926827679945999388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363331 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P10926827679945999388

namespace A397574

/-- `filter[A363331(n+1), A174897(#)]` -/
def P10926827679945999388.Spec : Prop :=
  ∀ n, P10926827679945999388.a n = A397574 (n + 1)

end A397574

/-! ## A397574.P3760876259358247957

`filter[A363334(n+1), A174897(#)]`
-/

namespace A397574.P3760876259358247957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363334 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A397574.P3760876259358247957

namespace A397574

/-- `filter[A363334(n+1), A174897(#)]` -/
def P3760876259358247957.Spec : Prop :=
  ∀ n, P3760876259358247957.a n = A397574 (n + 1)

end A397574

/-!
# A397579: a(n) = (4*Fibonacci(n) + Fibonacci(n+1))*Fibonacci(n+1)^3.

The programs for A397579, the canonical program `A397579.P16677952923156298384` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397579 has offset 0).

The definition of A397579 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(4*A000045(n)+A000045(n+1))*A000045(n+1)^3` (program `A397579.P16677952923156298384`, by `A397579.P16677952923156298384.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A397579.P5335551481281731098

`ogf((1+8x^2-3x^3)/(1-5x-15x^2+15x^3+5x^4-x^5))`
-/

namespace A397579.P5335551481281731098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 8, -3] [1, -5, -15, 15, 5, -1] n

end

end A397579.P5335551481281731098

namespace A397579

/-- `ogf((1+8x^2-3x^3)/(1-5x-15x^2+15x^3+5x^4-x^5))` -/
def P5335551481281731098.Spec : Prop :=
  ∀ n, P5335551481281731098.a n = A397579 n

end A397579

/-! ## A397579.P6571007466307689133

`A022095(n)*A056570(n+1)`
-/

namespace A397579.P6571007466307689133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n * A056570 (n + 1)

end

end A397579.P6571007466307689133

namespace A397579

/-- `A022095(n)*A056570(n+1)` -/
def P6571007466307689133.Spec : Prop :=
  ∀ n, P6571007466307689133.a n = A397579 n

end A397579

/-! ## A397579.P4910083274224497607

`A022095(n)*A000045(n+1)^3`
-/

namespace A397579.P4910083274224497607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022095 n * A000045 (n + 1) ^ 3

end

end A397579.P4910083274224497607

namespace A397579

/-- `A022095(n)*A000045(n+1)^3` -/
def P4910083274224497607.Spec : Prop :=
  ∀ n, P4910083274224497607.a n = A397579 n

end A397579

/-! ## A397579.P16677952923156298384

`(4*A000045(n)+A000045(n+1))*A000045(n+1)^3`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A397579

/-- `(4*A000045(n)+A000045(n+1))*A000045(n+1)^3` -/
def P16677952923156298384.Spec : Prop :=
  ∀ n, P16677952923156298384.a n = A397579 n

theorem P16677952923156298384.correct : P16677952923156298384.Spec := by
  intro n
  simp only [A397579]

end A397579

/-! ## A397579.P7185378516453240046

`A000045(n+1)²*(A000045(2*n+2)+2*A000045(n+1)*A000045(n))`
-/

namespace A397579.P7185378516453240046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) ^ 2 * (A000045 (2 * n + 2) + 2 * A000045 (n + 1) * A000045 n)

end

end A397579.P7185378516453240046

namespace A397579

/-- `A000045(n+1)²*(A000045(2*n+2)+2*A000045(n+1)*A000045(n))` -/
def P7185378516453240046.Spec : Prop :=
  ∀ n, P7185378516453240046.a n = A397579 n

end A397579

/-! ## A397579.P17065417241692011152

`(A007598(n)+A002878(n))*A007598(n+1)`
-/

namespace A397579.P17065417241692011152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007598 n + A002878 n) * A007598 (n + 1)

end

end A397579.P17065417241692011152

namespace A397579

/-- `(A007598(n)+A002878(n))*A007598(n+1)` -/
def P17065417241692011152.Spec : Prop :=
  ∀ n, P17065417241692011152.a n = A397579 n

end A397579

/-! ## A397579.P1939793766367328379

`A003482(n)+A226205(n+1)*A226205(n+1)`
-/

namespace A397579.P1939793766367328379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003482 n + A226205 (n + 1) * A226205 (n + 1)

end

end A397579.P1939793766367328379

namespace A397579

/-- `A003482(n)+A226205(n+1)*A226205(n+1)` -/
def P1939793766367328379.Spec : Prop :=
  ∀ n, P1939793766367328379.a n = A397579 n

end A397579

/-!
# A397580: a(n) = n*A122649(n) = n*((2*n - 1)!! - (2*n - 2)!!).

The programs for A397580, the canonical program `A397580.P8035210197760338808` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397580 has offset 1).

The definition of A397580 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397580.P8035210197760338808

`(n+1)*A122649(n+1)`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A397580

/-- `(n+1)*A122649(n+1)` -/
def P8035210197760338808.Spec : Prop :=
  ∀ n, P8035210197760338808.a n = A397580 (n + 1)

theorem P8035210197760338808.correct : P8035210197760338808.Spec := by
  intro n
  simp only [A397580, Nat.add_sub_cancel]

end A397580

/-! ## A397580.P14840329244881046534

`A001879(n)-A002866(n+1)`
-/

namespace A397580.P14840329244881046534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001879 n - A002866 (n + 1)

end

end A397580.P14840329244881046534

namespace A397580

/-- `A001879(n)-A002866(n+1)` -/
def P14840329244881046534.Spec : Prop :=
  ∀ n, P14840329244881046534.a n = A397580 (n + 1)

end A397580

/-! ## A397580.P3189704687265379156

`A396954(n+1)+2*A035101(n+1)`
-/

namespace A397580.P3189704687265379156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396954 (n + 1) + 2 * A035101 (n + 1)

end

end A397580.P3189704687265379156

namespace A397580

/-- `A396954(n+1)+2*A035101(n+1)` -/
def P3189704687265379156.Spec : Prop :=
  ∀ n, P3189704687265379156.a n = A397580 (n + 1)

end A397580

/-! ## A397580.P3269357904586643504

`(n+1)*(2*(n+1)-1)*a(n-1)/n+(n+1)*2^(n-1)*(n-1)!` with `a(0)=0`
-/

namespace A397580.P3269357904586643504
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  ((n + 1 : ℤ) * ((2 * (n + 1) : ℤ) - 1) : ℚ) * a (n - 1) / (n : ℚ) + (n + 1 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (Nat.factorial ((n : ℤ) - 1).toNat : ℚ)

end

end A397580.P3269357904586643504

namespace A397580

/-- `(n+1)*(2*(n+1)-1)*a(n-1)/n+(n+1)*2^(n-1)*(n-1)!` -/
def P3269357904586643504.Spec : Prop :=
  ∀ n, P3269357904586643504.a n = (A397580 (n + 1) : ℚ)

end A397580

/-! ## A397580.P18278396548003797895

`(2*(n+1))!/(2^(n+1)*n!)-2^n*(n+1)!`
-/

namespace A397580.P18278396548003797895
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * (n + 1)) : ℚ) / (2 ^ (n + 1) * Nat.factorial n : ℚ) - (2 ^ n * Nat.factorial (n + 1) : ℚ)

end

end A397580.P18278396548003797895

namespace A397580

/-- `(2*(n+1))!/(2^(n+1)*n!)-2^n*(n+1)!` -/
def P18278396548003797895.Spec : Prop :=
  ∀ n, P18278396548003797895.a n = (A397580 (n + 1) : ℚ)

end A397580

/-!
# A397581: Largest m such that one defective in an m-item set and one in a disjoint 6-item set can always be identified in at most n adaptive tests, each returning the number of defectives in a selected subset (0 if no positive m is feasible).

The programs for A397581, the canonical program `A397581.P17329834641767745658` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397581 has offset 2).

The definition of A397581 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397581.P17329834641767745658

`ogf((2x-3x^2+2x^3-3x^8+8x^9-4x^10)/(1-5x+9x^2-7x^3+2x^4))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397581

/-- `ogf((2x-3x^2+2x^3-3x^8+8x^9-4x^10)/(1-5x+9x^2-7x^3+2x^4))` -/
def P17329834641767745658.Spec : Prop :=
  ∀ n, P17329834641767745658.a n = A397581 (n + 2)

theorem P17329834641767745658.correct : P17329834641767745658.Spec := by
  intro n
  simp only [A397581, Nat.add_sub_cancel]

end A397581

/-! ## A397581.P11118993823589844903

`A363743(A081193(n))`
-/

namespace A397581.P11118993823589844903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363743 (A081193 n).toNat

end

end A397581.P11118993823589844903

namespace A397581

/-- `A363743(A081193(n))` -/
def P11118993823589844903.Spec : Prop :=
  ∀ n, P11118993823589844903.a n = A397581 (n + 2)

end A397581

/-!
# A397582: Number of ways to tile a 2 X n strip with squares, dominoes, and T-shaped tetrominoes.

The programs for A397582, the canonical program `A397582.P4468427538435157681` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397582 has offset 0).

The definition of A397582 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397582.P13864977030474514288

`ogf((1-x-x^2)/(1-3x-2x^2+x^3+x^4))`
-/

namespace A397582.P13864977030474514288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -3, -2, 1, 1] n

end

end A397582.P13864977030474514288

namespace A397582

/-- `ogf((1-x-x^2)/(1-3x-2x^2+x^3+x^4))` -/
def P13864977030474514288.Spec : Prop :=
  ∀ n, P13864977030474514288.a n = A397582 n

/-- Found by the tactic `generating_function`. -/
theorem P13864977030474514288.correct : P13864977030474514288.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397582, Nat.add_sub_cancel, A397582.P13864977030474514288.a, A397582.P4468427538435157681.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397582

/-! ## A397582.P4468427538435157681

`3*a(n-1)+2*a(n-2)-a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=7, a(3)=24`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397582

/-- `3*a(n-1)+2*a(n-2)-a(n-3)-a(n-4)` -/
def P4468427538435157681.Spec : Prop :=
  ∀ n, P4468427538435157681.a n = A397582 n

theorem P4468427538435157681.correct : P4468427538435157681.Spec := by
  intro n
  simp only [A397582]

end A397582

/-!
# A397583: Number of ways to tile a 2 X n strip with one corner missing, using squares, dominoes, and T-shaped tetrominoes.

The programs for A397583, the canonical program `A397583.P3242268447449069761` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397583 has offset 0).

The definition of A397583 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397583.P2633455001415476764

`ogf(x/(1-3x-2x^2+x^3+x^4))`
-/

namespace A397583.P2633455001415476764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -3, -2, 1, 1] n

end

end A397583.P2633455001415476764

namespace A397583

/-- `ogf(x/(1-3x-2x^2+x^3+x^4))` -/
def P2633455001415476764.Spec : Prop :=
  ∀ n, P2633455001415476764.a n = A397583 n

/-- Found by the tactic `generating_function`. -/
theorem P2633455001415476764.correct : P2633455001415476764.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397583, Nat.add_sub_cancel, A397583.P2633455001415476764.a, A397583.P3242268447449069761.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397583

/-! ## A397583.P3242268447449069761

`3*a(n-1)+2*a(n-2)-a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=11`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397583

/-- `3*a(n-1)+2*a(n-2)-a(n-3)-a(n-4)` -/
def P3242268447449069761.Spec : Prop :=
  ∀ n, P3242268447449069761.a n = A397583 n

theorem P3242268447449069761.correct : P3242268447449069761.Spec := by
  intro n
  simp only [A397583]

end A397583

/-! ## A397583.P14583695297127086039

`a(n-1)+a(n-2)+A397582(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A397583.P14583695297127086039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + a (n - 2) + A397582 (n - 1)

end

end A397583.P14583695297127086039

namespace A397583

/-- `a(n-1)+a(n-2)+A397582(n-1)` -/
def P14583695297127086039.Spec : Prop :=
  ∀ n, P14583695297127086039.a n = A397583 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14583695297127086039.correct : P14583695297127086039.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397583] [A397583.P14583695297127086039.a, A397583.P3242268447449069761.a] [A397582, A397582.P4468427538435157681.a]

end A397583

/-!
# A397586: Number of ways to tile a strip of length n with tiles of length equivalent to 1,3,4, or 5 (mod 6).

The programs for A397586, the canonical program `A397586.P9518495705406750429` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397586 has offset 0).

The definition of A397586 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397586.P8095003803830423973

`ogf((1-x^6)/(1-x-x^3-x^4-x^5-x^6))`
-/

namespace A397586.P8095003803830423973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, 0, 0, -1] [1, -1, 0, -1, -1, -1, -1] n

end

end A397586.P8095003803830423973

namespace A397586

/-- `ogf((1-x^6)/(1-x-x^3-x^4-x^5-x^6))` -/
def P8095003803830423973.Spec : Prop :=
  ∀ n, P8095003803830423973.a n = A397586 n

/-- Found by the tactic `generating_function`. -/
theorem P8095003803830423973.correct : P8095003803830423973.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397586, Nat.add_sub_cancel, A397586.P8095003803830423973.a, A397586.P9518495705406750429.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397586

/-! ## A397586.P9518495705406750429

`a(n-1)+a(n-3)+a(n-4)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=4, a(5)=7, a(6)=11`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397586

/-- `a(n-1)+a(n-3)+a(n-4)+a(n-5)+a(n-6)` -/
def P9518495705406750429.Spec : Prop :=
  ∀ n, (P9518495705406750429.a n : ℤ) = A397586 n

theorem P9518495705406750429.correct : P9518495705406750429.Spec := by
  intro n
  simp only [A397586]

end A397586

/-! ## A397586.P7678586252643289059

`A088141(A086581(n))`
-/

namespace A397586.P7678586252643289059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088141 (A086581 n).toNat

end

end A397586.P7678586252643289059

namespace A397586

/-- `A088141(A086581(n))` -/
def P7678586252643289059.Spec : Prop :=
  ∀ n, P7678586252643289059.a n = A397586 n

end A397586

/-! ## A397586.P3756007411940407483

`A103128(A035079(n+1))`
-/

namespace A397586.P3756007411940407483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103128 (A035079 (n + 1)).toNat

end

end A397586.P3756007411940407483

namespace A397586

/-- `A103128(A035079(n+1))` -/
def P3756007411940407483.Spec : Prop :=
  ∀ n, P3756007411940407483.a n = A397586 n

end A397586

/-! ## A397586.P6154860370720390616

`A111654(A333105(n+1))`
-/

namespace A397586.P6154860370720390616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111654 (A333105 (n + 1)).toNat

end

end A397586.P6154860370720390616

namespace A397586

/-- `A111654(A333105(n+1))` -/
def P6154860370720390616.Spec : Prop :=
  ∀ n, P6154860370720390616.a n = A397586 n

end A397586

/-!
# A397588: G.f. A(x) satisfies A(x) = x + (x*A(x)^2)'.

The programs for A397588, there is no canonical definition to state claims against.
-/

/-! ## A397588.P4949994817912727049

`A395506(A395559(n))+A217318(n+1)`
-/

namespace A397588.P4949994817912727049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395506 (A395559 n).toNat + A217318 (n + 1)

end

end A397588.P4949994817912727049

/-!
# A397591: G.f. A(x) satisfies [x^(n-1)] (1 - A(x))^n / (1 - n*x) = 0 for n > 1.

The programs for A397591, there is no canonical definition to state claims against.
-/

/-! ## A397591.P6059315418356007605

`abs(record[-A397590(n)])`
-/

namespace A397591.P6059315418356007605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A397590 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A397591.P6059315418356007605

/-! ## A397591.P17146972707627196796

`abs(A397590(∑[1+n]))`
-/

namespace A397591.P17146972707627196796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A397590 (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A397591.P17146972707627196796

/-! ## A397591.P18059824460649265579

`-A397590(∑[n+1])`
-/

namespace A397591.P18059824460649265579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A397590 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A397591.P18059824460649265579

/-!
# A397592: G.f. A(x) such that the sum of the first n coefficients in A(x/n)^n equals 2^(n-1) for n >= 1.

The programs for A397592, there is no canonical definition to state claims against.
-/

/-! ## A397592.P9352458647439974303

`∑{#}[n, 2^#*A397590(C(n+1, 2)+#)]`
-/

namespace A397592.P9352458647439974303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 ^ k : ℤ) * A397590 (Nat.choose (n + 1) 2 + k)

end

end A397592.P9352458647439974303

/-!
# A397593: G.f. A(x) such that the sum of the first n coefficients in A(x/n)^n equals 3^(n-1) for n >= 1.

The programs for A397593, there is no canonical definition to state claims against.
-/

/-! ## A397593.P5153285564115577291

`∑{#}[n, 3^#*A397590(C(n+1, 2)+#)]`
-/

namespace A397593.P5153285564115577291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 ^ k : ℤ) * A397590 (Nat.choose (n + 1) 2 + k)

end

end A397593.P5153285564115577291

/-!
# A397594: G.f. A(x) such that the sum of the first n coefficients in A(x/n)^n equals 4^(n-1) for n >= 1.

The programs for A397594, there is no canonical definition to state claims against.
-/

/-! ## A397594.P17404171313934656740

`∑{#}[n, 4^#*A397590(C(n+1, 2)+#)]`
-/

namespace A397594.P17404171313934656740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (4 ^ k : ℤ) * A397590 (Nat.choose (n + 1) 2 + k)

end

end A397594.P17404171313934656740

/-!
# A397595: G.f. A(x) such that the sum of the first n coefficients in A(x/n)^n equals 5^(n-1) for n >= 1.

The programs for A397595, there is no canonical definition to state claims against.
-/

/-! ## A397595.P8645593691118102632

`∑{#}[n, 5^#*A397590(C(n+1, 2)+#)]`
-/

namespace A397595.P8645593691118102632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (5 ^ k : ℤ) * A397590 (Nat.choose (n + 1) 2 + k)

end

end A397595.P8645593691118102632

/-!
# A397597: a(n) = Sum_{k=0..n-1} A009963(n-1,k) * a(k) for n > 0, with a(0) = 1, where A009963(n,k) = F(n)/(F(k)*F(n-k)) and F(n) = Product_{k=0..n} k! is the superfactorial of n (A000178).

The programs for A397597, there is no canonical definition to state claims against.
-/

/-! ## A397597.P8011910415660119576

`A325555(A026687(n))`
-/

namespace A397597.P8011910415660119576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325555 (A026687 n).toNat

end

end A397597.P8011910415660119576

/-! ## A397597.P15852622742857942027

`A396729(∑[A053598(n)])`
-/

namespace A397597.P15852622742857942027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053598 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396729 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A397597.P15852622742857942027

