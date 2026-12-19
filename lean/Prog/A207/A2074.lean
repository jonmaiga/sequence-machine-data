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
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C040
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
import Seq.B001.C014
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B008.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C014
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A207400: Number of n X 5 0..1 arrays avoiding 0 0 1 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207400, the canonical program `A207400.P14434467165464985475` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207400 has offset 1).

The definition of A207400 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207400.P7897117511574060646

`ogf((12+72x-72x^2+30x^3-2x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A207400.P7897117511574060646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, 72, -72, 30, 0, -2] [1, -6, 15, -20, 15, -6, 1] n

end

end A207400.P7897117511574060646

namespace A207400

/-- `ogf((12+72x-72x^2+30x^3-2x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P7897117511574060646.Spec : Prop :=
  ∀ n, P7897117511574060646.a n = A207400 (n + 1)

end A207400

/-! ## A207400.P14434467165464985475

`A166830(n+1)*A181510(n+1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A207400

/-- `A166830(n+1)*A181510(n+1)` -/
def P14434467165464985475.Spec : Prop :=
  ∀ n, P14434467165464985475.a n = A207400 (n + 1)

theorem P14434467165464985475.correct : P14434467165464985475.Spec := by
  intro n
  simp only [A207400, Nat.add_sub_cancel]

end A207400

/-! ## A207400.P7615595208735236770

`sqrt(A207399(n+1)*A207401(n+1))`
-/

namespace A207400.P7615595208735236770
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207399 (n + 1) * A207401 (n + 1) : ℝ)

end

end A207400.P7615595208735236770

namespace A207400

/-- `sqrt(A207399(n+1)*A207401(n+1))` -/
def P7615595208735236770.Spec : Prop :=
  ∀ n, P7615595208735236770.a n = (A207400 (n + 1) : ℝ)

end A207400

/-! ## A207400.P1817452959103690449

`A086113(n+1)/A086115(n+1)*A207402(n+1)`
-/

namespace A207400.P1817452959103690449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086113 (n + 1) : ℚ) / (A086115 (n + 1) : ℚ) * (A207402 (n + 1) : ℚ)

end

end A207400.P1817452959103690449

namespace A207400

/-- `A086113(n+1)/A086115(n+1)*A207402(n+1)` -/
def P1817452959103690449.Spec : Prop :=
  ∀ n, P1817452959103690449.a n = (A207400 (n + 1) : ℚ)

end A207400

/-! ## A207400.P15804839128958252237

`(A000292(n+2)-2)*A181510(n+1)`
-/

namespace A207400.P15804839128958252237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000292 (n + 2) - 2) * A181510 (n + 1)

end

end A207400.P15804839128958252237

namespace A207400

/-- `(A000292(n+2)-2)*A181510(n+1)` -/
def P15804839128958252237.Spec : Prop :=
  ∀ n, P15804839128958252237.a n = A207400 (n + 1)

end A207400

/-! ## A207400.P4933670170762560603

`A086113(n+1)/A016742(n+1)*A086114(n+1)`
-/

namespace A207400.P4933670170762560603
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086113 (n + 1) : ℚ) / (A016742 (n + 1) : ℚ) * (A086114 (n + 1) : ℚ)

end

end A207400.P4933670170762560603

namespace A207400

/-- `A086113(n+1)/A016742(n+1)*A086114(n+1)` -/
def P4933670170762560603.Spec : Prop :=
  ∀ n, P4933670170762560603.a n = (A207400 (n + 1) : ℚ)

end A207400

/-! ## A207400.P1951902129403639551

`A207403(∑[n+5]+6)`
-/

namespace A207400.P1951902129403639551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207403 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A207400.P1951902129403639551

namespace A207400

/-- `A207403(∑[n+5]+6)` -/
def P1951902129403639551.Spec : Prop :=
  ∀ n, P1951902129403639551.a n = A207400 (n + 1)

end A207400

/-!
# A207401: Number of n X 6 0..1 arrays avoiding 0 0 1 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207401, the canonical program `A207401.P3351068096359947436` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207401 has offset 1).

The definition of A207401 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207401.P5899253696174845432

`ogf((16+144x-160x^2+100x^3-12x^4-12x^5+4x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A207401.P5899253696174845432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [16, 144, -160, 100, -12, -12, 4] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A207401.P5899253696174845432

namespace A207401

/-- `ogf((16+144x-160x^2+100x^3-12x^4-12x^5+4x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P5899253696174845432.Spec : Prop :=
  ∀ n, P5899253696174845432.a n = A207401 (n + 1)

end A207401

/-! ## A207401.P3351068096359947436

`record[(2*(2-C(n, 3)))²]`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207401

/-- `record[(2*(2-C(n, 3)))²]` -/
def P3351068096359947436.Spec : Prop :=
  ∀ n, P3351068096359947436.a n = A207401 (n + 1)

theorem P3351068096359947436.correct : P3351068096359947436.Spec := by
  intro n
  simp only [A207401, Nat.add_sub_cancel]

end A207401

/-! ## A207401.P7531845939969565303

`(2*(C(n+4, 3)-2))²`
-/

namespace A207401.P7531845939969565303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * ((Nat.choose (n + 4) 3 : ℤ) - 2)) ^ 2

end

end A207401.P7531845939969565303

namespace A207401

/-- `(2*(C(n+4, 3)-2))²` -/
def P7531845939969565303.Spec : Prop :=
  ∀ n, P7531845939969565303.a n = A207401 (n + 1)

end A207401

/-! ## A207401.P5163699992269512567

`(2*(∑[∑[n+2]]+n))²`
-/

namespace A207401.P5163699992269512567
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * (∑ j ∈ Finset.range (n + 1), f1 j + n)) ^ 2

end

end A207401.P5163699992269512567

namespace A207401

/-- `(2*(∑[∑[n+2]]+n))²` -/
def P5163699992269512567.Spec : Prop :=
  ∀ n, (P5163699992269512567.a n : ℤ) = A207401 (n + 1)

end A207401

/-! ## A207401.P12643702058809620375

`4*(2-C(n+4, 3))^2`
-/

namespace A207401.P12643702058809620375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (2 - (Nat.choose (n + 4) 3 : ℤ)) ^ 2

end

end A207401.P12643702058809620375

namespace A207401

/-- `4*(2-C(n+4, 3))^2` -/
def P12643702058809620375.Spec : Prop :=
  ∀ n, P12643702058809620375.a n = A207401 (n + 1)

end A207401

/-! ## A207401.P18286813074908864385

`(2*record[abs(2-C(n, 3))])^2`
-/

namespace A207401.P18286813074908864385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (Nat.choose n 3 : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) ^ 2

end

end A207401.P18286813074908864385

namespace A207401

/-- `(2*record[abs(2-C(n, 3))])^2` -/
def P18286813074908864385.Spec : Prop :=
  ∀ n, P18286813074908864385.a n = A207401 (n + 1)

end A207401

/-! ## A207401.P8360132117439317916

`∑[∑[a(n-1)+2]]²` with `a(0)=4, a(1)=8, a(2)=8`
-/

namespace A207401.P8360132117439317916
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [4, 8, 8] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A207401.P8360132117439317916

namespace A207401

/-- `∑[∑[a(n-1)+2]]²` -/
def P8360132117439317916.Spec : Prop :=
  ∀ n, (P8360132117439317916.a n : ℤ) = A207401 (n + 1)

end A207401

/-! ## A207401.P5113422227761673128

`record[(2-C(n, 3))²]/(1-3/4)`
-/

namespace A207401.P5113422227761673128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (Nat.choose n 3 : ℤ)) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (1 - (3 : ℚ) / 4)

end

end A207401.P5113422227761673128

namespace A207401

/-- `record[(2-C(n, 3))²]/(1-3/4)` -/
def P5113422227761673128.Spec : Prop :=
  ∀ n, P5113422227761673128.a n = (A207401 (n + 1) : ℚ)

end A207401

/-! ## A207401.P2573584247644758903

`lcm(2, (2-∑[lcm(n+2, n+3)])²)`
-/

namespace A207401.P2573584247644758903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 2) (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ((2 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) ^ 2)

end

end A207401.P2573584247644758903

namespace A207401

/-- `lcm(2, (2-∑[lcm(n+2, n+3)])²)` -/
def P2573584247644758903.Spec : Prop :=
  ∀ n, (P2573584247644758903.a n : ℤ) = A207401 (n + 1)

end A207401

/-! ## A207401.P3374583062499204425

`4*(Δ[A005582(n)]+n)²`
-/

namespace A207401.P3374583062499204425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005582 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (f1 (n + 1) - f1 n + (n : ℤ)) ^ 2

end

end A207401.P3374583062499204425

namespace A207401

/-- `4*(Δ[A005582(n)]+n)²` -/
def P3374583062499204425.Spec : Prop :=
  ∀ n, P3374583062499204425.a n = A207401 (n + 1)

end A207401

/-! ## A207401.P8857129014080081278

`A207400(n+1)²/A207399(n+1)`
-/

namespace A207401.P8857129014080081278
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207400 (n + 1) ^ 2 : ℚ) / (A207399 (n + 1) : ℚ)

end

end A207401.P8857129014080081278

namespace A207401

/-- `A207400(n+1)²/A207399(n+1)` -/
def P8857129014080081278.Spec : Prop :=
  ∀ n, P8857129014080081278.a n = (A207401 (n + 1) : ℚ)

end A207401

/-! ## A207401.P18348168701035063245

`A086114(n+1)/A016742(n+1)*A086114(n+1)`
-/

namespace A207401.P18348168701035063245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086114 (n + 1) : ℚ) / (A016742 (n + 1) : ℚ) * (A086114 (n + 1) : ℚ)

end

end A207401.P18348168701035063245

namespace A207401

/-- `A086114(n+1)/A016742(n+1)*A086114(n+1)` -/
def P18348168701035063245.Spec : Prop :=
  ∀ n, P18348168701035063245.a n = (A207401 (n + 1) : ℚ)

end A207401

/-! ## A207401.P10284699897304503887

`record[(2*(2-∑[∑[n]]))²]`
-/

namespace A207401.P10284699897304503887
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (2 - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ))) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207401.P10284699897304503887

namespace A207401

/-- `record[(2*(2-∑[∑[n]]))²]` -/
def P10284699897304503887.Spec : Prop :=
  ∀ n, P10284699897304503887.a n = A207401 (n + 1)

end A207401

/-!
# A207402: Number of n X 7 0..1 arrays avoiding 0 0 1 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207402, the canonical program `A207402.P8667676243857557291` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207402 has offset 1).

The definition of A207402 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207402.P8344579022616577092

`ogf((20+240x-300x^2+270x^3-84x^4-28x^5+28x^6-6x^7)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`
-/

namespace A207402.P8344579022616577092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [20, 240, -300, 270, -84, -28, 28, -6] [1, -8, 28, -56, 70, -56, 28, -8, 1] n

end

end A207402.P8344579022616577092

namespace A207402

/-- `ogf((20+240x-300x^2+270x^3-84x^4-28x^5+28x^6-6x^7)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P8344579022616577092.Spec : Prop :=
  ∀ n, P8344579022616577092.a n = A207402 (n + 1)

end A207402

/-! ## A207402.P8667676243857557291

`A086114(n+1)/A016742(n+1)*A086115(n+1)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A207402

/-- `A086114(n+1)/A016742(n+1)*A086115(n+1)` -/
def P8667676243857557291.Spec : Prop :=
  ∀ n, P8667676243857557291.a n = (A207402 (n + 1) : ℚ)

end A207402

/-! ## A207402.P12259471007924995275

`A207403(A055999(n+4))`
-/

namespace A207402.P12259471007924995275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207403 (A055999 (n + 4)).toNat

end

end A207402.P12259471007924995275

namespace A207402

/-- `A207403(A055999(n+4))` -/
def P12259471007924995275.Spec : Prop :=
  ∀ n, P12259471007924995275.a n = A207402 (n + 1)

end A207402

/-!
# A207403: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 1 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207403, there is no canonical definition to state claims against.
-/

/-! ## A207403.P4465910697595450775

`A208142(n+1)-A173068(A059922(n))`
-/

namespace A207403.P4465910697595450775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208142 (n + 1) - A173068 (A059922 n).toNat

end

end A207403.P4465910697595450775

/-! ## A207403.P16482462347410379573

`A208142(n+1)-A173068(A160449(n))`
-/

namespace A207403.P16482462347410379573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208142 (n + 1) - A173068 (A160449 n).toNat

end

end A207403.P16482462347410379573

/-! ## A207403.P17854828666517741815

`A208142(n+1)-A115859(A331315(n))`
-/

namespace A207403.P17854828666517741815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208142 (n + 1) - A115859 (A331315 n).toNat

end

end A207403.P17854828666517741815

/-! ## A207403.P4620953506647027424

`A208142(n+1)-A173068(A147309(n))`
-/

namespace A207403.P4620953506647027424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208142 (n + 1) - A173068 (A147309 n).toNat

end

end A207403.P4620953506647027424

/-! ## A207403.P5327523879590858570

`A207068(n+1)-A206499(A084589(n+1))`
-/

namespace A207403.P5327523879590858570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207068 (n + 1) - A206499 (A084589 (n + 1)).toNat

end

end A207403.P5327523879590858570

/-!
# A207404: Number of 4Xn 0..1 arrays avoiding 0 0 1 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207404, there is no canonical definition to state claims against.
-/

/-! ## A207404.P5129765256396048433

`A207403(A052905(n)+9)`
-/

namespace A207404.P5129765256396048433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207403 (A052905 n + 9).toNat

end

end A207404.P5129765256396048433

/-!
# A207405: Number of 5Xn 0..1 arrays avoiding 0 0 1 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207405, there is no canonical definition to state claims against.
-/

/-! ## A207405.P5068097738714293365

`A207403(A167499(n+3))`
-/

namespace A207405.P5068097738714293365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207403 (A167499 (n + 3)).toNat

end

end A207405.P5068097738714293365

/-!
# A207406: Number of 6 X n 0..1 arrays avoiding 0 0 1 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207406, there is no canonical definition to state claims against.
-/

/-! ## A207406.P16832693802499149341

`A207403(A000217(n+5)+6)`
-/

namespace A207406.P16832693802499149341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207403 (A000217 (n + 5) + 6).toNat

end

end A207406.P16832693802499149341

/-!
# A207407: Number of 7Xn 0..1 arrays avoiding 0 0 1 and 0 1 1 horizontally and 0 0 1 and 1 1 0 vertically.

The programs for A207407, there is no canonical definition to state claims against.
-/

/-! ## A207407.P2905421553306213017

`A207403(A167499(n+5)+2)`
-/

namespace A207407.P2905421553306213017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207403 (A167499 (n + 5) + 2).toNat

end

end A207407.P2905421553306213017

/-!
# A207408: Number of connected triangle-free graphs on n nodes with edge chromatic number 3.

The programs for A207408, there is no canonical definition to state claims against.
-/

/-! ## A207408.P8032603054962489039

`A105517(A196189(n+1)*A199883(n+1))`
-/

namespace A207408.P8032603054962489039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105517 (A196189 (n + 1) * A199883 (n + 1)).toNat

end

end A207408.P8032603054962489039

/-!
# A207409: Triangular array: T(n,k) = prime(n) mod prime(k), 1 <= k < n.

The programs for A207409, the canonical program `A207409.P10666545104290844078` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207409 has offset 2).

The definition of A207409 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207409.P10666545104290844078

`A204890(n+1)%A037126(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A207409

/-- `A204890(n+1)%A037126(n+1)` -/
def P10666545104290844078.Spec : Prop :=
  ∀ n, P10666545104290844078.a n = A207409 (n + 2)

theorem P10666545104290844078.correct : P10666545104290844078.Spec := by
  intro n
  simp only [A207409, Nat.add_sub_cancel]

end A207409

/-! ## A207409.P4169878563472212253

`A389809(1+n)%A037126(n+1)`
-/

namespace A207409.P4169878563472212253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A389809 (1 + n)) (A037126 (n + 1))

end

end A207409.P4169878563472212253

namespace A207409

/-- `A389809(1+n)%A037126(n+1)` -/
def P4169878563472212253.Spec : Prop :=
  ∀ n, P4169878563472212253.a n = A207409 (n + 2)

end A207409

/-! ## A207409.P3060056985711820324

`A391357(n+1)%A037126(n+1)`
-/

namespace A207409.P3060056985711820324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A391357 (n + 1)) (A037126 (n + 1))

end

end A207409.P3060056985711820324

namespace A207409

/-- `A391357(n+1)%A037126(n+1)` -/
def P3060056985711820324.Spec : Prop :=
  ∀ n, P3060056985711820324.a n = A207409 (n + 2)

end A207409

/-! ## A207409.P15127006164905485192

`A000040(comp[∑[n]]-n)%A037126(n+1)`
-/

namespace A207409.P15127006164905485192
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n - n)) (A037126 (n + 1))

end

end A207409.P15127006164905485192

namespace A207409

/-- `A000040(comp[∑[n]]-n)%A037126(n+1)` -/
def P15127006164905485192.Spec : Prop :=
  ∀ n, P15127006164905485192.a n = A207409 (n + 2)

end A207409

/-! ## A207409.P10059832031858428712

`A065091(A002024(n+1))%A037126(n+1)`
-/

namespace A207409.P10059832031858428712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065091 (A002024 (n + 1)).toNat) (A037126 (n + 1))

end

end A207409.P10059832031858428712

namespace A207409

/-- `A065091(A002024(n+1))%A037126(n+1)` -/
def P10059832031858428712.Spec : Prop :=
  ∀ n, P10059832031858428712.a n = A207409 (n + 2)

end A207409

/-! ## A207409.P17557100707019329930

`A000040(A002024(n+1)+1)%A000040(A002262(n)+1)`
-/

namespace A207409.P17557100707019329930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (A002024 (n + 1) + 1).toNat) (A000040 (A002262 n + 1).toNat)

end

end A207409.P17557100707019329930

namespace A207409

/-- `A000040(A002024(n+1)+1)%A000040(A002262(n)+1)` -/
def P17557100707019329930.Spec : Prop :=
  ∀ n, P17557100707019329930.a n = A207409 (n + 2)

end A207409

/-! ## A207409.P10627497154718526383

`A069859(A339116(n+2))`
-/

namespace A207409.P10627497154718526383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069859 (A339116 (n + 2)).toNat

end

end A207409.P10627497154718526383

namespace A207409

/-- `A069859(A339116(n+2))` -/
def P10627497154718526383.Spec : Prop :=
  ∀ n, P10627497154718526383.a n = A207409 (n + 2)

end A207409

/-! ## A207409.P8882714898160704432

`A173655(comp[∑[n]])`
-/

namespace A207409.P8882714898160704432
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173655 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A207409.P8882714898160704432

namespace A207409

/-- `A173655(comp[∑[n]])` -/
def P8882714898160704432.Spec : Prop :=
  ∀ n, P8882714898160704432.a n = A207409 (n + 2)

end A207409

/-! ## A207409.P9562358109466729762

`A090311(n+1)%A037126(n+1)`
-/

namespace A207409.P9562358109466729762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A090311 (n + 1)) (A037126 (n + 1))

end

end A207409.P9562358109466729762

namespace A207409

/-- `A090311(n+1)%A037126(n+1)` -/
def P9562358109466729762.Spec : Prop :=
  ∀ n, P9562358109466729762.a n = A207409 (n + 2)

end A207409

/-!
# A207410: Number of connected triangle-free graphs on n nodes with edge chromatic number 4.

The programs for A207410, there is no canonical definition to state claims against.
-/

/-! ## A207410.P15725572084539396842

`floor(A056041(n)/15)`
-/

namespace A207410.P15725572084539396842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A056041 n : ℚ) / 15⌋

end

end A207410.P15725572084539396842

/-! ## A207410.P12438779755478648090

`floor(A266203(n)/15)`
-/

namespace A207410.P12438779755478648090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A266203 n : ℚ) / 15⌋

end

end A207410.P12438779755478648090

/-! ## A207410.P7647892761862975722

`A054900(A053496(n))`
-/

namespace A207410.P7647892761862975722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054900 (A053496 n).toNat

end

end A207410.P7647892761862975722

/-! ## A207410.P2035969572741773390

`A206919(A118885(n))`
-/

namespace A207410.P2035969572741773390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206919 (A118885 n).toNat

end

end A207410.P2035969572741773390

/-!
# A207411: Number of connected triangle-free graphs on n nodes with edge chromatic number 5.

The programs for A207411, there is no canonical definition to state claims against.
-/

/-! ## A207411.P1698387012151342890

`A137745(n)*A318327(A189358(n))`
-/

namespace A207411.P1698387012151342890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137745 n * A318327 (A189358 n).toNat

end

end A207411.P1698387012151342890

/-! ## A207411.P11622182265219066956

`A336022(n)*A350459(A003242(n))`
-/

namespace A207411.P11622182265219066956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336022 n * A350459 (A003242 n).toNat

end

end A207411.P11622182265219066956

/-! ## A207411.P6983576177393572537

`A111851(A226314(n+1)+A006923(n))`
-/

namespace A207411.P6983576177393572537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111851 (A226314 (n + 1) + A006923 n).toNat

end

end A207411.P6983576177393572537

/-! ## A207411.P2998489815695851071

`A206555(n+2)*A384317(A000045(n))`
-/

namespace A207411.P2998489815695851071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206555 (n + 2) * A384317 (A000045 n).toNat

end

end A207411.P2998489815695851071

/-!
# A207412: Number of connected triangle-free graphs on n nodes with edge chromatic number 6.

The programs for A207412, there is no canonical definition to state claims against.
-/

/-! ## A207412.P4013848513412296206

`floor(A243324(n+1)/A113188(n+1))`
-/

namespace A207412.P4013848513412296206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A243324 (n + 1) : ℚ) / (A113188 (n + 1) : ℚ)⌋

end

end A207412.P4013848513412296206

/-! ## A207412.P17838573721803518884

`A033099(A033102(n+4)^A033100(n+1))`
-/

namespace A207412.P17838573721803518884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033099 (SequenceMachineLib.roundAway ((A033102 (n + 4) : ℚ) ^ (A033100 (n + 1) : ℤ))).toNat

end

end A207412.P17838573721803518884

/-! ## A207412.P463251922751345583

`A120705(∑[C(n, 6)])`
-/

namespace A207412.P463251922751345583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120705 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A207412.P463251922751345583

/-! ## A207412.P18064973166012319231

`A122331(∑[C(n, 6)])`
-/

namespace A207412.P18064973166012319231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122331 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A207412.P18064973166012319231

/-! ## A207412.P5692711080358462236

`∑[A122334(C(n, 6))]`
-/

namespace A207412.P5692711080358462236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122334 (Nat.choose n 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207412.P5692711080358462236

/-!
# A207413: Number of n X n 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 0 1 vertically.

The programs for A207413, there is no canonical definition to state claims against.
-/

/-! ## A207413.P13498701562024639148

`A207419(∑[4*n]+1)`
-/

namespace A207413.P13498701562024639148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207419 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207413.P13498701562024639148

/-! ## A207413.P4257485090228935545

`record[A207419(n+1)*A214505(n)]`
-/

namespace A207413.P4257485090228935545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207419 (n + 1) * A214505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207413.P4257485090228935545

/-! ## A207413.P17879760573611236909

`record[gcd(A003987(n), A207419(n+1))]`
-/

namespace A207413.P17879760573611236909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A207419 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207413.P17879760573611236909

/-!
# A207414: Number of nX3 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 0 1 vertically.

The programs for A207414, there is no canonical definition to state claims against.
-/

/-! ## A207414.P383947698270558736

`A207419(∑[n+2]+4)`
-/

namespace A207414.P383947698270558736
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207419 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207414.P383947698270558736

/-! ## A207414.P15402907375301997868

`A207564(A167614(n+1))`
-/

namespace A207414.P15402907375301997868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207564 (A167614 (n + 1)).toNat

end

end A207414.P15402907375301997868

/-!
# A207415: Number of n X 4 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 0 1 vertically.

The programs for A207415, there is no canonical definition to state claims against.
-/

/-! ## A207415.P4244781993298614873

`A207419(∑[n+3]+7)`
-/

namespace A207415.P4244781993298614873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207419 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A207415.P4244781993298614873

/-!
# A207416: Number of nX5 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 0 1 vertically.

The programs for A207416, there is no canonical definition to state claims against.
-/

/-! ## A207416.P13666640312250377681

`A207419(A374005(n+1))`
-/

namespace A207416.P13666640312250377681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207419 (A374005 (n + 1)).toNat

end

end A207416.P13666640312250377681

/-!
# A207417: Number of nX6 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 0 1 vertically.

The programs for A207417, there is no canonical definition to state claims against.
-/

/-! ## A207417.P4690901703271818282

`A207419(A374007(n+1))`
-/

namespace A207417.P4690901703271818282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207419 (A374007 (n + 1)).toNat

end

end A207417.P4690901703271818282

/-!
# A207418: Number of nX7 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 1 1 and 1 0 1 vertically.

The programs for A207418, there is no canonical definition to state claims against.
-/

/-! ## A207418.P8496905293974663860

`A207419(A374008(n+1))`
-/

namespace A207418.P8496905293974663860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207419 (A374008 (n + 1)).toNat

end

end A207418.P8496905293974663860

/-!
# A207420: Number of n X n 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically.

The programs for A207420, there is no canonical definition to state claims against.
-/

/-! ## A207420.P12546576034905736494

`A207426(∑[4*n]+1)`
-/

namespace A207420.P12546576034905736494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207426 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207420.P12546576034905736494

/-! ## A207420.P13691783976107008702

`record[A003982(n)*A207426(n+1)]`
-/

namespace A207420.P13691783976107008702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A207426 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207420.P13691783976107008702

/-! ## A207420.P4755029422832253268

`record[gcd(A166040(n), A207426(n+1))]`
-/

namespace A207420.P4755029422832253268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A166040 n) (A207426 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207420.P4755029422832253268

/-!
# A207421: Number of nX3 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically.

The programs for A207421, there is no canonical definition to state claims against.
-/

/-! ## A207421.P2824252448594720478

`sqrt(A207422(n+1))*A038718(n+3)`
-/

namespace A207421.P2824252448594720478
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207422 (n + 1) : ℝ) * (A038718 (n + 3) : ℝ)

end

end A207421.P2824252448594720478

/-! ## A207421.P17870245608577158389

`sqrt(A207069(n+1))*sqrt(A207422(n+1))`
-/

namespace A207421.P17870245608577158389
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207069 (n + 1) : ℝ) * Real.sqrt (A207422 (n + 1) : ℝ)

end

end A207421.P17870245608577158389

/-! ## A207421.P10544127427668130832

`sqrt(A207069(n+1)*A207422(n+1))`
-/

namespace A207421.P10544127427668130832
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207069 (n + 1) * A207422 (n + 1) : ℝ)

end

end A207421.P10544127427668130832

/-! ## A207421.P1082232599885987538

`A208369(∑[n+3]+1)`
-/

namespace A207421.P1082232599885987538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208369 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207421.P1082232599885987538

/-! ## A207421.P6295995786822062539

`A207426(A034856(n+2))`
-/

namespace A207421.P6295995786822062539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207426 (A034856 (n + 2)).toNat

end

end A207421.P6295995786822062539

/-!
# A207422: Number of nX4 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically.

The programs for A207422, there is no canonical definition to state claims against.
-/

/-! ## A207422.P3462787396965871622

`(A207421(n+1)/A038718(n+3))²`
-/

namespace A207422.P3462787396965871622
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A207421 (n + 1) : ℚ) / (A038718 (n + 3) : ℚ)) ^ 2

end

end A207422.P3462787396965871622

/-! ## A207422.P9384981442074670641

`A207421(n+1)/A207069(n+1)*A207421(n+1)`
-/

namespace A207422.P9384981442074670641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207421 (n + 1) : ℚ) / (A207069 (n + 1) : ℚ) * (A207421 (n + 1) : ℚ)

end

end A207422.P9384981442074670641

/-! ## A207422.P7686389464009277752

`A207421(n+1)/A208365(n+1)*A207423(n+1)`
-/

namespace A207422.P7686389464009277752
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207421 (n + 1) : ℚ) / (A208365 (n + 1) : ℚ) * (A207423 (n + 1) : ℚ)

end

end A207422.P7686389464009277752

/-! ## A207422.P10982054586684921875

`A207423(n+1)/A207424(n+1)*A207423(n+1)`
-/

namespace A207422.P10982054586684921875
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207423 (n + 1) : ℚ) / (A207424 (n + 1) : ℚ) * (A207423 (n + 1) : ℚ)

end

end A207422.P10982054586684921875

/-! ## A207422.P14881529894605499319

`(A207421(n+1)/A208365(n+1))²*A207424(n+1)`
-/

namespace A207422.P14881529894605499319
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A207421 (n + 1) : ℚ) / (A208365 (n + 1) : ℚ)) ^ 2 * (A207424 (n + 1) : ℚ)

end

end A207422.P14881529894605499319

/-! ## A207422.P1760649948772937886

`A207421(n+1)²/A207069(n+1)`
-/

namespace A207422.P1760649948772937886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207421 (n + 1) ^ 2 : ℚ) / (A207069 (n + 1) : ℚ)

end

end A207422.P1760649948772937886

/-! ## A207422.P15749334480624764099

`A207423(n+1)²/A207424(n+1)`
-/

namespace A207422.P15749334480624764099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207423 (n + 1) ^ 2 : ℚ) / (A207424 (n + 1) : ℚ)

end

end A207422.P15749334480624764099

/-!
# A207423: Number of nX5 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically.

The programs for A207423, there is no canonical definition to state claims against.
-/

/-! ## A207423.P2121675934210605147

`A207421(n+1)/A207069(n+1)*A208365(n+1)`
-/

namespace A207423.P2121675934210605147
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207421 (n + 1) : ℚ) / (A207069 (n + 1) : ℚ) * (A208365 (n + 1) : ℚ)

end

end A207423.P2121675934210605147

/-! ## A207423.P14879987684249807221

`sqrt(A207422(n+1))*sqrt(A207424(n+1))`
-/

namespace A207423.P14879987684249807221
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207422 (n + 1) : ℝ) * Real.sqrt (A207424 (n + 1) : ℝ)

end

end A207423.P14879987684249807221

/-! ## A207423.P8886614932038034100

`A207421(n+1)/A208365(n+1)*A207424(n+1)`
-/

namespace A207423.P8886614932038034100
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207421 (n + 1) : ℚ) / (A208365 (n + 1) : ℚ) * (A207424 (n + 1) : ℚ)

end

end A207423.P8886614932038034100

/-! ## A207423.P1910547628894425551

`sqrt(A207422(n+1)*A207424(n+1))`
-/

namespace A207423.P1910547628894425551
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A207422 (n + 1) * A207424 (n + 1) : ℝ)

end

end A207423.P1910547628894425551

/-! ## A207423.P1431715167984860396

`A207426(Δ[A264443(n)])`
-/

namespace A207423.P1431715167984860396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207426 (f1 (n + 1) - f1 n).toNat

end

end A207423.P1431715167984860396

/-!
# A207424: Number of nX6 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically.

The programs for A207424, there is no canonical definition to state claims against.
-/

/-! ## A207424.P3930453586846653030

`A207423(n+1)/A207422(n+1)*A207423(n+1)`
-/

namespace A207424.P3930453586846653030
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207423 (n + 1) : ℚ) / (A207422 (n + 1) : ℚ) * (A207423 (n + 1) : ℚ)

end

end A207424.P3930453586846653030

/-! ## A207424.P13406388900229968501

`A207423(n+1)/A207421(n+1)*A208365(n+1)`
-/

namespace A207424.P13406388900229968501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207423 (n + 1) : ℚ) / (A207421 (n + 1) : ℚ) * (A208365 (n + 1) : ℚ)

end

end A207424.P13406388900229968501

/-! ## A207424.P13616430675033798764

`A208365(n+1)/A207069(n+1)*A208365(n+1)`
-/

namespace A207424.P13616430675033798764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208365 (n + 1) : ℚ) / (A207069 (n + 1) : ℚ) * (A208365 (n + 1) : ℚ)

end

end A207424.P13616430675033798764

/-! ## A207424.P10851779302502062157

`A208365(n+1)²/A207069(n+1)`
-/

namespace A207424.P10851779302502062157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208365 (n + 1) ^ 2 : ℚ) / (A207069 (n + 1) : ℚ)

end

end A207424.P10851779302502062157

/-! ## A207424.P1377679307926872479

`A207423(n+1)²/A207422(n+1)`
-/

namespace A207424.P1377679307926872479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207423 (n + 1) ^ 2 : ℚ) / (A207422 (n + 1) : ℚ)

end

end A207424.P1377679307926872479

/-!
# A207425: Number of nX7 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically.

The programs for A207425, there is no canonical definition to state claims against.
-/

/-! ## A207425.P7041002581415232278

`A208365(n+1)/A207069(n+1)*A208366(n+1)`
-/

namespace A207425.P7041002581415232278
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208365 (n + 1) : ℚ) / (A207069 (n + 1) : ℚ) * (A208366 (n + 1) : ℚ)

end

end A207425.P7041002581415232278

/-! ## A207425.P11896881599257471567

`A207426(A055999(n+4))`
-/

namespace A207425.P11896881599257471567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207426 (A055999 (n + 4)).toNat

end

end A207425.P11896881599257471567

/-!
# A207426: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically.

The programs for A207426, there is no canonical definition to state claims against.
-/

/-! ## A207426.P14100308990084522522

`A207729(A004907(n+2))`
-/

namespace A207426.P14100308990084522522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207729 (A004907 (n + 2)).toNat

end

end A207426.P14100308990084522522

/-!
# A207427: Number of 3Xn 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically.

The programs for A207427, there is no canonical definition to state claims against.
-/

/-! ## A207427.P10946437241944825774

`A207741(∑[n+2]+4)`
-/

namespace A207427.P10946437241944825774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207741 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207427.P10946437241944825774

/-! ## A207427.P12286259272737968949

`A207426(A167614(n+1))`
-/

namespace A207427.P12286259272737968949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207426 (A167614 (n + 1)).toNat

end

end A207427.P12286259272737968949

/-!
# A207428: Number of 4Xn 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically.

The programs for A207428, there is no canonical definition to state claims against.
-/

/-! ## A207428.P802658259111563407

`A207426(A141214(n)+7)`
-/

namespace A207428.P802658259111563407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207426 (A141214 n + 7).toNat

end

end A207428.P802658259111563407

/-!
# A207429: Number of 5Xn 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically.

The programs for A207429, there is no canonical definition to state claims against.
-/

/-! ## A207429.P16803699990584572067

`A207426(A167499(n+3))`
-/

namespace A207429.P16803699990584572067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207426 (A167499 (n + 3)).toNat

end

end A207429.P16803699990584572067

/-!
# A207430: Number of 6Xn 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically.

The programs for A207430, there is no canonical definition to state claims against.
-/

/-! ## A207430.P273657236996237242

`A207426(A166136(n+4))`
-/

namespace A207430.P273657236996237242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207426 (A166136 (n + 4)).toNat

end

end A207430.P273657236996237242

/-!
# A207431: Number of 7Xn 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and 0 0 1 and 0 1 0 vertically.

The programs for A207431, there is no canonical definition to state claims against.
-/

/-! ## A207431.P3961304016631524631

`A207426(A167487(n+5))`
-/

namespace A207431.P3961304016631524631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207426 (A167487 (n + 5)).toNat

end

end A207431.P3961304016631524631

/-!
# A207432: Positions of primes in A066680, the badly sieved numbers.

The programs for A207432, there is no canonical definition to state claims against.
-/

/-! ## A207432.P104565168665742573

`eq[2, A000005(A066680(n+1))]+1`
-/

namespace A207432.P104565168665742573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A066680 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A207432.P104565168665742573

/-! ## A207432.P14958981809929050241

`record[A000027(n+1)%A020639(A066680(n+1))]`
-/

namespace A207432.P14958981809929050241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (n + 1)) (A020639 (A066680 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207432.P14958981809929050241

/-! ## A207432.P1187678311245294571

`record[(A005408(n)-n)%A020639(A066680(n+1))]`
-/

namespace A207432.P1187678311245294571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005408 n - (n : ℤ)) (A020639 (A066680 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207432.P1187678311245294571

/-! ## A207432.P6636758502950734101

`record[(A004273(n+1)-n)%A020639(A066680(n+1))]`
-/

namespace A207432.P6636758502950734101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004273 (n + 1) - (n : ℤ)) (A020639 (A066680 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207432.P6636758502950734101

/-! ## A207432.P8847589052422362971

`record[A028242(2*n)%A020639(A066680(n+1))]`
-/

namespace A207432.P8847589052422362971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028242 (2 * n)) (A020639 (A066680 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207432.P8847589052422362971

/-! ## A207432.P6584421447142578171

`A066682(A000040(n+1))`
-/

namespace A207432.P6584421447142578171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066682 (A000040 (n + 1)).toNat

end

end A207432.P6584421447142578171

/-! ## A207432.P6204030290854737438

`A066683(A000040(1+n))`
-/

namespace A207432.P6204030290854737438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066683 (A000040 (1 + n)).toNat

end

end A207432.P6204030290854737438

/-!
# A207433: G.f.: Sum_{n>=0} Product_{k=1..n} (q^k - 1) where q = (1-x^3)/(1-x).

The programs for A207433, there is no canonical definition to state claims against.
-/

/-! ## A207433.P8389257688578491574

`xor(1, A340039(a(n-1)))` with `a(0)=1, a(1)=1`
-/

namespace A207433.P8389257688578491574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.xor 1 (A340039 (a (n - 1)).toNat)

end

end A207433.P8389257688578491574

/-! ## A207433.P5003830530828309900

`A008617(3*floor(Δ[e*n!]))`
-/

namespace A207433.P5003830530828309900
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp 1 * (Nat.factorial n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008617 (3 * ⌊f1 (n + 1) - f1 n⌋).toNat

end

end A207433.P5003830530828309900

/-!
# A207434: L.g.f.: log( Sum_{n>=0} Product_{k=1..n} ((1+x)^k - 1) ) = Sum_{n>=1} a(n)*x^n/n.

The programs for A207434, there is no canonical definition to state claims against.
-/

/-! ## A207434.P8554455547260509136

`A111546(n)+A056239(A152804(n))`
-/

namespace A207434.P8554455547260509136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111546 n + A056239 (A152804 n).toNat

end

end A207434.P8554455547260509136

/-!
# A207435: Number of n X n 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207435, there is no canonical definition to state claims against.
-/

/-! ## A207435.P3924600679181673946

`A207442(∑[4*n]+1)`
-/

namespace A207435.P3924600679181673946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207442 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207435.P3924600679181673946

/-! ## A207435.P5363293070178345833

`record[root(A207442(n+1), A143182(n))]`
-/

namespace A207435.P5363293070178345833
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A207442 (n + 1) : ℝ) ^ (1 / (A143182 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207435.P5363293070178345833

/-! ## A207435.P11183739971757937389

`record[gcd(A049581(n), A207442(n+1))]`
-/

namespace A207435.P11183739971757937389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049581 n) (A207442 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207435.P11183739971757937389

/-!
# A207436: Number of n X 2 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207436, the canonical program `A207436.P9603607475832836743` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207436 has offset 1).

The definition of A207436 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 238 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207436.P12123086130940623778

`ogf((4-20x^2-7x^3+24x^4+6x^5-5x^6)/(1-4x+2x^2+6x^3-4x^4-2x^5+x^6))`
-/

namespace A207436.P12123086130940623778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 0, -20, -7, 24, 6, -5] [1, -4, 2, 6, -4, -2, 1] n

end

end A207436.P12123086130940623778

namespace A207436

/-- `ogf((4-20x^2-7x^3+24x^4+6x^5-5x^6)/(1-4x+2x^2+6x^3-4x^4-2x^5+x^6))` -/
def P12123086130940623778.Spec : Prop :=
  ∀ n, P12123086130940623778.a n = A207436 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12123086130940623778.correct : P12123086130940623778.Spec := by
  sequence_tactic Tactics.keepers_merged [A207436] [A207436.P12123086130940623778.a, A207436.P9603607475832836743.f1, A207436.P9603607475832836743.a] []

end A207436

/-! ## A207436.P12551892666457578103

`record[floor(ϕ*a(n-2))]²` with `a(0)=2, a(1)=4`
-/

namespace A207436.P12551892666457578103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n f1 =>
  ⌊Real.goldenRatio * (f1 (n - 2) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A207436.P12551892666457578103

namespace A207436

/-- `record[floor(ϕ*a(n-2))]²` -/
def P12551892666457578103.Spec : Prop :=
  ∀ n, P12551892666457578103.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P14744233243889456151

`∑[round(ϕ*a(n-1))]²` with `a(0)=2, a(1)=2, a(2)=2`
-/

namespace A207436.P14744233243889456151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 2] fun n f1 =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (f1 (n - 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A207436.P14744233243889456151

namespace A207436

/-- `∑[round(ϕ*a(n-1))]²` -/
def P14744233243889456151.Spec : Prop :=
  ∀ n, P14744233243889456151.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P13592754002826230853

`(∑{#}[n, C(2+n-#, #)]+1)²`
-/

namespace A207436.P13592754002826230853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), Nat.choose ((2 + n : ℤ) - (k : ℤ)).toNat k + 1) ^ 2

end

end A207436.P13592754002826230853

namespace A207436

/-- `(∑{#}[n, C(2+n-#, #)]+1)²` -/
def P13592754002826230853.Spec : Prop :=
  ∀ n, (P13592754002826230853.a n : ℤ) = A207436 (n + 1)

end A207436

/-! ## A207436.P9603607475832836743

`∑[a(n-1)+a(n-2)]²` with `a(0)=2, a(1)=2, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207436

/-- `∑[a(n-1)+a(n-2)]²` -/
def P9603607475832836743.Spec : Prop :=
  ∀ n, (P9603607475832836743.a n : ℤ) = A207436 (n + 1)

theorem P9603607475832836743.correct : P9603607475832836743.Spec := by
  intro n
  simp only [A207436, Nat.add_sub_cancel]

end A207436

/-! ## A207436.P12637529057632792897

`(abs(Δ[a(n-2)-a(n-1)])+1)²` with `a(0)=0, a(1)=1, a(2)=-2`
-/

namespace A207436.P12637529057632792897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, -2] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (|f1 (n + 1) - f1 n| + 1) ^ 2

end

end A207436.P12637529057632792897

namespace A207436

/-- `(abs(Δ[a(n-2)-a(n-1)])+1)²` -/
def P12637529057632792897.Spec : Prop :=
  ∀ n, P12637529057632792897.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P12172015189196394412

`(A071679(n+1)+1)²`
-/

namespace A207436.P12172015189196394412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A071679 (n + 1) + 1) ^ 2

end

end A207436.P12172015189196394412

namespace A207436

/-- `(A071679(n+1)+1)²` -/
def P12172015189196394412.Spec : Prop :=
  ∀ n, P12172015189196394412.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P10176201507795273851

`A259623(2*(n+1))²`
-/

namespace A207436.P10176201507795273851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259623 (2 * (n + 1)) ^ 2

end

end A207436.P10176201507795273851

namespace A207436

/-- `A259623(2*(n+1))²` -/
def P10176201507795273851.Spec : Prop :=
  ∀ n, P10176201507795273851.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P13494024791637006030

`(A116470(2*n+1)+1)²`
-/

namespace A207436.P13494024791637006030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A116470 (2 * n + 1) + 1) ^ 2

end

end A207436.P13494024791637006030

namespace A207436

/-- `(A116470(2*n+1)+1)²` -/
def P13494024791637006030.Spec : Prop :=
  ∀ n, P13494024791637006030.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P6828973993725240584

`(A061489(2*n+1)+2)²`
-/

namespace A207436.P6828973993725240584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A061489 (2 * n + 1) + 2) ^ 2

end

end A207436.P6828973993725240584

namespace A207436

/-- `(A061489(2*n+1)+2)²` -/
def P6828973993725240584.Spec : Prop :=
  ∀ n, P6828973993725240584.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P11725264587840594686

`(A258085(2*n+1)+2)²`
-/

namespace A207436.P11725264587840594686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A258085 (2 * n + 1) + 2) ^ 2

end

end A207436.P11725264587840594686

namespace A207436

/-- `(A258085(2*n+1)+2)²` -/
def P11725264587840594686.Spec : Prop :=
  ∀ n, P11725264587840594686.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P1287199705006176809

`(A000045(n+3)+ceil(sin(n)²))²`
-/

namespace A207436.P1287199705006176809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 3) + ⌈Real.sin (n : ℝ) ^ 2⌉) ^ 2

end

end A207436.P1287199705006176809

namespace A207436

/-- `(A000045(n+3)+ceil(sin(n)²))²` -/
def P1287199705006176809.Spec : Prop :=
  ∀ n, P1287199705006176809.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P3044419285392673913

`∑[A000045(n+1)+C(n, n²)]²`
-/

namespace A207436.P3044419285392673913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (Nat.choose n (n ^ 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A207436.P3044419285392673913

namespace A207436

/-- `∑[A000045(n+1)+C(n, n²)]²` -/
def P3044419285392673913.Spec : Prop :=
  ∀ n, P3044419285392673913.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P14003613139667309126

`(A000045(n+3-C(2, n+2))+1)²`
-/

namespace A207436.P14003613139667309126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 3 - Nat.choose 2 (n + 2)) + 1) ^ 2

end

end A207436.P14003613139667309126

namespace A207436

/-- `(A000045(n+3-C(2, n+2))+1)²` -/
def P14003613139667309126.Spec : Prop :=
  ∀ n, P14003613139667309126.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P14267761715609355856

`(A000045(gcd(n+3, C(2, n+2)))+1)²`
-/

namespace A207436.P14267761715609355856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000045 (Nat.gcd (n + 3) (Nat.choose 2 (n + 2))) + 1) ^ 2

end

end A207436.P14267761715609355856

namespace A207436

/-- `(A000045(gcd(n+3, C(2, n+2)))+1)²` -/
def P14267761715609355856.Spec : Prop :=
  ∀ n, P14267761715609355856.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P3930035691928147761

`∑[A000045(floor(2/(n+1)+n+1))]²`
-/

namespace A207436.P3930035691928147761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 ⌊2 / (n + 1 : ℚ) + (n + 1 : ℚ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A207436.P3930035691928147761

namespace A207436

/-- `∑[A000045(floor(2/(n+1)+n+1))]²` -/
def P3930035691928147761.Spec : Prop :=
  ∀ n, P3930035691928147761.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P17330646677506686340

`∑[A000045(n-1)+a(n-1)]²` with `a(0)=2, a(1)=2, a(2)=2`
-/

namespace A207436.P17330646677506686340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 2] fun n f1 =>
  A000045 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A207436.P17330646677506686340

namespace A207436

/-- `∑[A000045(n-1)+a(n-1)]²` -/
def P17330646677506686340.Spec : Prop :=
  ∀ n, P17330646677506686340.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P15192201161255046668

`(A123231(A103517(n))+1)²`
-/

namespace A207436.P15192201161255046668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A123231 (A103517 n).toNat + 1) ^ 2

end

end A207436.P15192201161255046668

namespace A207436

/-- `(A123231(A103517(n))+1)²` -/
def P15192201161255046668.Spec : Prop :=
  ∀ n, P15192201161255046668.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P17396090511847074539

`(A057427(n)+A020695(n))²`
-/

namespace A207436.P17396090511847074539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 n + A020695 n) ^ 2

end

end A207436.P17396090511847074539

namespace A207436

/-- `(A057427(n)+A020695(n))²` -/
def P17396090511847074539.Spec : Prop :=
  ∀ n, P17396090511847074539.a n = A207436 (n + 1)

end A207436

/-! ## A207436.P15063035000448360255

`(A000007(n)-A048577(n))²`
-/

namespace A207436.P15063035000448360255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000007 n - A048577 n) ^ 2

end

end A207436.P15063035000448360255

namespace A207436

/-- `(A000007(n)-A048577(n))²` -/
def P15063035000448360255.Spec : Prop :=
  ∀ n, P15063035000448360255.a n = A207436 (n + 1)

end A207436

/-!
# A207437: Number of n X 3 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207437, the canonical program `A207437.P2131631861465053712` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207437 has offset 1).

The definition of A207437 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207437.P2131631861465053712

`ogf((6-78x^2-3x^3+286x^4-23x^5-321x^6+64x^7+87x^8-22x^9)/(1-6x+5x^2+22x^3-32x^4-16x^5+35x^6-2x^7-9x^8+2x^9))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207437

/-- `ogf((6-78x^2-3x^3+286x^4-23x^5-321x^6+64x^7+87x^8-22x^9)/(1-6x+5x^2+22x^3-32x^4-16x^5+35x^6-2x^7-9x^8+2x^9))` -/
def P2131631861465053712.Spec : Prop :=
  ∀ n, P2131631861465053712.a n = A207437 (n + 1)

theorem P2131631861465053712.correct : P2131631861465053712.Spec := by
  intro n
  simp only [A207437, Nat.add_sub_cancel]

end A207437

/-! ## A207437.P8159537811624590478

`A207442(∑[n+3]+1)`
-/

namespace A207437.P8159537811624590478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207442 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207437.P8159537811624590478

namespace A207437

/-- `A207442(∑[n+3]+1)` -/
def P8159537811624590478.Spec : Prop :=
  ∀ n, P8159537811624590478.a n = A207437 (n + 1)

end A207437

/-!
# A207438: Number of nX4 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207438, there is no canonical definition to state claims against.
-/

/-! ## A207438.P7267335110376416057

`A207442(A141214(n+1))`
-/

namespace A207438.P7267335110376416057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207442 (A141214 (n + 1)).toNat

end

end A207438.P7267335110376416057

/-!
# A207439: Number of nX5 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207439, there is no canonical definition to state claims against.
-/

/-! ## A207439.P15220201239911535430

`A207442(Δ[A264443(n)])`
-/

namespace A207439.P15220201239911535430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207442 (f1 (n + 1) - f1 n).toNat

end

end A207439.P15220201239911535430

/-!
# A207440: Number of nX6 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207440, there is no canonical definition to state claims against.
-/

/-! ## A207440.P7509427796314976407

`A207442(A052905(n+3))`
-/

namespace A207440.P7509427796314976407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207442 (A052905 (n + 3)).toNat

end

end A207440.P7509427796314976407

/-!
# A207441: Number of nX7 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207441, there is no canonical definition to state claims against.
-/

/-! ## A207441.P5466143420181195545

`A207442(A056121(n)+22)`
-/

namespace A207441.P5466143420181195545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207442 (A056121 n + 22).toNat

end

end A207441.P5466143420181195545

/-!
# A207442: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207442, there is no canonical definition to state claims against.
-/

/-! ## A207442.P6931305088783368945

`A241466(A055652(n))+A207564(n+1)`
-/

namespace A207442.P6931305088783368945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241466 (A055652 n).toNat + A207564 (n + 1)

end

end A207442.P6931305088783368945

/-! ## A207442.P13313236163836101694

`A207391(n+1)+A067169(A193842(n))`
-/

namespace A207442.P13313236163836101694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207391 (n + 1) + A067169 ((A193842 n).toNat + 11)

end

end A207442.P13313236163836101694

/-! ## A207442.P4505108939651164970

`A207938(n+1)+A067169(A193842(n))`
-/

namespace A207442.P4505108939651164970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207938 (n + 1) + A067169 ((A193842 n).toNat + 11)

end

end A207442.P4505108939651164970

/-! ## A207442.P2259247651698693251

`A349797(A000930(n))+A207123(n+1)`
-/

namespace A207442.P2259247651698693251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349797 (A000930 n).toNat + A207123 (n + 1)

end

end A207442.P2259247651698693251

/-! ## A207442.P3243291000514342194

`xor(A067169(A193842(n)), A207068(n+1))`
-/

namespace A207442.P3243291000514342194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A067169 ((A193842 n).toNat + 11)) (A207068 (n + 1))

end

end A207442.P3243291000514342194

/-!
# A207443: Number of 3Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207443, there is no canonical definition to state claims against.
-/

/-! ## A207443.P15742042609412646954

`A207442(∑[n+2]+4)`
-/

namespace A207443.P15742042609412646954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207442 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207443.P15742042609412646954

/-!
# A207444: Number of 4Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207444, there is no canonical definition to state claims against.
-/

/-! ## A207444.P3703211785669630958

`A207442(A141214(n)+7)`
-/

namespace A207444.P3703211785669630958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207442 (A141214 n + 7).toNat

end

end A207444.P3703211785669630958

/-!
# A207445: Number of 5Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207445, there is no canonical definition to state claims against.
-/

/-! ## A207445.P15723834300088791817

`A207442(A056000(n)+15)`
-/

namespace A207445.P15723834300088791817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207442 (A056000 n + 15).toNat

end

end A207445.P15723834300088791817

/-!
# A207446: Number of 6Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207446, there is no canonical definition to state claims against.
-/

/-! ## A207446.P1477269804225435249

`A207442(A166136(n+4))`
-/

namespace A207446.P1477269804225435249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207442 (A166136 (n + 4)).toNat

end

end A207446.P1477269804225435249

/-!
# A207447: Number of 7Xn 0..1 arrays avoiding 0 0 1 and 0 1 0 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207447, there is no canonical definition to state claims against.
-/

/-! ## A207447.P11706527495249271415

`A207442(eq[11, A066657(n)])`
-/

namespace A207447.P11706527495249271415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207442 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A207447.P11706527495249271415

/-!
# A207448: Number of n X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207448, there is no canonical definition to state claims against.
-/

/-! ## A207448.P8307840387380941673

`A207453(∑[4*n]+1)`
-/

namespace A207448.P8307840387380941673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207453 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207448.P8307840387380941673

/-! ## A207448.P14513106476862712207

`record[gcd(A003987(n), A207453(n+1))]`
-/

namespace A207448.P14513106476862712207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A207453 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207448.P14513106476862712207

/-!
# A207449: Number of n X 4 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207449, the canonical program `A207449.P658974316993984427` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207449 has offset 1).

The definition of A207449 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207449.P658974316993984427

`ogf((10+60x-10x^2)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207449

/-- `ogf((10+60x-10x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P658974316993984427.Spec : Prop :=
  ∀ n, P658974316993984427.a n = A207449 (n + 1)

theorem P658974316993984427.correct : P658974316993984427.Spec := by
  intro n
  simp only [A207449, Nat.add_sub_cancel]

end A207449

/-! ## A207449.P10231754949041151992

`10*(n+1)^3+10*(n+1)²-10*(n+1)`
-/

namespace A207449.P10231754949041151992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 * (n + 1) ^ 3 + 10 * (n + 1) ^ 2 : ℤ) - (10 * (n + 1) : ℤ)

end

end A207449.P10231754949041151992

namespace A207449

/-- `10*(n+1)^3+10*(n+1)²-10*(n+1)` -/
def P10231754949041151992.Spec : Prop :=
  ∀ n, P10231754949041151992.a n = A207449 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10231754949041151992.correct : P10231754949041151992.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207449, Nat.add_sub_cancel, A207449.P10231754949041151992.a, A207449.P658974316993984427.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A207449

/-! ## A207449.P1289422355797316476

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=10, a(1)=100, a(2)=330, a(3)=760`
-/

namespace A207449.P1289422355797316476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10, 100, 330, 760] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A207449.P1289422355797316476

namespace A207449

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P1289422355797316476.Spec : Prop :=
  ∀ n, P1289422355797316476.a n = A207449 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1289422355797316476.correct : P1289422355797316476.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207449, Nat.add_sub_cancel, A207449.P1289422355797316476.a, A207449.P658974316993984427.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A207449

/-! ## A207449.P1293631344112209424

`record[10*((n-2)*n*n+1)]`
-/

namespace A207449.P1293631344112209424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * (((n : ℤ) - 2) * (n : ℤ) * (n : ℤ) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207449.P1293631344112209424

namespace A207449

/-- `record[10*((n-2)*n*n+1)]` -/
def P1293631344112209424.Spec : Prop :=
  ∀ n, P1293631344112209424.a n = A207449 (n + 1)

end A207449

/-! ## A207449.P8821328138784403185

`10*A081437(n)`
-/

namespace A207449.P8821328138784403185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A081437 n

end

end A207449.P8821328138784403185

namespace A207449

/-- `10*A081437(n)` -/
def P8821328138784403185.Spec : Prop :=
  ∀ n, P8821328138784403185.a n = A207449 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8821328138784403185.correct : P8821328138784403185.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207449] [A207449.P8821328138784403185.a, A207449.P658974316993984427.a] [A081437, A081437.P14818767288704405254.a]

end A207449

/-! ## A207449.P8714945059913256543

`∑[10*A144390(n+1)]`
-/

namespace A207449.P8714945059913256543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A144390 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207449.P8714945059913256543

namespace A207449

/-- `∑[10*A144390(n+1)]` -/
def P8714945059913256543.Spec : Prop :=
  ∀ n, P8714945059913256543.a n = A207449 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8714945059913256543.correct : P8714945059913256543.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207449, Nat.add_sub_cancel, A207449.P8714945059913256543.f1, A207449.P8714945059913256543.a, A207449.P658974316993984427.a, A144390, A144390.P15660437449972073638.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [10, 60, -10] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A207449

/-! ## A207449.P7522241885680472463

`∑[10*(A140676(n)+1+n)]`
-/

namespace A207449.P7522241885680472463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * (A140676 n + 1 + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207449.P7522241885680472463

namespace A207449

/-- `∑[10*(A140676(n)+1+n)]` -/
def P7522241885680472463.Spec : Prop :=
  ∀ n, P7522241885680472463.a n = A207449 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7522241885680472463.correct : P7522241885680472463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207449] [A207449.P7522241885680472463.f1, A207449.P7522241885680472463.a, A207449.P658974316993984427.a] [A140676, A140676.P3650156373276300927.a]

end A207449

/-! ## A207449.P14473411634465783476

`∑[5*(n*(A016945(n)+7)+2)]`
-/

namespace A207449.P14473411634465783476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * ((n : ℤ) * (A016945 n + 7) + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207449.P14473411634465783476

namespace A207449

/-- `∑[5*(n*(A016945(n)+7)+2)]` -/
def P14473411634465783476.Spec : Prop :=
  ∀ n, P14473411634465783476.a n = A207449 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14473411634465783476.correct : P14473411634465783476.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207449] [A207449.P14473411634465783476.f1, A207449.P14473411634465783476.a, A207449.P658974316993984427.a] [A016945, A016945.P12463160785118576711.a]

end A207449

/-! ## A207449.P594744410270823453

`A207598(n+1)/A017569(n)`
-/

namespace A207449.P594744410270823453
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207598 (n + 1) : ℚ) / (A017569 n : ℚ)

end

end A207449.P594744410270823453

namespace A207449

/-- `A207598(n+1)/A017569(n)` -/
def P594744410270823453.Spec : Prop :=
  ∀ n, P594744410270823453.a n = (A207449 (n + 1) : ℚ)

end A207449

/-! ## A207449.P6803804054053734540

`∑[10*Δ[A085490(n)]]`
-/

namespace A207449.P6803804054053734540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085490 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207449.P6803804054053734540

namespace A207449

/-- `∑[10*Δ[A085490(n)]]` -/
def P6803804054053734540.Spec : Prop :=
  ∀ n, P6803804054053734540.a n = A207449 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6803804054053734540.correct : P6803804054053734540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207449] [A207449.P6803804054053734540.f2, A207449.P6803804054053734540.f1, A207449.P6803804054053734540.a, A207449.P658974316993984427.a] [A085490, A085490.P10919642999791457831.a]

end A207449

/-! ## A207449.P12359396122330181391

`∑[10*(A000567(n+1)+n)]`
-/

namespace A207449.P12359396122330181391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * (A000567 (n + 1) + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207449.P12359396122330181391

namespace A207449

/-- `∑[10*(A000567(n+1)+n)]` -/
def P12359396122330181391.Spec : Prop :=
  ∀ n, P12359396122330181391.a n = A207449 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12359396122330181391.correct : P12359396122330181391.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207449, Nat.add_sub_cancel, A207449.P12359396122330181391.f1, A207449.P12359396122330181391.a, A207449.P658974316993984427.a, A000567, A000567.P17850767079432249295.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [10, 60, -10] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A207449

/-! ## A207449.P5286733352943105197

`A152746(n+1)*A207596(n+1)/A016946(n)`
-/

namespace A207449.P5286733352943105197
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152746 (n + 1) * A207596 (n + 1) : ℚ) / (A016946 n : ℚ)

end

end A207449.P5286733352943105197

namespace A207449

/-- `A152746(n+1)*A207596(n+1)/A016946(n)` -/
def P5286733352943105197.Spec : Prop :=
  ∀ n, P5286733352943105197.a n = (A207449 (n + 1) : ℚ)

end A207449

/-! ## A207449.P1671175474713350829

`A152746(n+1)*A207597(n+1)/A207596(n+1)`
-/

namespace A207449.P1671175474713350829
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152746 (n + 1) * A207597 (n + 1) : ℚ) / (A207596 (n + 1) : ℚ)

end

end A207449.P1671175474713350829

namespace A207449

/-- `A152746(n+1)*A207597(n+1)/A207596(n+1)` -/
def P1671175474713350829.Spec : Prop :=
  ∀ n, P1671175474713350829.a n = (A207449 (n + 1) : ℚ)

end A207449

/-!
# A207450: Number of n X 5 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207450, the canonical program `A207450.P11214547674566199849` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207450 has offset 1).

The definition of A207450 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207450.P11214547674566199849

`ogf((16+192x+80x^2)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207450

/-- `ogf((16+192x+80x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P11214547674566199849.Spec : Prop :=
  ∀ n, P11214547674566199849.a n = A207450 (n + 1)

theorem P11214547674566199849.correct : P11214547674566199849.Spec := by
  intro n
  simp only [A207450, Nat.add_sub_cancel]

end A207450

/-! ## A207450.P9661063925905214343

`48*(n+1)^3-32*(n+1)²`
-/

namespace A207450.P9661063925905214343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (48 * (n + 1) ^ 3 : ℤ) - (32 * (n + 1) ^ 2 : ℤ)

end

end A207450.P9661063925905214343

namespace A207450

/-- `48*(n+1)^3-32*(n+1)²` -/
def P9661063925905214343.Spec : Prop :=
  ∀ n, P9661063925905214343.a n = A207450 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9661063925905214343.correct : P9661063925905214343.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207450, Nat.add_sub_cancel, A207450.P9661063925905214343.a, A207450.P11214547674566199849.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A207450

/-! ## A207450.P17640006841454604121

`A100176(n+1)/(1/4)²`
-/

namespace A207450.P17640006841454604121
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100176 (n + 1) : ℚ) / ((1 : ℚ) / 4) ^ 2

end

end A207450.P17640006841454604121

namespace A207450

/-- `A100176(n+1)/(1/4)²` -/
def P17640006841454604121.Spec : Prop :=
  ∀ n, P17640006841454604121.a n = (A207450 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17640006841454604121.correct : P17640006841454604121.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207450, Nat.add_sub_cancel, A207450.P17640006841454604121.a, A207450.P11214547674566199849.a, A100176, A100176.P16581623128881660207.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [16, 192, 80] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A207450

/-! ## A207450.P9755498732061107215

`Δ[16*A172045(n)]`
-/

namespace A207450.P9755498732061107215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A172045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A207450.P9755498732061107215

namespace A207450

/-- `Δ[16*A172045(n)]` -/
def P9755498732061107215.Spec : Prop :=
  ∀ n, P9755498732061107215.a n = A207450 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9755498732061107215.correct : P9755498732061107215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207450] [A207450.P9755498732061107215.f1, A207450.P9755498732061107215.a, A207450.P11214547674566199849.a] [A172045, A172045.P10592350077727731038.a]

end A207450

/-! ## A207450.P16230841562190755601

`∑[2*Δ[n*A153808(n)]]`
-/

namespace A207450.P16230841562190755601
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A153808 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207450.P16230841562190755601

namespace A207450

/-- `∑[2*Δ[n*A153808(n)]]` -/
def P16230841562190755601.Spec : Prop :=
  ∀ n, P16230841562190755601.a n = A207450 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16230841562190755601.correct : P16230841562190755601.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207450] [A207450.P16230841562190755601.f2, A207450.P16230841562190755601.f1, A207450.P16230841562190755601.a, A207450.P11214547674566199849.a] [A153808, A153808.P12582623721954130915.a]

end A207450

/-! ## A207450.P7275078415363870250

`∑[16*Δ[n*A000567(n)]]`
-/

namespace A207450.P7275078415363870250
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000567 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A207450.P7275078415363870250

namespace A207450

/-- `∑[16*Δ[n*A000567(n)]]` -/
def P7275078415363870250.Spec : Prop :=
  ∀ n, P7275078415363870250.a n = A207450 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7275078415363870250.correct : P7275078415363870250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207450] [A207450.P7275078415363870250.f2, A207450.P7275078415363870250.f1, A207450.P7275078415363870250.a, A207450.P11214547674566199849.a] [A000567, A000567.P17850767079432249295.a]

end A207450

/-!
# A207451: Number of n X 6 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207451, the canonical program `A207451.P11664117944263371421` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207451 has offset 1).

The definition of A207451 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207451.P17518203993584516038

`ogf((26+546x+234x^2-182x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A207451.P17518203993584516038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [26, 546, 234, -182] [1, -5, 10, -10, 5, -1] n

end

end A207451.P17518203993584516038

namespace A207451

/-- `ogf((26+546x+234x^2-182x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P17518203993584516038.Spec : Prop :=
  ∀ n, P17518203993584516038.a n = A207451 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17518203993584516038.correct : P17518203993584516038.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207451, Nat.add_sub_cancel, A207451.P17518203993584516038.a, A207451.P11664117944263371421.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A207451

/-! ## A207451.P11664117944263371421

`26*(n+1)^4+78*(n+1)^3-104*(n+1)²+26*(n+1)`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207451

/-- `26*(n+1)^4+78*(n+1)^3-104*(n+1)²+26*(n+1)` -/
def P11664117944263371421.Spec : Prop :=
  ∀ n, P11664117944263371421.a n = A207451 (n + 1)

theorem P11664117944263371421.correct : P11664117944263371421.Spec := by
  intro n
  simp only [A207451, Nat.add_sub_cancel]

end A207451

/-! ## A207451.P1150202687211460113

`A207453(A052905(n+3))`
-/

namespace A207451.P1150202687211460113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207453 (A052905 (n + 3)).toNat

end

end A207451.P1150202687211460113

namespace A207451

/-- `A207453(A052905(n+3))` -/
def P1150202687211460113.Spec : Prop :=
  ∀ n, P1150202687211460113.a n = A207451 (n + 1)

end A207451

/-!
# A207452: Number of n X 7 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207452, the canonical program `A207452.P3212778044511231629` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207452 has offset 1).

The definition of A207452 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207452.P11069484763627250939

`168*(n+1)^4-84*(n+1)^3-84*(n+1)²+42*(n+1)`
-/

namespace A207452.P11069484763627250939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (168 * (n + 1) ^ 4 : ℤ) - (84 * (n + 1) ^ 3 : ℤ) - (84 * (n + 1) ^ 2 : ℤ) + (42 * (n + 1) : ℤ)

end

end A207452.P11069484763627250939

namespace A207452

/-- `168*(n+1)^4-84*(n+1)^3-84*(n+1)²+42*(n+1)` -/
def P11069484763627250939.Spec : Prop :=
  ∀ n, P11069484763627250939.a n = A207452 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11069484763627250939.correct : P11069484763627250939.Spec := by
  sequence_tactic Tactics.window7_closers_references [A207452] [A207452.P11069484763627250939.a, A207452.P3212778044511231629.f1, A207452.P3212778044511231629.a] [A062392, A062392.P10738096969649155249.a]

end A207452

/-! ## A207452.P3212778044511231629

`(14*n+7)*Δ[6*A062392(n)]`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A207452

/-- `(14*n+7)*Δ[6*A062392(n)]` -/
def P3212778044511231629.Spec : Prop :=
  ∀ n, P3212778044511231629.a n = A207452 (n + 1)

theorem P3212778044511231629.correct : P3212778044511231629.Spec := by
  intro n
  simp only [A207452, Nat.add_sub_cancel]

end A207452

/-! ## A207452.P7716998176029945971

`(41*(n+1)+n+1)*A138179(2*n+1)`
-/

namespace A207452.P7716998176029945971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (41 * (n + 1) + (n + 1) : ℤ) * A138179 (2 * n + 1)

end

end A207452.P7716998176029945971

namespace A207452

/-- `(41*(n+1)+n+1)*A138179(2*n+1)` -/
def P7716998176029945971.Spec : Prop :=
  ∀ n, P7716998176029945971.a n = A207452 (n + 1)

end A207452

/-! ## A207452.P11214681321100476346

`(2*n+1)*42*(n+1)*record[A188653(n+1)]`
-/

namespace A207452.P11214681321100476346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * ((42 * (n + 1) : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A207452.P11214681321100476346

namespace A207452

/-- `(2*n+1)*42*(n+1)*record[A188653(n+1)]` -/
def P11214681321100476346.Spec : Prop :=
  ∀ n, P11214681321100476346.a n = A207452 (n + 1)

end A207452

/-! ## A207452.P14517835470781610921

`A207453(A055999(n+4))`
-/

namespace A207452.P14517835470781610921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207453 (A055999 (n + 4)).toNat

end

end A207452.P14517835470781610921

namespace A207452

/-- `A207453(A055999(n+4))` -/
def P14517835470781610921.Spec : Prop :=
  ∀ n, P14517835470781610921.a n = A207452 (n + 1)

end A207452

/-!
# A207453: T(n,k) = Number of n X k 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207453, there is no canonical definition to state claims against.
-/

/-! ## A207453.P9611324084779679960

`A208287(n+1)-A184944(A109187(n))`
-/

namespace A207453.P9611324084779679960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208287 (n + 1) - A184944 (A109187 n).toNat

end

end A207453.P9611324084779679960

/-! ## A207453.P16265481816156401718

`A208287(n+1)-A331428(A007318(3*n+2))`
-/

namespace A207453.P16265481816156401718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208287 (n + 1) - A331428 (A007318 (3 * n + 2)).toNat

end

end A207453.P16265481816156401718

/-! ## A207453.P9494308756952538421

`A208555(n+1)+A014036(A244519(n))`
-/

namespace A207453.P9494308756952538421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208555 (n + 1) + A014036 (A244519 n).toNat

end

end A207453.P9494308756952538421

/-! ## A207453.P9257055388313813055

`A208555(n+1)-A010894(A051455(n))`
-/

namespace A207453.P9257055388313813055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208555 (n + 1) - A010894 ((A051455 n).toNat + 21)

end

end A207453.P9257055388313813055

/-! ## A207453.P9889770133684491525

`A208555(n+1)-A010894(A062344(n))`
-/

namespace A207453.P9889770133684491525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208555 (n + 1) - A010894 ((A062344 n).toNat + 21)

end

end A207453.P9889770133684491525

/-!
# A207454: Number of 3 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207454, the canonical program `A207454.P1535993317651227784` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207454 has offset 1).

The definition of A207454 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 195 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207454.P14687345288508373173

`ogf((6+30x+12x^2-24x^3)/(1-x-7x^2-2x^3+4x^4))`
-/

namespace A207454.P14687345288508373173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 30, 12, -24] [1, -1, -7, -2, 4] n

end

end A207454.P14687345288508373173

namespace A207454

/-- `ogf((6+30x+12x^2-24x^3)/(1-x-7x^2-2x^3+4x^4))` -/
def P14687345288508373173.Spec : Prop :=
  ∀ n, P14687345288508373173.a n = A207454 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14687345288508373173.correct : P14687345288508373173.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207454, Nat.add_sub_cancel, A207454.P14687345288508373173.a, A207454.P1535993317651227784.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A207454

/-! ## A207454.P1535993317651227784

`a(n-1)+7*a(n-2)+2*a(n-3)-4*a(n-4)` with `a(0)=6, a(1)=36, a(2)=90, a(3)=330`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207454

/-- `a(n-1)+7*a(n-2)+2*a(n-3)-4*a(n-4)` -/
def P1535993317651227784.Spec : Prop :=
  ∀ n, P1535993317651227784.a n = A207454 (n + 1)

theorem P1535993317651227784.correct : P1535993317651227784.Spec := by
  intro n
  simp only [A207454, Nat.add_sub_cancel]

end A207454

/-! ## A207454.P4658123530499834871

`3*A093044(3+n)`
-/

namespace A207454.P4658123530499834871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A093044 (3 + n)

end

end A207454.P4658123530499834871

namespace A207454

/-- `3*A093044(3+n)` -/
def P4658123530499834871.Spec : Prop :=
  ∀ n, P4658123530499834871.a n = A207454 (n + 1)

end A207454

/-! ## A207454.P6348894550181265937

`6*A093042(n+2)`
-/

namespace A207454.P6348894550181265937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A093042 (n + 2)

end

end A207454.P6348894550181265937

namespace A207454

/-- `6*A093042(n+2)` -/
def P6348894550181265937.Spec : Prop :=
  ∀ n, P6348894550181265937.a n = A207454 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6348894550181265937.correct : P6348894550181265937.Spec := by
  sequence_tactic Tactics.window7_closers_references [A207454] [A207454.P6348894550181265937.a, A207454.P1535993317651227784.a] [A093042, A093042.P826109446157459072.a, A000045, A000045.P11838749114346432762.a, A001045, A001045.P7867134490160464591.a]

end A207454

/-! ## A207454.P12176515794638402834

`A000045(n+2)*A092297(n+3)`
-/

namespace A207454.P12176515794638402834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) * A092297 (n + 3)

end

end A207454.P12176515794638402834

namespace A207454

/-- `A000045(n+2)*A092297(n+3)` -/
def P12176515794638402834.Spec : Prop :=
  ∀ n, P12176515794638402834.a n = A207454 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12176515794638402834.correct : P12176515794638402834.Spec := by
  sequence_tactic Tactics.window7_closers_references [A207454] [A207454.P12176515794638402834.a, A207454.P1535993317651227784.a] [A000045, A000045.P11838749114346432762.a, A092297, A092297.P1715959916199650785.a]

end A207454

/-! ## A207454.P14817195705058893101

`Δ[A014131(n+1)]*A000045(n+2)`
-/

namespace A207454.P14817195705058893101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014131 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000045 (n + 2)

end

end A207454.P14817195705058893101

namespace A207454

/-- `Δ[A014131(n+1)]*A000045(n+2)` -/
def P14817195705058893101.Spec : Prop :=
  ∀ n, P14817195705058893101.a n = A207454 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14817195705058893101.correct : P14817195705058893101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A207454] [A207454.P14817195705058893101.f1, A207454.P14817195705058893101.a, A207454.P1535993317651227784.a] [A000045, A000045.P11838749114346432762.a, A014131, A014131.P1862675643098389536.a]

end A207454

/-! ## A207454.P17913143756968485826

`sqrt(A206981(n+1))*sqrt(A208556(n+1))`
-/

namespace A207454.P17913143756968485826
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A206981 (n + 1) : ℝ) * Real.sqrt (A208556 (n + 1) : ℝ)

end

end A207454.P17913143756968485826

namespace A207454

/-- `sqrt(A206981(n+1))*sqrt(A208556(n+1))` -/
def P17913143756968485826.Spec : Prop :=
  ∀ n, P17913143756968485826.a n = (A207454 (n + 1) : ℝ)

end A207454

/-! ## A207454.P5341982186181436207

`sqrt(A206981(n+1)*A208556(n+1))`
-/

namespace A207454.P5341982186181436207
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A206981 (n + 1) * A208556 (n + 1) : ℝ)

end

end A207454.P5341982186181436207

namespace A207454

/-- `sqrt(A206981(n+1)*A208556(n+1))` -/
def P5341982186181436207.Spec : Prop :=
  ∀ n, P5341982186181436207.a n = (A207454 (n + 1) : ℝ)

end A207454

/-! ## A207454.P253094695036337635

`A208555(∑[n+2]+4)`
-/

namespace A207454.P253094695036337635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208555 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207454.P253094695036337635

namespace A207454

/-- `A208555(∑[n+2]+4)` -/
def P253094695036337635.Spec : Prop :=
  ∀ n, P253094695036337635.a n = A207454 (n + 1)

end A207454

/-! ## A207454.P14464737772214725833

`A207453(∑[n+2]+4)`
-/

namespace A207454.P14464737772214725833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207453 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207454.P14464737772214725833

namespace A207454

/-- `A207453(∑[n+2]+4)` -/
def P14464737772214725833.Spec : Prop :=
  ∀ n, P14464737772214725833.a n = A207454 (n + 1)

end A207454

/-!
# A207455: Number of 4 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207455, the canonical program `A207455.P9901723378823911048` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207455 has offset 1).

The definition of A207455 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 174 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207455.P11562375871111233936

`ogf((8+56x+24x^2-72x^3)/(1-x-10x^2-3x^3+9x^4))`
-/

namespace A207455.P11562375871111233936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 56, 24, -72] [1, -1, -10, -3, 9] n

end

end A207455.P11562375871111233936

namespace A207455

/-- `ogf((8+56x+24x^2-72x^3)/(1-x-10x^2-3x^3+9x^4))` -/
def P11562375871111233936.Spec : Prop :=
  ∀ n, P11562375871111233936.a n = A207455 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11562375871111233936.correct : P11562375871111233936.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A207455, Nat.add_sub_cancel, A207455.P11562375871111233936.a, A207455.P9901723378823911048.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A207455

/-! ## A207455.P9901723378823911048

`a(n-1)+10*a(n-2)+3*a(n-3)-9*a(n-4)` with `a(0)=8, a(1)=64, a(2)=168, a(3)=760`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207455

/-- `a(n-1)+10*a(n-2)+3*a(n-3)-9*a(n-4)` -/
def P9901723378823911048.Spec : Prop :=
  ∀ n, P9901723378823911048.a n = A207455 (n + 1)

theorem P9901723378823911048.correct : P9901723378823911048.Spec := by
  intro n
  simp only [A207455, Nat.add_sub_cancel]

end A207455

/-! ## A207455.P17566344790107295150

`A207453(7+∑[n+3])`
-/

namespace A207455.P17566344790107295150
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207453 (7 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A207455.P17566344790107295150

namespace A207455

/-- `A207453(7+∑[n+3])` -/
def P17566344790107295150.Spec : Prop :=
  ∀ n, P17566344790107295150.a n = A207455 (n + 1)

end A207455

/-!
# A207456: Number of 5 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207456, the canonical program `A207456.P6359167861891166117` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207456 has offset 1).

The definition of A207456 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 160 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207456.P6359167861891166117

`ogf((10+90x+40x^2-160x^3)/(1-x-13x^2-4x^3+16x^4))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207456

/-- `ogf((10+90x+40x^2-160x^3)/(1-x-13x^2-4x^3+16x^4))` -/
def P6359167861891166117.Spec : Prop :=
  ∀ n, P6359167861891166117.a n = A207456 (n + 1)

theorem P6359167861891166117.correct : P6359167861891166117.Spec := by
  intro n
  simp only [A207456, Nat.add_sub_cancel]

end A207456

/-! ## A207456.P8429982635449051734

`A207453(10-(n-∑[n+5]))`
-/

namespace A207456.P8429982635449051734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207453 (10 - ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))).toNat

end

end A207456.P8429982635449051734

namespace A207456

/-- `A207453(10-(n-∑[n+5]))` -/
def P8429982635449051734.Spec : Prop :=
  ∀ n, P8429982635449051734.a n = A207456 (n + 1)

end A207456

/-!
# A207457: Number of 6 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207457, the canonical program `A207457.P16865028743346980986` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207457 has offset 1).

The definition of A207457 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207457.P16865028743346980986

`ogf((12+132x+60x^2-300x^3)/(1-x-16x^2-5x^3+25x^4))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207457

/-- `ogf((12+132x+60x^2-300x^3)/(1-x-16x^2-5x^3+25x^4))` -/
def P16865028743346980986.Spec : Prop :=
  ∀ n, P16865028743346980986.a n = A207457 (n + 1)

theorem P16865028743346980986.correct : P16865028743346980986.Spec := by
  intro n
  simp only [A207457, Nat.add_sub_cancel]

end A207457

/-! ## A207457.P18017300405218215188

`A207453(A167499(n+4)+1)`
-/

namespace A207457.P18017300405218215188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207453 (A167499 (n + 4) + 1).toNat

end

end A207457.P18017300405218215188

namespace A207457

/-- `A207453(A167499(n+4)+1)` -/
def P18017300405218215188.Spec : Prop :=
  ∀ n, P18017300405218215188.a n = A207457 (n + 1)

end A207457

/-!
# A207458: Number of 7 X n 0..1 arrays avoiding 0 0 0 and 0 0 1 horizontally and 0 0 1 and 1 0 1 vertically.

The programs for A207458, the canonical program `A207458.P7095984190513351161` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207458 has offset 1).

The definition of A207458 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 144 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207458.P7095984190513351161

`ogf((14+182x+84x^2-504x^3)/(1-x-19x^2-6x^3+36x^4))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207458

/-- `ogf((14+182x+84x^2-504x^3)/(1-x-19x^2-6x^3+36x^4))` -/
def P7095984190513351161.Spec : Prop :=
  ∀ n, P7095984190513351161.a n = A207458 (n + 1)

theorem P7095984190513351161.correct : P7095984190513351161.Spec := by
  intro n
  simp only [A207458, Nat.add_sub_cancel]

end A207458

/-! ## A207458.P14909430733570590051

`A207453(A167487(n+5))`
-/

namespace A207458.P14909430733570590051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207453 (A167487 (n + 5)).toNat

end

end A207458.P14909430733570590051

namespace A207458

/-- `A207453(A167487(n+5))` -/
def P14909430733570590051.Spec : Prop :=
  ∀ n, P14909430733570590051.a n = A207458 (n + 1)

end A207458

/-!
# A207460: Let a(1) = 4. For n > 1, a(n) is the least number greater than a(n-1) such that the Hamming distance D(a(n-1),a(n)) = 4.

The programs for A207460, there is no canonical definition to state claims against.
-/

/-! ## A207460.P11859862818893486637

`A182336(a(n-1))` with `a(0)=4`
-/

namespace A207460.P11859862818893486637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A182336 (a (n - 1)).toNat

end

end A207460.P11859862818893486637

/-!
# A207461: Number of n X n 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically.

The programs for A207461, there is no canonical definition to state claims against.
-/

/-! ## A207461.P938461337007730904

`A207467(∑[4*n]+1)`
-/

namespace A207461.P938461337007730904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207467 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207461.P938461337007730904

/-! ## A207461.P14831072030141797624

`record[gcd(A037012(n), A207467(n+1))]`
-/

namespace A207461.P14831072030141797624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037012 n) (A207467 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207461.P14831072030141797624

/-! ## A207461.P3277839091921652963

`record[root(A207467(n+1), A274651(n+1))]`
-/

namespace A207461.P3277839091921652963
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A207467 (n + 1) : ℝ) ^ (1 / (A274651 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207461.P3277839091921652963

/-!
# A207462: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically.

The programs for A207462, there is no canonical definition to state claims against.
-/

/-! ## A207462.P15619051929976964391

`A207918(∑[n+3]+1)`
-/

namespace A207462.P15619051929976964391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207918 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207462.P15619051929976964391

/-! ## A207462.P10427004381209319018

`A208698(∑[n+3]+1)`
-/

namespace A207462.P10427004381209319018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208698 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207462.P10427004381209319018

/-! ## A207462.P14249244112278719378

`A207467(∑[n+3]+1)`
-/

namespace A207462.P14249244112278719378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207467 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207462.P14249244112278719378

/-! ## A207462.P1637194764755298647

`A207519(∑[n+3]+1)`
-/

namespace A207462.P1637194764755298647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207519 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207462.P1637194764755298647

/-!
# A207463: Number of n X 4 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically.

The programs for A207463, there is no canonical definition to state claims against.
-/

/-! ## A207463.P5388436234276900754

`A207467(A141214(n+1))`
-/

namespace A207463.P5388436234276900754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207467 (A141214 (n + 1)).toNat

end

end A207463.P5388436234276900754

/-! ## A207463.P3094441602610834185

`A207519(A155212(n)+5)`
-/

namespace A207463.P3094441602610834185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207519 (A155212 n + 5).toNat

end

end A207463.P3094441602610834185

/-!
# A207464: Number of nX5 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically.

The programs for A207464, there is no canonical definition to state claims against.
-/

/-! ## A207464.P7663741961490630057

`A207467(Δ[A264443(n)])`
-/

namespace A207464.P7663741961490630057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207467 (f1 (n + 1) - f1 n).toNat

end

end A207464.P7663741961490630057

/-!
# A207465: Number of nX6 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically.

The programs for A207465, there is no canonical definition to state claims against.
-/

/-! ## A207465.P15334105980693232423

`A207467(A052905(n+3))`
-/

namespace A207465.P15334105980693232423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207467 (A052905 (n + 3)).toNat

end

end A207465.P15334105980693232423

/-!
# A207466: Number of nX7 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically.

The programs for A207466, there is no canonical definition to state claims against.
-/

/-! ## A207466.P6676330480194331298

`A207467(A055999(n+4))`
-/

namespace A207466.P6676330480194331298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207467 (A055999 (n + 4)).toNat

end

end A207466.P6676330480194331298

/-!
# A207467: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically.

The programs for A207467, there is no canonical definition to state claims against.
-/

/-! ## A207467.P15212497525786747751

`A207918(n+1)-A016389(A119502(n))`
-/

namespace A207467.P15212497525786747751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207918 (n + 1) - A016389 (A119502 n).toNat

end

end A207467.P15212497525786747751

/-! ## A207467.P12224293019876973316

`A207918(n+1)-A016389(A152656(n))`
-/

namespace A207467.P12224293019876973316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207918 (n + 1) - A016389 (A152656 n).toNat

end

end A207467.P12224293019876973316

/-! ## A207467.P11231561308947942425

`A207918(n+1)-A070204(A126331(n))`
-/

namespace A207467.P11231561308947942425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207918 (n + 1) - A070204 (A126331 n).toNat

end

end A207467.P11231561308947942425

/-! ## A207467.P18320340153672493123

`A207918(n+1)-A359472(A060281(n+1))`
-/

namespace A207467.P18320340153672493123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207918 (n + 1) - A359472 (A060281 (n + 1)).toNat

end

end A207467.P18320340153672493123

/-! ## A207467.P16419489292884439652

`A207918(n+1)-A014083(3*n+2)^A267326(n)`
-/

namespace A207467.P16419489292884439652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207918 (n + 1) : ℚ) - (A014083 (3 * n + 2) : ℚ) ^ (A267326 n : ℤ)

end

end A207467.P16419489292884439652

/-!
# A207468: Number of 4Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically.

The programs for A207468, there is no canonical definition to state claims against.
-/

/-! ## A207468.P4365118113261484094

`A207467(∑[n+3]+7)`
-/

namespace A207468.P4365118113261484094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207467 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A207468.P4365118113261484094

/-!
# A207469: Number of 5Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically.

The programs for A207469, there is no canonical definition to state claims against.
-/

/-! ## A207469.P4795975033069605500

`A207467(A167499(n+3))`
-/

namespace A207469.P4795975033069605500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207467 (A167499 (n + 3)).toNat

end

end A207469.P4795975033069605500

/-!
# A207470: Number of 6Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically.

The programs for A207470, there is no canonical definition to state claims against.
-/

/-! ## A207470.P14906990106675100766

`A207467(A167614(n+4)+3)`
-/

namespace A207470.P14906990106675100766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207467 (A167614 (n + 4) + 3).toNat

end

end A207470.P14906990106675100766

/-!
# A207471: Number of 7 X n 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 0 and 1 0 1 vertically.

The programs for A207471, there is no canonical definition to state claims against.
-/

/-! ## A207471.P12206220689691744465

`A207467(A167499(n+5)+2)`
-/

namespace A207471.P12206220689691744465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207467 (A167499 (n + 5) + 2).toNat

end

end A207471.P12206220689691744465

/-!
# A207473: Number of n X n 0..3 arrays avoiding the patterns z z+1 z or z z-1 z in any row, column or nw-se diagonal.

The programs for A207473, there is no canonical definition to state claims against.
-/

/-! ## A207473.P12651047878238260485

`A207479((n+1)²+n²)`
-/

namespace A207473.P12651047878238260485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207479 ((n + 1) ^ 2 + n ^ 2)

end

end A207473.P12651047878238260485

/-!
# A207474: Number of nX3 0..3 arrays avoiding the patterns z z+1 z or z z-1 z in any row, column or nw-se diagonal.

The programs for A207474, there is no canonical definition to state claims against.
-/

/-! ## A207474.P10975045346915389208

`A207479(∑[n+2]+4)`
-/

namespace A207474.P10975045346915389208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207479 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A207474.P10975045346915389208

/-!
# A207475: Number of n X 4 0..3 arrays avoiding the patterns z z+1 z or z z-1 z in any row, column or nw-se diagonal.

The programs for A207475, there is no canonical definition to state claims against.
-/

/-! ## A207475.P1766132220496019344

`A207479(A141214(n)+7)`
-/

namespace A207475.P1766132220496019344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207479 (A141214 n + 7).toNat

end

end A207475.P1766132220496019344

/-!
# A207476: Number of nX5 0..3 arrays avoiding the patterns z z+1 z or z z-1 z in any row, column or nw-se diagonal.

The programs for A207476, there is no canonical definition to state claims against.
-/

/-! ## A207476.P13195287145860954756

`A207479(A374005(n+1))`
-/

namespace A207476.P13195287145860954756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207479 (A374005 (n + 1)).toNat

end

end A207476.P13195287145860954756

/-!
# A207477: Number of n X 6 0..3 arrays avoiding the patterns z z+1 z or z z-1 z in any row, column or nw-se diagonal.

The programs for A207477, there is no canonical definition to state claims against.
-/

/-! ## A207477.P10452773220310145992

`A207479(eq[8, A185782(n+1)])`
-/

namespace A207477.P10452773220310145992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207479 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A207477.P10452773220310145992

/-!
# A207478: Number of nX7 0..3 arrays avoiding the patterns z z+1 z or z z-1 z in any row, column or nw-se diagonal.

The programs for A207478, there is no canonical definition to state claims against.
-/

/-! ## A207478.P7957672693246710835

`A207479(eq[10, A185782(n+1)])`
-/

namespace A207478.P7957672693246710835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207479 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A207478.P7957672693246710835

/-!
# A207480: a(n) = (3/2)*(1+prime(n)) - prime(n+1).

The programs for A207480, the canonical program `A207480.P11375312219797143362` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207480 has offset 2).

The definition of A207480 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A207480.P11375312219797143362

`3*(1+A000040(n+2))/2-A000040(n+3)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A207480

/-- `3*(1+A000040(n+2))/2-A000040(n+3)` -/
def P11375312219797143362.Spec : Prop :=
  ∀ n, P11375312219797143362.a n = (A207480 (n + 2) : ℚ)

end A207480

/-! ## A207480.P8627836333018945408

`3/2*(1+A000040(n+2))-A000040(n+3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A207480.P8627836333018945408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * (1 + A000040 (n + 2) : ℚ) - (A000040 (n + 3) : ℚ)

end

end A207480.P8627836333018945408

namespace A207480

/-- `3/2*(1+A000040(n+2))-A000040(n+3)` -/
def P8627836333018945408.Spec : Prop :=
  ∀ n, P8627836333018945408.a n = (A207480 (n + 2) : ℚ)

end A207480

/-! ## A207480.P14697269024681845752

`A006254(1+n)-A176246(n+1)`
-/

namespace A207480.P14697269024681845752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006254 (1 + n) - A176246 (n + 1)

end

end A207480.P14697269024681845752

namespace A207480

/-- `A006254(1+n)-A176246(n+1)` -/
def P14697269024681845752.Spec : Prop :=
  ∀ n, P14697269024681845752.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P3014262561319467079

`A245685(n+1)-A215848(n+1)`
-/

namespace A207480.P3014262561319467079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245685 (n + 1) - A215848 (n + 1)

end

end A207480.P3014262561319467079

namespace A207480

/-- `A245685(n+1)-A215848(n+1)` -/
def P3014262561319467079.Spec : Prop :=
  ∀ n, P3014262561319467079.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P10987140045747893429

`A283623(n+1)-A258326(n+1)`
-/

namespace A207480.P10987140045747893429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283623 (n + 1) - A258326 (n + 1)

end

end A207480.P10987140045747893429

namespace A207480

/-- `A283623(n+1)-A258326(n+1)` -/
def P10987140045747893429.Spec : Prop :=
  ∀ n, P10987140045747893429.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P15082678527331054573

`A098090(n+1)-A001223(n+2)`
-/

namespace A207480.P15082678527331054573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098090 (n + 1) - A001223 (n + 2)

end

end A207480.P15082678527331054573

namespace A207480

/-- `A098090(n+1)-A001223(n+2)` -/
def P15082678527331054573.Spec : Prop :=
  ∀ n, P15082678527331054573.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P15959330553368768963

`A014302(n+3)%A006254(n+1)`
-/

namespace A207480.P15959330553368768963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014302 (n + 3)) (A006254 (n + 1))

end

end A207480.P15959330553368768963

namespace A207480

/-- `A014302(n+3)%A006254(n+1)` -/
def P15959330553368768963.Spec : Prop :=
  ∀ n, P15959330553368768963.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P18408745485403568936

`A245685(n+1)-A065091(n+2)`
-/

namespace A207480.P18408745485403568936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245685 (n + 1) - A065091 (n + 2)

end

end A207480.P18408745485403568936

namespace A207480

/-- `A245685(n+1)-A065091(n+2)` -/
def P18408745485403568936.Spec : Prop :=
  ∀ n, P18408745485403568936.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P7442645933827328668

`A006094(n+2)%A006254(n+1)`
-/

namespace A207480.P7442645933827328668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006094 (n + 2)) (A006254 (n + 1))

end

end A207480.P7442645933827328668

namespace A207480

/-- `A006094(n+2)%A006254(n+1)` -/
def P7442645933827328668.Spec : Prop :=
  ∀ n, P7442645933827328668.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P16844367323064757146

`A098090(n+1)-Δ[A065091(n+1)]`
-/

namespace A207480.P16844367323064757146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098090 (n + 1) - (f1 (n + 1) - f1 n)

end

end A207480.P16844367323064757146

namespace A207480

/-- `A098090(n+1)-Δ[A065091(n+1)]` -/
def P16844367323064757146.Spec : Prop :=
  ∀ n, P16844367323064757146.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P17132218417216676633

`A098090(n+1)-Δ[A154115(n+1)]`
-/

namespace A207480.P17132218417216676633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154115 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098090 (n + 1) - (f1 (n + 1) - f1 n)

end

end A207480.P17132218417216676633

namespace A207480

/-- `A098090(n+1)-Δ[A154115(n+1)]` -/
def P17132218417216676633.Spec : Prop :=
  ∀ n, P17132218417216676633.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P17051321738609351685

`A111333(n+2)+1-A001223(n+2)`
-/

namespace A207480.P17051321738609351685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111333 (n + 2) + (1 - A001223 (n + 2))

end

end A207480.P17051321738609351685

namespace A207480

/-- `A111333(n+2)+1-A001223(n+2)` -/
def P17051321738609351685.Spec : Prop :=
  ∀ n, P17051321738609351685.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P14242015287253398205

`A102781(n+2)+2-A001223(n+2)`
-/

namespace A207480.P14242015287253398205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102781 (n + 2) + (2 - A001223 (n + 2))

end

end A207480.P14242015287253398205

namespace A207480

/-- `A102781(n+2)+2-A001223(n+2)` -/
def P14242015287253398205.Spec : Prop :=
  ∀ n, P14242015287253398205.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P6164787600341889075

`A130290(n+2)+2-A001223(n+2)`
-/

namespace A207480.P6164787600341889075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130290 (n + 2) + (2 - A001223 (n + 2))

end

end A207480.P6164787600341889075

namespace A207480

/-- `A130290(n+2)+2-A001223(n+2)` -/
def P6164787600341889075.Spec : Prop :=
  ∀ n, P6164787600341889075.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P17849128272443432023

`A102781(n+2)-2*A100820(n+2)`
-/

namespace A207480.P17849128272443432023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102781 (n + 2) - 2 * A100820 (n + 2)

end

end A207480.P17849128272443432023

namespace A207480

/-- `A102781(n+2)-2*A100820(n+2)` -/
def P17849128272443432023.Spec : Prop :=
  ∀ n, P17849128272443432023.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P1986031963827221253

`A008864(n+2)/2-A046933(n+2)`
-/

namespace A207480.P1986031963827221253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008864 (n + 2) : ℚ) / 2 - (A046933 (n + 2) : ℚ)

end

end A207480.P1986031963827221253

namespace A207480

/-- `A008864(n+2)/2-A046933(n+2)` -/
def P1986031963827221253.Spec : Prop :=
  ∀ n, P1986031963827221253.a n = (A207480 (n + 2) : ℚ)

end A207480

/-! ## A207480.P4601001242358375434

`A062234(n+2)-A086801(n+2)/2`
-/

namespace A207480.P4601001242358375434
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062234 (n + 2) : ℚ) - (A086801 (n + 2) : ℚ) / 2

end

end A207480.P4601001242358375434

namespace A207480

/-- `A062234(n+2)-A086801(n+2)/2` -/
def P4601001242358375434.Spec : Prop :=
  ∀ n, P4601001242358375434.a n = (A207480 (n + 2) : ℚ)

end A207480

/-! ## A207480.P11288006220603362798

`A098090(n+1)-A004277(Δ[A098090(n+1)])`
-/

namespace A207480.P11288006220603362798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098090 (n + 1) - A004277 (f1 (n + 1) - f1 n).toNat

end

end A207480.P11288006220603362798

namespace A207480

/-- `A098090(n+1)-A004277(Δ[A098090(n+1)])` -/
def P11288006220603362798.Spec : Prop :=
  ∀ n, P11288006220603362798.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P1167844381579222656

`A065091(n+1)+A098090(n+1)-A065091(n+2)`
-/

namespace A207480.P1167844381579222656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1) + (A098090 (n + 1) - A065091 (n + 2))

end

end A207480.P1167844381579222656

namespace A207480

/-- `A065091(n+1)+A098090(n+1)-A065091(n+2)` -/
def P1167844381579222656.Spec : Prop :=
  ∀ n, P1167844381579222656.a n = A207480 (n + 2)

end A207480

/-! ## A207480.P4004526473125955377

`A098090(n+1)+A118538(n+1)-A118538(n+2)`
-/

namespace A207480.P4004526473125955377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098090 (n + 1) + (A118538 (n + 1) - A118538 (n + 2))

end

end A207480.P4004526473125955377

namespace A207480

/-- `A098090(n+1)+A118538(n+1)-A118538(n+2)` -/
def P4004526473125955377.Spec : Prop :=
  ∀ n, P4004526473125955377.a n = A207480 (n + 2)

end A207480

/-!
# A207481: Numbers such that e <= p for all p^e in their prime factorization, p prime.

The programs for A207481, the canonical program `A207481.P18338362340274608583` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207481 has offset 1).

The definition of A207481 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8642 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207481.P18162644421215672873

`comp[A185359(n+1)-1]+1`
-/

namespace A207481.P18162644421215672873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185359 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A207481.P18162644421215672873

namespace A207481

/-- `comp[A185359(n+1)-1]+1` -/
def P18162644421215672873.Spec : Prop :=
  ∀ n, (P18162644421215672873.a n : ℤ) = A207481 (n + 1)

end A207481

/-! ## A207481.P18338362340274608583

`record[A377518(1+n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A207481

/-- `record[A377518(1+n)]` -/
def P18338362340274608583.Spec : Prop :=
  ∀ n, P18338362340274608583.a n = A207481 (n + 1)

theorem P18338362340274608583.correct : P18338362340274608583.Spec := by
  intro n
  simp only [A207481, Nat.add_sub_cancel]

end A207481

/-! ## A207481.P2021801654387895266

`record[A380088(1+n)]`
-/

namespace A207481.P2021801654387895266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380088 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207481.P2021801654387895266

namespace A207481

/-- `record[A380088(1+n)]` -/
def P2021801654387895266.Spec : Prop :=
  ∀ n, P2021801654387895266.a n = A207481 (n + 1)

end A207481

/-! ## A207481.P8153826395429707953

`eq[1, A368329(n+1)]+1`
-/

namespace A207481.P8153826395429707953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368329 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A207481.P8153826395429707953

namespace A207481

/-- `eq[1, A368329(n+1)]+1` -/
def P8153826395429707953.Spec : Prop :=
  ∀ n, (P8153826395429707953.a n : ℤ) = A207481 (n + 1)

end A207481

/-! ## A207481.P14322465898866869046

`eq[1, A368331(n+1)]+1`
-/

namespace A207481.P14322465898866869046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368331 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A207481.P14322465898866869046

namespace A207481

/-- `eq[1, A368331(n+1)]+1` -/
def P14322465898866869046.Spec : Prop :=
  ∀ n, (P14322465898866869046.a n : ℤ) = A207481 (n + 1)

end A207481

/-! ## A207481.P16280847515370741899

`eq[1, A185358(n+1)]+1`
-/

namespace A207481.P16280847515370741899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185358 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A207481.P16280847515370741899

namespace A207481

/-- `eq[1, A185358(n+1)]+1` -/
def P16280847515370741899.Spec : Prop :=
  ∀ n, (P16280847515370741899.a n : ℤ) = A207481 (n + 1)

end A207481

/-! ## A207481.P18360231860713031745

`comp[T(n-1,k-1)+T(n-2,k)]` with `a(0)=-2, a(1)=8, a(2)=81, a(3)=0`
-/

namespace A207481.P18360231860713031745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-2, 8, 81, 0] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n + SequenceMachineLib.triUp2 f1 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A207481.P18360231860713031745

namespace A207481

/-- `comp[T(n-1,k-1)+T(n-2,k)]` -/
def P18360231860713031745.Spec : Prop :=
  ∀ n, (P18360231860713031745.a n : ℤ) = A207481 (n + 1)

end A207481

/-! ## A207481.P4602497313432392230

`lt[A294333(A144619(3*n)), 2]`
-/

namespace A207481.P4602497313432392230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294333 (A144619 (3 * n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A207481.P4602497313432392230

namespace A207481

/-- `lt[A294333(A144619(3*n)), 2]` -/
def P4602497313432392230.Spec : Prop :=
  ∀ n, (P4602497313432392230.a n : ℤ) = A207481 (n + 1)

end A207481

/-! ## A207481.P8951305968472477866

`lt[A321379(A262220(n+2)), A010877(n)]`
-/

namespace A207481.P8951305968472477866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321379 (A262220 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010877 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A207481.P8951305968472477866

namespace A207481

/-- `lt[A321379(A262220(n+2)), A010877(n)]` -/
def P8951305968472477866.Spec : Prop :=
  ∀ n, (P8951305968472477866.a n : ℤ) = A207481 (n + 1)

end A207481

/-! ## A207481.P18015167202148750251

`lt[A294335(n), A007947(A113474(n+1))]`
-/

namespace A207481.P18015167202148750251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294335 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A113474 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A207481.P18015167202148750251

namespace A207481

/-- `lt[A294335(n), A007947(A113474(n+1))]` -/
def P18015167202148750251.Spec : Prop :=
  ∀ n, (P18015167202148750251.a n : ℤ) = A207481 (n + 1)

end A207481

/-!
# A207482: Number of n X n 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A207482, there is no canonical definition to state claims against.
-/

/-! ## A207482.P2972200898846045306

`A207488((n+1)²+n²)`
-/

namespace A207482.P2972200898846045306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207488 ((n + 1) ^ 2 + n ^ 2)

end

end A207482.P2972200898846045306

/-! ## A207482.P6881054223227666366

`record[gcd(A114327(n), A207488(n+1))]`
-/

namespace A207482.P6881054223227666366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A207488 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207482.P6881054223227666366

/-!
# A207483: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A207483, the canonical program `A207483.P15473090414693036407` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207483 has offset 1).

The definition of A207483 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 237 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207483.P15473090414693036407

`ogf((6-6x-92x^2+131x^3+307x^4-425x^5-365x^6+401x^7+131x^8-82x^9)/(1-7x+13x^2+10x^3-48x^4+16x^5+47x^6-25x^7-13x^8+6x^9))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207483

/-- `ogf((6-6x-92x^2+131x^3+307x^4-425x^5-365x^6+401x^7+131x^8-82x^9)/(1-7x+13x^2+10x^3-48x^4+16x^5+47x^6-25x^7-13x^8+6x^9))` -/
def P15473090414693036407.Spec : Prop :=
  ∀ n, P15473090414693036407.a n = A207483 (n + 1)

theorem P15473090414693036407.correct : P15473090414693036407.Spec := by
  intro n
  simp only [A207483, Nat.add_sub_cancel]

end A207483

/-! ## A207483.P13294299068141680231

`A207488(∑[n+3]+1)`
-/

namespace A207483.P13294299068141680231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207488 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207483.P13294299068141680231

namespace A207483

/-- `A207488(∑[n+3]+1)` -/
def P13294299068141680231.Spec : Prop :=
  ∀ n, P13294299068141680231.a n = A207483 (n + 1)

end A207483

/-! ## A207483.P16887912563936766583

`A207885(∑[n+3]+1)`
-/

namespace A207483.P16887912563936766583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207885 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207483.P16887912563936766583

namespace A207483

/-- `A207885(∑[n+3]+1)` -/
def P16887912563936766583.Spec : Prop :=
  ∀ n, P16887912563936766583.a n = A207483 (n + 1)

end A207483

/-!
# A207484: Number of nX4 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A207484, there is no canonical definition to state claims against.
-/

/-! ## A207484.P1919209413482555318

`A207488(A141214(n+1))`
-/

namespace A207484.P1919209413482555318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207488 (A141214 (n + 1)).toNat

end

end A207484.P1919209413482555318

/-!
# A207485: Number of nX5 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A207485, there is no canonical definition to state claims against.
-/

/-! ## A207485.P12702056723537845120

`A207488(A046691(n+3))`
-/

namespace A207485.P12702056723537845120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207488 (A046691 (n + 3)).toNat

end

end A207485.P12702056723537845120

/-!
# A207486: Number of nX6 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A207486, there is no canonical definition to state claims against.
-/

/-! ## A207486.P4822431270556336898

`A207488(A052905(n+3))`
-/

namespace A207486.P4822431270556336898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207488 (A052905 (n + 3)).toNat

end

end A207486.P4822431270556336898

/-!
# A207487: Number of nX7 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A207487, there is no canonical definition to state claims against.
-/

/-! ## A207487.P18204027183294324471

`A207488(A055999(n+4))`
-/

namespace A207487.P18204027183294324471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207488 (A055999 (n + 4)).toNat

end

end A207487.P18204027183294324471

/-!
# A207489: Number of 4Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A207489, there is no canonical definition to state claims against.
-/

/-! ## A207489.P17803655612045037548

`A207488(A141214(n)+7)`
-/

namespace A207489.P17803655612045037548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207488 (A141214 n + 7).toNat

end

end A207489.P17803655612045037548

/-!
# A207490: Number of 5Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A207490, there is no canonical definition to state claims against.
-/

/-! ## A207490.P4230625304372513861

`A207488(A000124(n+4)+4)`
-/

namespace A207490.P4230625304372513861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207488 (A000124 (n + 4) + 4).toNat

end

end A207490.P4230625304372513861

/-!
# A207491: Number of 6 X n 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A207491, there is no canonical definition to state claims against.
-/

/-! ## A207491.P2291127158687504790

`A207488(A134869(n+5)+5)`
-/

namespace A207491.P2291127158687504790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207488 (A134869 (n + 5) + 5).toNat

end

end A207491.P2291127158687504790

/-!
# A207492: Number of 7Xn 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 1 1 and 1 1 0 vertically.

The programs for A207492, there is no canonical definition to state claims against.
-/

/-! ## A207492.P2836600392481202847

`A207488(A167487(n+5))`
-/

namespace A207492.P2836600392481202847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207488 (A167487 (n + 5)).toNat

end

end A207492.P2836600392481202847

/-!
# A207493: E.g.f. A(x) is the series reversion of 2*x-1/2*x^2-exp(x)+1.

The programs for A207493, there is no canonical definition to state claims against.
-/

/-! ## A207493.P11009908685931199015

`A004274(abs(Δ[A101682(n)]))`
-/

namespace A207493.P11009908685931199015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101682 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004274 |f1 (n + 1) - f1 n|.toNat

end

end A207493.P11009908685931199015

/-!
# A207494: Number of n X n 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207494, there is no canonical definition to state claims against.
-/

/-! ## A207494.P8173414099053919028

`A207500(∑[4*n]+1)`
-/

namespace A207494.P8173414099053919028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207500 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207494.P8173414099053919028

/-! ## A207494.P9672178395707832985

`record[A003982(n)*A207500(n+1)]`
-/

namespace A207494.P9672178395707832985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A207500 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207494.P9672178395707832985

/-! ## A207494.P2287881208443240497

`record[gcd(A114327(n), A207500(n+1))]`
-/

namespace A207494.P2287881208443240497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A207500 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207494.P2287881208443240497

/-! ## A207494.P3293849272180950649

`record[A207500(n+1)/A207536(2*n+1)]`
-/

namespace A207494.P3293849272180950649
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A207500 (n + 1) : ℚ) / (A207536 (2 * n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A207494.P3293849272180950649

/-!
# A207495: Number of n X 3 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207495, the canonical program `A207495.P5959168758355974435` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A207495 has offset 1).

The definition of A207495 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 186 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A207495.P5959168758355974435

`ogf((6+6x-66x^2-57x^3+119x^4+72x^5-19x^6-11x^7)/(1-5x+2x^2+14x^3-6x^4-8x^5+x^6+x^7))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A207495

/-- `ogf((6+6x-66x^2-57x^3+119x^4+72x^5-19x^6-11x^7)/(1-5x+2x^2+14x^3-6x^4-8x^5+x^6+x^7))` -/
def P5959168758355974435.Spec : Prop :=
  ∀ n, P5959168758355974435.a n = A207495 (n + 1)

theorem P5959168758355974435.correct : P5959168758355974435.Spec := by
  intro n
  simp only [A207495, Nat.add_sub_cancel]

end A207495

/-! ## A207495.P9638928617150146478

`A207960(∑[n+3]+1)`
-/

namespace A207495.P9638928617150146478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207960 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207495.P9638928617150146478

namespace A207495

/-- `A207960(∑[n+3]+1)` -/
def P9638928617150146478.Spec : Prop :=
  ∀ n, P9638928617150146478.a n = A207495 (n + 1)

end A207495

/-! ## A207495.P5154444895600060110

`A207500(∑[n+3]+1)`
-/

namespace A207495.P5154444895600060110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207500 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A207495.P5154444895600060110

namespace A207495

/-- `A207500(∑[n+3]+1)` -/
def P5154444895600060110.Spec : Prop :=
  ∀ n, P5154444895600060110.a n = A207495 (n + 1)

end A207495

/-!
# A207496: Number of nX4 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207496, there is no canonical definition to state claims against.
-/

/-! ## A207496.P4931808312369478542

`A207500(A141214(n+1))`
-/

namespace A207496.P4931808312369478542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207500 (A141214 (n + 1)).toNat

end

end A207496.P4931808312369478542

/-!
# A207497: Number of nX5 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207497, there is no canonical definition to state claims against.
-/

/-! ## A207497.P9815594088405753694

`A207500(A046691(n+3))`
-/

namespace A207497.P9815594088405753694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207500 (A046691 (n + 3)).toNat

end

end A207497.P9815594088405753694

/-!
# A207498: Number of nX6 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207498, there is no canonical definition to state claims against.
-/

/-! ## A207498.P16230123497757735400

`A207500(A052905(n+3))`
-/

namespace A207498.P16230123497757735400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207500 (A052905 (n + 3)).toNat

end

end A207498.P16230123497757735400

/-!
# A207499: Number of nX7 0..1 arrays avoiding 0 0 0 and 0 1 1 horizontally and 0 0 1 and 1 0 0 vertically.

The programs for A207499, there is no canonical definition to state claims against.
-/

/-! ## A207499.P5057760777701464220

`A207500(A055999(n+4))`
-/

namespace A207499.P5057760777701464220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207500 (A055999 (n + 4)).toNat

end

end A207499.P5057760777701464220

