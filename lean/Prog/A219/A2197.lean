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
import Seq.B000.C018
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
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C003
import Seq.B006.C001
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A219700: Number of n X 4 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X 4 array.

The programs for A219700, the canonical program `A219700.P11340690083142595463` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219700 has offset 1).

The definition of A219700 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219700.P11340690083142595463

`ogf((4-29x+106x^2-245x^3+398x^4-466x^5+391x^6-230x^7+106x^8-52x^9+23x^10-2x^11-2x^12)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219700

/-- `ogf((4-29x+106x^2-245x^3+398x^4-466x^5+391x^6-230x^7+106x^8-52x^9+23x^10-2x^11-2x^12)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P11340690083142595463.Spec : Prop :=
  ∀ n, P11340690083142595463.a n = A219700 (n + 1)

theorem P11340690083142595463.correct : P11340690083142595463.Spec := by
  intro n
  simp only [A219700, Nat.add_sub_cancel]

end A219700

/-! ## A219700.P15978054058844782558

`A219704(∑[n+3]+7)`
-/

namespace A219700.P15978054058844782558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219704 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219700.P15978054058844782558

namespace A219700

/-- `A219704(∑[n+3]+7)` -/
def P15978054058844782558.Spec : Prop :=
  ∀ n, P15978054058844782558.a n = A219700 (n + 1)

end A219700

/-!
# A219701: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX5 array.

The programs for A219701, there is no canonical definition to state claims against.
-/

/-! ## A219701.P15796142681904946449

`A219704(A374005(n+1))`
-/

namespace A219701.P15796142681904946449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219704 (A374005 (n + 1)).toNat

end

end A219701.P15796142681904946449

/-!
# A219702: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX6 array.

The programs for A219702, there is no canonical definition to state claims against.
-/

/-! ## A219702.P15899805031644667247

`A219704(A374007(n+1))`
-/

namespace A219702.P15899805031644667247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219704 (A374007 (n + 1)).toNat

end

end A219702.P15899805031644667247

/-!
# A219703: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX7 array.

The programs for A219703, there is no canonical definition to state claims against.
-/

/-! ## A219703.P5235714644069821309

`A219704(A374008(n+1))`
-/

namespace A219703.P5235714644069821309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219704 (A374008 (n + 1)).toNat

end

end A219703.P5235714644069821309

/-!
# A219704: T(n,k)=Number of nXk arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nXk array.

The programs for A219704, there is no canonical definition to state claims against.
-/

/-! ## A219704.P3234134879744840158

`A270393(A219502(n+1))%19`
-/

namespace A219704.P3234134879744840158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A270393 (A219502 (n + 1)).toNat) 19

end

end A219704.P3234134879744840158

/-! ## A219704.P17395793536668258888

`A003056(A171597(A219816(n+1)))`
-/

namespace A219704.P17395793536668258888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A171597 (A219816 (n + 1)).toNat).toNat

end

end A219704.P17395793536668258888

/-! ## A219704.P7165656707908823254

`A087739(A174126(n)+A005145(n+1))`
-/

namespace A219704.P7165656707908823254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087739 (A174126 n + A005145 (n + 1)).toNat

end

end A219704.P7165656707908823254

/-! ## A219704.P16029028941987176907

`A117707(A219816(n+1)+A028930(n))`
-/

namespace A219704.P16029028941987176907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A219816 (n + 1) + A028930 n).toNat

end

end A219704.P16029028941987176907

/-!
# A219706: Total number of nonrecurrent elements in all functions f:{1,2,...,n}->{1,2,...,n}.

The programs for A219706, there is no canonical definition to state claims against.
-/

/-! ## A219706.P12299358885279425732

`n*A185391(abs(1-n))`
-/

namespace A219706.P12299358885279425732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A185391 |1 - (n : ℤ)|.toNat

end

end A219706.P12299358885279425732

/-! ## A219706.P4640832412647561710

`(n+1)*n^n-A063170(n)`
-/

namespace A219706.P4640832412647561710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) * n ^ n : ℤ) - A063170 n

end

end A219706.P4640832412647561710

/-! ## A219706.P4083626304259969113

`A225723(A000124(n))+A007778(n)-A089901(n)`
-/

namespace A219706.P4083626304259969113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225723 (A000124 n).toNat + (A007778 n - A089901 n)

end

end A219706.P4083626304259969113

/-! ## A219706.P16589717632318400652

`A225723(A000124(n))-(A304866(n+1)+A190314(n))`
-/

namespace A219706.P16589717632318400652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225723 (A000124 n).toNat - (A304866 (n + 1) + A190314 n)

end

end A219706.P16589717632318400652

/-! ## A219706.P16186273156378460879

`A225723(A000124(n))-(A089901(n)-n*A000312(n))`
-/

namespace A219706.P16186273156378460879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225723 (A000124 n).toNat - (A089901 n - (n : ℤ) * A000312 n)

end

end A219706.P16186273156378460879

/-!
# A219707: Number of n X n arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 n X n array.

The programs for A219707, there is no canonical definition to state claims against.
-/

/-! ## A219707.P14088705222767331960

`A219714(∑[4*n]+1)`
-/

namespace A219707.P14088705222767331960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219707.P14088705222767331960

/-! ## A219707.P4529583463059359275

`record[A219714(Δ[A235355(n)])]`
-/

namespace A219707.P4529583463059359275
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219707.P4529583463059359275

/-!
# A219708: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 n X 2 array.

The programs for A219708, the canonical program `A219708.P13686159786125192522` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219708 has offset 1).

The definition of A219708 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219708.P13686159786125192522

`ogf((4-23x+71x^2-135x^3+173x^4-147x^5+79x^6-24x^7+3x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219708

/-- `ogf((4-23x+71x^2-135x^3+173x^4-147x^5+79x^6-24x^7+3x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P13686159786125192522.Spec : Prop :=
  ∀ n, P13686159786125192522.a n = A219708 (n + 1)

theorem P13686159786125192522.correct : P13686159786125192522.Spec := by
  intro n
  simp only [A219708, Nat.add_sub_cancel]

end A219708

/-! ## A219708.P17470880588335921929

`A219714(∑[2+n])`
-/

namespace A219708.P17470880588335921929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219708.P17470880588335921929

namespace A219708

/-- `A219714(∑[2+n])` -/
def P17470880588335921929.Spec : Prop :=
  ∀ n, P17470880588335921929.a n = A219708 (n + 1)

end A219708

/-! ## A219708.P5701585516232089796

`record[A219714(gcd(n, A321791(n)))]`
-/

namespace A219708.P5701585516232089796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (Int.gcd (n : ℤ) (A321791 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219708.P5701585516232089796

namespace A219708

/-- `record[A219714(gcd(n, A321791(n)))]` -/
def P5701585516232089796.Spec : Prop :=
  ∀ n, P5701585516232089796.a n = A219708 (n + 1)

end A219708

/-!
# A219709: Number of nX3 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 nX3 array.

The programs for A219709, there is no canonical definition to state claims against.
-/

/-! ## A219709.P5022690678650133725

`A219714(∑[n+3]+1)`
-/

namespace A219709.P5022690678650133725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219709.P5022690678650133725

/-! ## A219709.P12380659111253670317

`record[A219714(A198464(n+1))]`
-/

namespace A219709.P12380659111253670317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219709.P12380659111253670317

/-!
# A219710: Number of n X 4 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 n X 4 array.

The programs for A219710, there is no canonical definition to state claims against.
-/

/-! ## A219710.P8963849657105614832

`A219714(∑[n+4]+3)`
-/

namespace A219710.P8963849657105614832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A219710.P8963849657105614832

/-! ## A219710.P949099916350111256

`record[A219714(lt[4, A238709(n+4)])]`
-/

namespace A219710.P949099916350111256
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238709 (n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219710.P949099916350111256

/-!
# A219711: Number of n X 5 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 n X 5 array.

The programs for A219711, there is no canonical definition to state claims against.
-/

/-! ## A219711.P6895496100761441620

`A219714(Δ[A264443(n)])`
-/

namespace A219711.P6895496100761441620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (f1 (n + 1) - f1 n).toNat

end

end A219711.P6895496100761441620

/-!
# A219712: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 nX6 array.

The programs for A219712, there is no canonical definition to state claims against.
-/

/-! ## A219712.P4958643517280345930

`A219714(A052905(n+3))`
-/

namespace A219712.P4958643517280345930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (A052905 (n + 3)).toNat

end

end A219712.P4958643517280345930

/-!
# A219713: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 nX7 array.

The programs for A219713, there is no canonical definition to state claims against.
-/

/-! ## A219713.P4559853431243228923

`A219714(A055999(n+4))`
-/

namespace A219713.P4559853431243228923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (A055999 (n + 4)).toNat

end

end A219713.P4559853431243228923

/-!
# A219715: Number of 2 X n arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 2 X n array.

The programs for A219715, the canonical program `A219715.P3760420240208874759` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219715 has offset 1).

The definition of A219715 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219715.P3760420240208874759

`ogf((10-47x+117x^2-150x^3+98x^4-27x^5+16x^6-31x^7+30x^8-4x^9)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219715

/-- `ogf((10-47x+117x^2-150x^3+98x^4-27x^5+16x^6-31x^7+30x^8-4x^9)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P3760420240208874759.Spec : Prop :=
  ∀ n, P3760420240208874759.a n = A219715 (n + 1)

theorem P3760420240208874759.correct : P3760420240208874759.Spec := by
  intro n
  simp only [A219715, Nat.add_sub_cancel]

end A219715

/-! ## A219715.P12428311800999967049

`A219714(2+∑[n+1])`
-/

namespace A219715.P12428311800999967049
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219715.P12428311800999967049

namespace A219715

/-- `A219714(2+∑[n+1])` -/
def P12428311800999967049.Spec : Prop :=
  ∀ n, P12428311800999967049.a n = A219715 (n + 1)

end A219715

/-! ## A219715.P11195051633754006985

`record[gcd(A064044(n+1), A219714(n+3))]`
-/

namespace A219715.P11195051633754006985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A064044 (n + 1)) (A219714 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219715.P11195051633754006985

namespace A219715

/-- `record[gcd(A064044(n+1), A219714(n+3))]` -/
def P11195051633754006985.Spec : Prop :=
  ∀ n, (P11195051633754006985.a n : ℤ) = A219715 (n + 1)

end A219715

/-! ## A219715.P10184168611137361588

`record[A219714(n+3)/A136502(n)]`
-/

namespace A219715.P10184168611137361588
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219714 (n + 3) : ℚ) / (A136502 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219715.P10184168611137361588

namespace A219715

/-- `record[A219714(n+3)/A136502(n)]` -/
def P10184168611137361588.Spec : Prop :=
  ∀ n, P10184168611137361588.a n = (A219715 (n + 1) : ℚ)

end A219715

/-!
# A219716: Number of 3Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 3Xn array.

The programs for A219716, there is no canonical definition to state claims against.
-/

/-! ## A219716.P9123443436109660563

`A219714(∑[n+2]+4)`
-/

namespace A219716.P9123443436109660563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219716.P9123443436109660563

/-!
# A219717: Number of 4Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 4Xn array.

The programs for A219717, there is no canonical definition to state claims against.
-/

/-! ## A219717.P12271172777122288111

`A219714(A141214(n)+7)`
-/

namespace A219717.P12271172777122288111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (A141214 n + 7).toNat

end

end A219717.P12271172777122288111

/-!
# A219718: Number of 5Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 5Xn array.

The programs for A219718, there is no canonical definition to state claims against.
-/

/-! ## A219718.P15418178172495206245

`A219714(A167499(n+3))`
-/

namespace A219718.P15418178172495206245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (A167499 (n + 3)).toNat

end

end A219718.P15418178172495206245

/-!
# A219719: Number of 6Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 6Xn array.

The programs for A219719, there is no canonical definition to state claims against.
-/

/-! ## A219719.P3069043228994283503

`A219714(A056115(n)+21)`
-/

namespace A219719.P3069043228994283503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (A056115 n + 21).toNat

end

end A219719.P3069043228994283503

/-!
# A219720: Number of 7Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 7Xn array.

The programs for A219720, there is no canonical definition to state claims against.
-/

/-! ## A219720.P16194905542223754763

`A219714(A167487(n+5))`
-/

namespace A219720.P16194905542223754763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219714 (A167487 (n + 5)).toNat

end

end A219720.P16194905542223754763

/-!
# A219721: Expansion of (1+7*x+5*x^2+7*x^3+x^4)/(1-x-x^4+x^5).

The programs for A219721, the canonical program `A219721.P12756955811640166151` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219721 has offset 0).

The definition of A219721 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+7x+5x^2+7x^3+x^4)/(1-x-x^4+x^5))` (program `A219721.P12756955811640166151`, by `A219721.P12756955811640166151.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219721.P12756955811640166151

`ogf((1+7x+5x^2+7x^3+x^4)/(1-x-x^4+x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219721

/-- `ogf((1+7x+5x^2+7x^3+x^4)/(1-x-x^4+x^5))` -/
def P12756955811640166151.Spec : Prop :=
  ∀ n, P12756955811640166151.a n = A219721 n

theorem P12756955811640166151.correct : P12756955811640166151.Spec := by
  intro n
  simp only [A219721]

end A219721

/-! ## A219721.P16012062308345691021

`∑[floor(a(n-4))]` with `a(0)=1, a(1)=7, a(2)=5, a(3)=7, a(4)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A219721.P16012062308345691021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 7, 5, 7, 2] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219721.P16012062308345691021

namespace A219721

/-- `∑[floor(a(n-4))]` -/
def P16012062308345691021.Spec : Prop :=
  ∀ n, (P16012062308345691021.a n : ℤ) = A219721 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16012062308345691021.correct : P16012062308345691021.Spec := by
  sequence_tactic Tactics.keepers_merged [A219721] [A219721.P16012062308345691021.f1, A219721.P16012062308345691021.a, A219721.P12756955811640166151.a] []

end A219721

/-! ## A219721.P3893483532117469515

`∑[a(n-4)%8]` with `a(0)=1, a(1)=7, a(2)=5, a(3)=7, a(4)=2`
-/

namespace A219721.P3893483532117469515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 7, 5, 7, 2] fun n f1 =>
  f1 (n - 4) % 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219721.P3893483532117469515

namespace A219721

/-- `∑[a(n-4)%8]` -/
def P3893483532117469515.Spec : Prop :=
  ∀ n, (P3893483532117469515.a n : ℤ) = A219721 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3893483532117469515.correct : P3893483532117469515.Spec := by
  sequence_tactic Tactics.keepers_merged [A219721] [A219721.P3893483532117469515.f1, A219721.P3893483532117469515.a, A219721.P12756955811640166151.a] []

end A219721

/-! ## A219721.P10119203384265329808

`or(1, 7*n+3)-comp[4*round(n/3)+n]`
-/

namespace A219721.P10119203384265329808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * SequenceMachineLib.roundAway ((n : ℚ) / 3) + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (7 * n + 3) : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A219721.P10119203384265329808

namespace A219721

/-- `or(1, 7*n+3)-comp[4*round(n/3)+n]` -/
def P10119203384265329808.Spec : Prop :=
  ∀ n, P10119203384265329808.a n = A219721 n

end A219721

/-! ## A219721.P17965761575188170788

`∑[xor(1, A176895(n)+2)]-1`
-/

namespace A219721.P17965761575188170788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A176895 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A219721.P17965761575188170788

namespace A219721

/-- `∑[xor(1, A176895(n)+2)]-1` -/
def P17965761575188170788.Spec : Prop :=
  ∀ n, P17965761575188170788.a n = A219721 n

end A219721

/-! ## A219721.P8623292157351781466

`∑[dr(∑[A147993(n+1)])]+n`
-/

namespace A219721.P8623292157351781466
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147993 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A219721.P8623292157351781466

namespace A219721

/-- `∑[dr(∑[A147993(n+1)])]+n` -/
def P8623292157351781466.Spec : Prop :=
  ∀ n, (P8623292157351781466.a n : ℤ) = A219721 n

end A219721

/-! ## A219721.P14975022182030577780

`A180713(n)+A056991(n+1)`
-/

namespace A219721.P14975022182030577780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180713 n + A056991 (n + 1)

end

end A219721.P14975022182030577780

namespace A219721

/-- `A180713(n)+A056991(n+1)` -/
def P14975022182030577780.Spec : Prop :=
  ∀ n, P14975022182030577780.a n = A219721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14975022182030577780.correct : P14975022182030577780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219721] [A219721.P14975022182030577780.a, A219721.P12756955811640166151.a] [A056991, A056991.P605884896957428022.a, A180713, A180713.P7632895049826476937.a, A131743, A131743.P15251528054321007648.a]

end A219721

/-! ## A219721.P14020846102175150088

`A271324(n)+A047452(n+1)`
-/

namespace A219721.P14020846102175150088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271324 n + A047452 (n + 1)

end

end A219721.P14020846102175150088

namespace A219721

/-- `A271324(n)+A047452(n+1)` -/
def P14020846102175150088.Spec : Prop :=
  ∀ n, P14020846102175150088.a n = A219721 n

end A219721

/-! ## A219721.P7906511520761184867

`A113803(n+1)-A047362(n+1)`
-/

namespace A219721.P7906511520761184867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113803 (n + 1) - A047362 (n + 1)

end

end A219721.P7906511520761184867

namespace A219721

/-- `A113803(n+1)-A047362(n+1)` -/
def P7906511520761184867.Spec : Prop :=
  ∀ n, P7906511520761184867.a n = A219721 n

end A219721

/-! ## A219721.P9468748732561259375

`A306771(n+1)-A379211(n+1)`
-/

namespace A219721.P9468748732561259375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306771 (n + 1) - A379211 (n + 1)

end

end A219721.P9468748732561259375

namespace A219721

/-- `A306771(n+1)-A379211(n+1)` -/
def P9468748732561259375.Spec : Prop :=
  ∀ n, P9468748732561259375.a n = A219721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9468748732561259375.correct : P9468748732561259375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219721] [A219721.P9468748732561259375.a, A219721.P12756955811640166151.a] [A306771, A306771.P35156319757117047.a, A379211, A379211.P5538660320542451109.a]

end A219721

/-! ## A219721.P10987183020785811573

`2*A047276(n+1)-A047307(n+1)`
-/

namespace A219721.P10987183020785811573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A047276 (n + 1) - A047307 (n + 1)

end

end A219721.P10987183020785811573

namespace A219721

/-- `2*A047276(n+1)-A047307(n+1)` -/
def P10987183020785811573.Spec : Prop :=
  ∀ n, P10987183020785811573.a n = A219721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10987183020785811573.correct : P10987183020785811573.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219721] [A219721.P10987183020785811573.a, A219721.P12756955811640166151.a] [A047276, A047276.P16660168488954150378.a, A047307, A047307.P8705197779479072649.a]

end A219721

/-! ## A219721.P5626577285475751732

`7*n+4-A047362(A109613(n)+1)`
-/

namespace A219721.P5626577285475751732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n + 4 : ℤ) - A047362 (A109613 n + 1).toNat

end

end A219721.P5626577285475751732

namespace A219721

/-- `7*n+4-A047362(A109613(n)+1)` -/
def P5626577285475751732.Spec : Prop :=
  ∀ n, P5626577285475751732.a n = A219721 n

end A219721

/-! ## A219721.P8494578826726668198

`A008585(n-A002265(n))+A007310(n+1)`
-/

namespace A219721.P8494578826726668198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 ((n : ℤ) - A002265 n).toNat + A007310 (n + 1)

end

end A219721.P8494578826726668198

namespace A219721

/-- `A008585(n-A002265(n))+A007310(n+1)` -/
def P8494578826726668198.Spec : Prop :=
  ∀ n, P8494578826726668198.a n = A219721 n

end A219721

/-! ## A219721.P6610548986672964571

`A047322(n+1)+A047336(n+1)+A000035(n)`
-/

namespace A219721.P6610548986672964571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047322 (n + 1) + (A047336 (n + 1) + A000035 n)

end

end A219721.P6610548986672964571

namespace A219721

/-- `A047322(n+1)+A047336(n+1)+A000035(n)` -/
def P6610548986672964571.Spec : Prop :=
  ∀ n, P6610548986672964571.a n = A219721 n

end A219721

/-! ## A219721.P15833408990080839019

`A032766(n+1)+A151972(n+2)-1`
-/

namespace A219721.P15833408990080839019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (n + 1) + (A151972 (n + 2) - 1)

end

end A219721.P15833408990080839019

namespace A219721

/-- `A032766(n+1)+A151972(n+2)-1` -/
def P15833408990080839019.Spec : Prop :=
  ∀ n, P15833408990080839019.a n = A219721 n

end A219721

/-! ## A219721.P381185529937222738

`A047336(comp[3*n+1]+1)`
-/

namespace A219721.P381185529937222738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047336 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A219721.P381185529937222738

namespace A219721

/-- `A047336(comp[3*n+1]+1)` -/
def P381185529937222738.Spec : Prop :=
  ∀ n, P381185529937222738.a n = A219721 n

end A219721

/-! ## A219721.P9936753335298680672

`A047382(comp[3*n+1]+1)+1`
-/

namespace A219721.P9936753335298680672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047382 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1) + 1

end

end A219721.P9936753335298680672

namespace A219721

/-- `A047382(comp[3*n+1]+1)+1` -/
def P9936753335298680672.Spec : Prop :=
  ∀ n, P9936753335298680672.a n = A219721 n

end A219721

/-! ## A219721.P14586485144769294875

`A271324(n)+A047409(2*(n+1))`
-/

namespace A219721.P14586485144769294875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271324 n + A047409 (2 * (n + 1))

end

end A219721.P14586485144769294875

namespace A219721

/-- `A271324(n)+A047409(2*(n+1))` -/
def P14586485144769294875.Spec : Prop :=
  ∀ n, P14586485144769294875.a n = A219721 n

end A219721

/-! ## A219721.P12720873342758721487

`A047312(2*(n+1))+A047274(n+2)-A047312(n+2)`
-/

namespace A219721.P12720873342758721487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047312 (2 * (n + 1)) + (A047274 (n + 2) - A047312 (n + 2))

end

end A219721.P12720873342758721487

namespace A219721

/-- `A047312(2*(n+1))+A047274(n+2)-A047312(n+2)` -/
def P12720873342758721487.Spec : Prop :=
  ∀ n, P12720873342758721487.a n = A219721 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12720873342758721487.correct : P12720873342758721487.Spec := by
  sequence_tactic Tactics.window7_closers_references [A219721] [A219721.P12720873342758721487.a, A219721.P12756955811640166151.a] [A047274, A047274.P7752692210425031981.a, A047312, A047312.P2553062006577992457.a]

end A219721

/-! ## A219721.P16478802176521877553

`A235700(2*(n+1))+A110657(2*n)-A110657(n+1)`
-/

namespace A219721.P16478802176521877553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235700 (2 * (n + 1)) + (A110657 (2 * n) - A110657 (n + 1))

end

end A219721.P16478802176521877553

namespace A219721

/-- `A235700(2*(n+1))+A110657(2*n)-A110657(n+1)` -/
def P16478802176521877553.Spec : Prop :=
  ∀ n, P16478802176521877553.a n = A219721 n

end A219721

/-!
# A219722: Primes expressible as x^3 + 2*y^3 (x, y > 0) in two ways.

The programs for A219722, there is no canonical definition to state claims against.
-/

/-! ## A219722.P10660082839980471968

`p?[A219725(n+1)]`
-/

namespace A219722.P10660082839980471968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219725 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A219722.P10660082839980471968

/-!
# A219726: Integers of the form x^3 + 2y^3 (x, y > 0).

The programs for A219726, there is no canonical definition to state claims against.
-/

/-! ## A219726.P4081845553529098946

`lt[A025469(n), A025456(n)]`
-/

namespace A219726.P4081845553529098946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025469 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025456 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A219726.P4081845553529098946

/-! ## A219726.P6539152956983808131

`eq[1, gcd(A051344(n), A235319(n+1))]`
-/

namespace A219726.P6539152956983808131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051344 n) (A235319 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A219726.P6539152956983808131

/-! ## A219726.P4645050591762033306

`eq[1, A228826(3^A051344(n))]`
-/

namespace A219726.P4645050591762033306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228826 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A051344 n : ℤ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A219726.P4645050591762033306

/-! ## A219726.P3920208697047654865

`lt[A103840((2-A051344(n))^6+1), 1]`
-/

namespace A219726.P3920208697047654865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103840 ((2 - A051344 n) ^ 6 + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A219726.P3920208697047654865

/-! ## A219726.P16176120045995641441

`eq[A025456(n), A330098(n+1)]`
-/

namespace A219726.P16176120045995641441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025456 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330098 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A219726.P16176120045995641441

/-!
# A219728: Squares of the form x^3 + 2*y^3, with x, y > 0.

The programs for A219728, there is no canonical definition to state claims against.
-/

/-! ## A219728.P11624307623020189512

`∩[A219726(n+1), n²]`
-/

namespace A219728.P11624307623020189512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219726 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A219728.P11624307623020189512

/-!
# A219729: Sum_{x <= n} largest divisor of x that is <= sqrt(x).

The programs for A219729, there is no canonical definition to state claims against.
-/

/-! ## A219729.P9683392714412468436

`∑[A033676(1+n)]`
-/

namespace A219729.P9683392714412468436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P9683392714412468436

/-! ## A219729.P16030718083336452976

`∑[A162348(Δ[n²])]`
-/

namespace A219729.P16030718083336452976
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162348 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P16030718083336452976

/-! ## A219729.P4781840477612196988

`∑[(1+n)/A033677(n+1)]`
-/

namespace A219729.P4781840477612196988
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A033677 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P4781840477612196988

/-! ## A219729.P5214311493565065856

`A033676(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A219729.P5214311493565065856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A033676 (n + 1) + a (n - 1)

end

end A219729.P5214311493565065856

/-! ## A219729.P14786130663864797731

`∑[(n+1)/A162348(2*(n+1))]`
-/

namespace A219729.P14786130663864797731
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A162348 (2 * (n + 1)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P14786130663864797731

/-! ## A219729.P17632439300926388171

`∑[gcd(n+1, A162348(2*n+1))]`
-/

namespace A219729.P17632439300926388171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A162348 (2 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P17632439300926388171

/-! ## A219729.P6708192451705532517

`A219730(n+1)-A161416(n+1)`
-/

namespace A219729.P6708192451705532517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219730 (n + 1) - A161416 (n + 1)

end

end A219729.P6708192451705532517

/-! ## A219729.P7451975899723748932

`∑[A033677(n+1)-A056737(n+1)]`
-/

namespace A219729.P7451975899723748932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (n + 1) - A056737 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P7451975899723748932

/-! ## A219729.P285216947520541915

`∑[A063655(n+1)-A033677(n+1)]`
-/

namespace A219729.P285216947520541915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063655 (n + 1) - A033677 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P285216947520541915

/-! ## A219729.P16599020874215466397

`∑[A207375(∑[A169695(n)])]`
-/

namespace A219729.P16599020874215466397
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169695 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207375 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P16599020874215466397

/-! ## A219729.P6040807037264418020

`∑[A161906(A094820(n+1))]`
-/

namespace A219729.P6040807037264418020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161906 (A094820 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P6040807037264418020

/-! ## A219729.P7135459277788846968

`∑[A161906(∑[A038548(n+1)])]`
-/

namespace A219729.P7135459277788846968
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161906 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P7135459277788846968

/-! ## A219729.P12875234679271813912

`∑[A161906(A091627(n+1)+1)]`
-/

namespace A219729.P12875234679271813912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161906 (A091627 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P12875234679271813912

/-! ## A219729.P9041972693259265668

`∑[A161906(A211275(2*(n+1)))]`
-/

namespace A219729.P9041972693259265668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161906 (A211275 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P9041972693259265668

/-! ## A219729.P9878955603084579838

`∑[A161906(A161842(n+1)/2)]`
-/

namespace A219729.P9878955603084579838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161906 (SequenceMachineLib.roundAway ((A161842 (n + 1) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P9878955603084579838

/-! ## A219729.P9878191033404596613

`∑[A002034(A072499(n+1))]`
-/

namespace A219729.P9878191033404596613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A072499 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219729.P9878191033404596613

/-!
# A219730: Sum_{x <= n} smallest divisor of x that is >= sqrt(x).

The programs for A219730, there is no canonical definition to state claims against.
-/

/-! ## A219730.P6749595898547185928

`∑[A033677(1+n)]`
-/

namespace A219730.P6749595898547185928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P6749595898547185928

/-! ## A219730.P2681659847580488837

`∑[A162348(2*(1+n))]`
-/

namespace A219730.P2681659847580488837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162348 (2 * (1 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P2681659847580488837

/-! ## A219730.P2291912988753756531

`∑[A248835(1+n)-(n+1)]`
-/

namespace A219730.P2291912988753756531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248835 (1 + n) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P2291912988753756531

/-! ## A219730.P16183066499695513149

`∑[1-A398341(n+1)+n]`
-/

namespace A219730.P16183066499695513149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A398341 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P16183066499695513149

/-! ## A219730.P3858673885676889272

`∑[(1+n)/A033676(1+n)]`
-/

namespace A219730.P3858673885676889272
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A033676 (1 + n) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P3858673885676889272

/-! ## A219730.P8959781252711316854

`∑[(n+1)/A162348(Δ[n²])]`
-/

namespace A219730.P8959781252711316854
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A162348 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P8959781252711316854

/-! ## A219730.P12541189360688847235

`∑[sqrt(A139717(n+1)+n+1)]`
-/

namespace A219730.P12541189360688847235
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A139717 (n + 1) + (n + 1 : ℤ) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P12541189360688847235

/-! ## A219730.P8749289899394574708

`A219729(n+1)+A161416(n+1)`
-/

namespace A219730.P8749289899394574708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219729 (n + 1) + A161416 (n + 1)

end

end A219730.P8749289899394574708

/-! ## A219730.P7262118958117080674

`∑[A056737(n+1)+A033676(n+1)]`
-/

namespace A219730.P7262118958117080674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056737 (n + 1) + A033676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P7262118958117080674

/-! ## A219730.P13775056619254372911

`a(n-1)+A033677(n+1)%A000040(n+1)` with `a(0)=1`
-/

namespace A219730.P13775056619254372911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (A033677 (n + 1)) (A000040 (n + 1))

end

end A219730.P13775056619254372911

/-! ## A219730.P9141444555556796907

`∑[A207375(∑[A275437(n)])]`
-/

namespace A219730.P9141444555556796907
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275437 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207375 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P9141444555556796907

/-! ## A219730.P6048879815998368089

`∑[A207375(∑[A169695(n+1)])]`
-/

namespace A219730.P6048879815998368089
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169695 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207375 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P6048879815998368089

/-! ## A219730.P780599425134900415

`∑[A207375(∑[A049240(n+1)+1])]`
-/

namespace A219730.P780599425134900415
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049240 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207375 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P780599425134900415

/-! ## A219730.P5497657826216790290

`∑[A210959(∑[∏{e}[n+1, #+1]])]`
-/

namespace A219730.P5497657826216790290
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210959 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P5497657826216790290

/-! ## A219730.P16467825762710306636

`∑[A210959(∑[A000005(n+1)])]`
-/

namespace A219730.P16467825762710306636
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210959 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P16467825762710306636

/-! ## A219730.P3403628778917466295

`∑[A234575(A033676(n+1)+∑[n])]`
-/

namespace A219730.P3403628778917466295
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234575 (A033676 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219730.P3403628778917466295

/-!
# A219732: a(n) = (Product_{i=1..n-1} (2^i + 1)) modulo (2^n - 1).

The programs for A219732, there is no canonical definition to state claims against.
-/

/-! ## A219732.P10454784287504193509

`∏[or(1, 2^n)]%∑[2^n]`
-/

namespace A219732.P10454784287504193509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 ^ n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) % (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A219732.P10454784287504193509

/-! ## A219732.P9782416841894656624

`∏[2*floor(2^(n-1))+1]%∑[A131577(n+1)]`
-/

namespace A219732.P9782416841894656624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∏ j ∈ Finset.range (n + 1), f1 j) (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A219732.P9782416841894656624

/-! ## A219732.P14651353696389759555

`∏[A083318(n)]%A126646(n)`
-/

namespace A219732.P14651353696389759555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∏ j ∈ Finset.range (n + 1), f1 j) (A126646 n)

end

end A219732.P14651353696389759555

/-! ## A219732.P644007993581776121

`A028362(n+1)%A126646(n)`
-/

namespace A219732.P644007993581776121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028362 (n + 1)) (A126646 n)

end

end A219732.P644007993581776121

/-! ## A219732.P7481743772522536652

`∏[A127904(n+1)]%A000225(n+1)`
-/

namespace A219732.P7481743772522536652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∏ j ∈ Finset.range (n + 1), f1 j) (A000225 (n + 1))

end

end A219732.P7481743772522536652

/-!
# A219735: a(n) = (a(n-2) * a(n-1))^2, with a(0) = 1 and a(1) = 2.

The programs for A219735, the canonical program `A219735.P13110841733102147319` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219735 has offset 0).

The definition of A219735 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(a(n-2)*a(n-1))²` (program `A219735.P13110841733102147319`, by `A219735.P13110841733102147319.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219735.P17437023747871234223

`(a(n-1)*a(n-2))²` with `a(0)=1, a(1)=2`
-/

namespace A219735.P17437023747871234223
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  (a (n - 1) * a (n - 2)) ^ 2

end

end A219735.P17437023747871234223

namespace A219735

/-- `(a(n-1)*a(n-2))²` -/
def P17437023747871234223.Spec : Prop :=
  ∀ n, (P17437023747871234223.a n : ℤ) = A219735 n

end A219735

/-! ## A219735.P13110841733102147319

`(a(n-2)*a(n-1))²` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219735

/-- `(a(n-2)*a(n-1))²` -/
def P13110841733102147319.Spec : Prop :=
  ∀ n, (P13110841733102147319.a n : ℤ) = A219735 n

theorem P13110841733102147319.correct : P13110841733102147319.Spec := by
  intro n
  simp only [A219735]

end A219735

/-! ## A219735.P3682669933748058939

`(a(n-1)*a(n-2))^(4/2)` with `a(0)=1, a(1)=2`
-/

namespace A219735.P3682669933748058939
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 2] fun n a =>
  (a (n - 1) * a (n - 2)) ^ ((4 : ℚ) / 2 : ℝ)

end

end A219735.P3682669933748058939

namespace A219735

/-- `(a(n-1)*a(n-2))^(4/2)` -/
def P3682669933748058939.Spec : Prop :=
  ∀ n, P3682669933748058939.a n = (A219735 n : ℝ)

end A219735

/-! ## A219735.P2406803948530039945

`a(n-1)²/(1/a(n-2))²` with `a(0)=1, a(1)=2`
-/

namespace A219735.P2406803948530039945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) ^ 2 / (1 / a (n - 2)) ^ 2

end

end A219735.P2406803948530039945

namespace A219735

/-- `a(n-1)²/(1/a(n-2))²` -/
def P2406803948530039945.Spec : Prop :=
  ∀ n, P2406803948530039945.a n = (A219735 n : ℚ)

end A219735

/-!
# A219736: The number of 2 X 2 matrices with all eigenvalues real and whose entries are integers with absolute value at most n.

The programs for A219736, there is no canonical definition to state claims against.
-/

/-! ## A219736.P15735926696572626337

`(2*(n+1)+1)^4-A207259(n+1)`
-/

namespace A219736.P15735926696572626337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) + 1) ^ 4 : ℤ) - A207259 (n + 1)

end

end A219736.P15735926696572626337

/-!
# A219737: Unmatched value maps: number of n X 4 binary arrays indicating the locations of corresponding elements not equal to any horizontal, vertical or antidiagonal neighbor in a random 0..1 n X 4 array.

The programs for A219737, the canonical program `A219737.P826874722705140428` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219737 has offset 1).

The definition of A219737 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219737.P826874722705140428

`ogf((7+21x+28x^2+13x^3-3x^4-4x^5+x^6+2x^7-x^8)/(1-x-10x^2-15x^3-4x^4+6x^5+x^6-3x^7+x^8))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219737

/-- `ogf((7+21x+28x^2+13x^3-3x^4-4x^5+x^6+2x^7-x^8)/(1-x-10x^2-15x^3-4x^4+6x^5+x^6-3x^7+x^8))` -/
def P826874722705140428.Spec : Prop :=
  ∀ n, P826874722705140428.a n = A219737 (n + 1)

theorem P826874722705140428.correct : P826874722705140428.Spec := by
  intro n
  simp only [A219737, Nat.add_sub_cancel]

end A219737

/-! ## A219737.P6897215944389094100

`A219741(A141214(n)+7)`
-/

namespace A219737.P6897215944389094100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219741 (A141214 n + 7).toNat

end

end A219737.P6897215944389094100

namespace A219737

/-- `A219741(A141214(n)+7)` -/
def P6897215944389094100.Spec : Prop :=
  ∀ n, P6897215944389094100.a n = A219737 (n + 1)

end A219737

/-! ## A219737.P17718519212386669698

`A219741(A141214(n+1))`
-/

namespace A219737.P17718519212386669698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219741 (A141214 (n + 1)).toNat

end

end A219737.P17718519212386669698

namespace A219737

/-- `A219741(A141214(n+1))` -/
def P17718519212386669698.Spec : Prop :=
  ∀ n, P17718519212386669698.a n = A219737 (n + 1)

end A219737

/-!
# A219738: Unmatched value maps: number of nX5 binary arrays indicating the locations of corresponding elements not equal to any horizontal, vertical or antidiagonal neighbor in a random 0..1 nX5 array.

The programs for A219738, there is no canonical definition to state claims against.
-/

/-! ## A219738.P1782436271210812607

`A219741(A167499(n+3))`
-/

namespace A219738.P1782436271210812607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219741 (A167499 (n + 3)).toNat

end

end A219738.P1782436271210812607

/-! ## A219738.P6429639435450412555

`A219741(A374005(n+1))`
-/

namespace A219738.P6429639435450412555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219741 (A374005 (n + 1)).toNat

end

end A219738.P6429639435450412555

/-!
# A219739: Unmatched value maps: number of nX6 binary arrays indicating the locations of corresponding elements not equal to any horizontal, vertical or antidiagonal neighbor in a random 0..1 nX6 array.

The programs for A219739, there is no canonical definition to state claims against.
-/

/-! ## A219739.P10468431279016304053

`A226444(A167487(n+8))`
-/

namespace A219739.P10468431279016304053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226444 (A167487 (n + 8)).toNat

end

end A219739.P10468431279016304053

/-! ## A219739.P1523015448626584558

`A219741(Δ[A264443(n)]+10)`
-/

namespace A219739.P1523015448626584558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219741 (f1 (n + 1) - f1 n + 10).toNat

end

end A219739.P1523015448626584558

/-! ## A219739.P17878813742936628316

`A219741(A374007(n+1))`
-/

namespace A219739.P17878813742936628316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219741 (A374007 (n + 1)).toNat

end

end A219739.P17878813742936628316

/-!
# A219740: Unmatched value maps: number of nX7 binary arrays indicating the locations of corresponding elements not equal to any horizontal, vertical or antidiagonal neighbor in a random 0..1 nX7 array.

The programs for A219740, there is no canonical definition to state claims against.
-/

/-! ## A219740.P97699447477208076

`A219741(A167487(n+5))`
-/

namespace A219740.P97699447477208076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219741 (A167487 (n + 5)).toNat

end

end A219740.P97699447477208076

/-! ## A219740.P7916782317192904693

`A219741(A374008(n+1))`
-/

namespace A219740.P7916782317192904693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219741 (A374008 (n + 1)).toNat

end

end A219740.P7916782317192904693

/-!
# A219741: T(n,k) = Unmatched value maps: number of nXk binary arrays indicating the locations of corresponding elements not equal to any horizontal, vertical or antidiagonal neighbor in a random 0..1 nXk array.

The programs for A219741, there is no canonical definition to state claims against.
-/

/-! ## A219741.P15141545787345678181

`A183322(n+1)+A016341(A168551(n))`
-/

namespace A219741.P15141545787345678181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183322 (n + 1) + A016341 (A168551 n).toNat

end

end A219741.P15141545787345678181

/-! ## A219741.P14460315810920256097

`A295918(n+1)-A121373(A340432(n))`
-/

namespace A219741.P14460315810920256097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295918 (n + 1) - A121373 (A340432 n).toNat

end

end A219741.P14460315810920256097

/-! ## A219741.P1731434780711780256

`A089934(n+1)-A000593(A338029(n+1))`
-/

namespace A219741.P1731434780711780256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089934 (n + 1) - A000593 (A338029 (n + 1)).toNat

end

end A219741.P1731434780711780256

/-! ## A219741.P4417479774946832221

`A295918(n+1)-A121373(A338029(n+1))`
-/

namespace A219741.P4417479774946832221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295918 (n + 1) - A121373 (A338029 (n + 1)).toNat

end

end A219741.P4417479774946832221

/-!
# A219742: Bernoulli denominators with 8 divisors in increasing order (without repetitions).

The programs for A219742, there is no canonical definition to state claims against.
-/

/-! ## A219742.P16758448048608041612

`6*A092307(n+1)`
-/

namespace A219742.P16758448048608041612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A092307 (n + 1)

end

end A219742.P16758448048608041612

/-! ## A219742.P3643509423140981013

`∩[A090801(n+1), A091191(n+1)]`
-/

namespace A219742.P3643509423140981013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091191 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P3643509423140981013

/-! ## A219742.P8678865009326619279

`∩[A090801(n+1), A109131(n+1)]`
-/

namespace A219742.P8678865009326619279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109131 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P8678865009326619279

/-! ## A219742.P11011480356951609233

`∩[A090801(n+1), A111592(n+1)]`
-/

namespace A219742.P11011480356951609233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111592 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P11011480356951609233

/-! ## A219742.P6692374439821656418

`∩[A090801(n+1), A125640(n+1)]`
-/

namespace A219742.P6692374439821656418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125640 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P6692374439821656418

/-! ## A219742.P444536882605851893

`∩[A090801(n+1), A138636(n+1)]`
-/

namespace A219742.P444536882605851893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138636 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P444536882605851893

/-! ## A219742.P9670289318537900583

`∩[A090801(n+1), A141545(n+1)]`
-/

namespace A219742.P9670289318537900583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141545 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P9670289318537900583

/-! ## A219742.P12724154093306079545

`∩[A090801(n+1), A160352(n+1)]`
-/

namespace A219742.P12724154093306079545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160352 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P12724154093306079545

/-! ## A219742.P14227544000277399767

`∩[A090801(n+1), A249242(n+1)]`
-/

namespace A219742.P14227544000277399767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249242 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P14227544000277399767

/-! ## A219742.P13241137561945345976

`∩[A090801(n+1), A275082(n+1)]`
-/

namespace A219742.P13241137561945345976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P13241137561945345976

/-! ## A219742.P5114452403463316799

`∩[A090801(n+1), A302574(n+1)]`
-/

namespace A219742.P5114452403463316799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302574 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P5114452403463316799

/-! ## A219742.P6515426776749904815

`∩[A090801(n+1), A328328(n+1)]`
-/

namespace A219742.P6515426776749904815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P6515426776749904815

/-! ## A219742.P13197661716427741700

`∩[A090801(n+1), A334972(n+1)]`
-/

namespace A219742.P13197661716427741700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334972 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P13197661716427741700

/-! ## A219742.P12626930727838926334

`∩[A090801(n+1), A334974(n+1)]`
-/

namespace A219742.P12626930727838926334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P12626930727838926334

/-! ## A219742.P15574701205001456888

`∩[A090801(n+1), A357696(n+1)]`
-/

namespace A219742.P15574701205001456888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P15574701205001456888

/-! ## A219742.P11848453143529002464

`∩[A090801(n+1), A372299(n+1)]`
-/

namespace A219742.P11848453143529002464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372299 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P11848453143529002464

/-! ## A219742.P4427110524922344042

`∩[A090801(n+1), A387712(n+1)]`
-/

namespace A219742.P4427110524922344042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387712 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P4427110524922344042

/-! ## A219742.P523844222830210418

`∩[A075819(n+1), A090801(n+1)]`
-/

namespace A219742.P523844222830210418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075819 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219742.P523844222830210418

/-! ## A219742.P4804624424185154630

`filter[A090801(n+1), A354926(#)]`
-/

namespace A219742.P4804624424185154630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j).toNat = 1) n)

end

end A219742.P4804624424185154630

/-!
# A219743: Numbers for which the number of distinct base 10 digits is 8.

The programs for A219743, there is no canonical definition to state claims against.
-/

/-! ## A219743.P9563371221542879149

`floor(A116670(2*n+1)/10)`
-/

namespace A219743.P9563371221542879149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A116670 (2 * n + 1) : ℚ) / 10⌋

end

end A219743.P9563371221542879149

/-!
# A219747: Number of cubic plane graphs with 2n nodes, minimal face size 3 and maximal face size 6.

The programs for A219747, there is no canonical definition to state claims against.
-/

/-! ## A219747.P14518505649348677005

`A325415(A000045(n+2)-A362464(n+1))`
-/

namespace A219747.P14518505649348677005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325415 (A000045 (n + 2) - A362464 (n + 1)).toNat

end

end A219747.P14518505649348677005

/-!
# A219748: Number of cubic plane graphs with 2n nodes, minimal face size 4 and maximal face size 6.

The programs for A219748, there is no canonical definition to state claims against.
-/

/-! ## A219748.P6143301937158041324

`A121902(A208147(n+1))`
-/

namespace A219748.P6143301937158041324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121902 (A208147 (n + 1)).toNat

end

end A219748.P6143301937158041324

/-! ## A219748.P12921219124523547390

`floor(record[A358298(A108617(n))/4])`
-/

namespace A219748.P12921219124523547390
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A358298 (A108617 n).toNat : ℚ) / 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌋

end

end A219748.P12921219124523547390

/-! ## A219748.P2131895991134148851

`ceil(∑[A261358(A003242(n))]/2)-1`
-/

namespace A219748.P2131895991134148851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261358 (A003242 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2⌉ - 1

end

end A219748.P2131895991134148851

/-! ## A219748.P454031639753080082

`A056556(A046993(n+2)-A046983(n))`
-/

namespace A219748.P454031639753080082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056556 (A046993 (n + 2) - A046983 n).toNat

end

end A219748.P454031639753080082

/-! ## A219748.P6595224383152676106

`A007147(n+1)-A183018(A024563(n+1))`
-/

namespace A219748.P6595224383152676106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007147 (n + 1) - A183018 (A024563 (n + 1)).toNat

end

end A219748.P6595224383152676106

/-!
# A219751: Expansion of x^4*(2-3*x-x^2)/((1+x)*(1-2*x)^2).

The programs for A219751, the canonical program `A219751.P17769990712458853301` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219751 has offset 0).

The definition of A219751 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2x^4-3x^5-x^6)/(1-3x+4x^3))` (program `A219751.P17769990712458853301`, by `A219751.P17769990712458853301.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219751.P17769990712458853301

`ogf((2x^4-3x^5-x^6)/(1-3x+4x^3))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219751

/-- `ogf((2x^4-3x^5-x^6)/(1-3x+4x^3))` -/
def P17769990712458853301.Spec : Prop :=
  ∀ n, P17769990712458853301.a n = A219751 n

theorem P17769990712458853301.correct : P17769990712458853301.Spec := by
  intro n
  simp only [A219751]

end A219751

/-! ## A219751.P16252458456241535779

`A219755(n)+A219754(n)`
-/

namespace A219751.P16252458456241535779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219755 n + A219754 n

end

end A219751.P16252458456241535779

namespace A219751

/-- `A219755(n)+A219754(n)` -/
def P16252458456241535779.Spec : Prop :=
  ∀ n, P16252458456241535779.a n = A219751 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16252458456241535779.correct : P16252458456241535779.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219751, Nat.add_sub_cancel, A219751.P16252458456241535779.a, A219751.P17769990712458853301.a, A219754, A219754.P6150118574902133990.a, A219755, A219755.P810050337168283635.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 11 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 0, 0, 0, 2, -3, -1] [1, -3, 0, 4] [1, -2, -3, 4, 4] [1, -5, 3, 17, -16, -24, 16, 16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 0, 0, 0, 1, 0, -3, -1] [1, -2, -3, 4, 4] [1, -3, 0, 4] [1, -5, 3, 17, -16, -24, 16, 16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 0, 0, 0, 1, -1, -1] [1, -2, -3, 4, 4] [1, -3, 0, 4] [1, -5, 3, 17, -16, -24, 16, 16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219751

/-! ## A219751.P8204189158505001494

`A219755(n)+A280399(round(sqrt((1-n)²+1)))/2`
-/

namespace A219751.P8204189158505001494
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219755 n : ℚ) + (A280399 (SequenceMachineLib.roundAway (Real.sqrt ((1 - (n : ℤ)) ^ 2 + 1 : ℝ))).toNat : ℚ) / 2

end

end A219751.P8204189158505001494

namespace A219751

/-- `A219755(n)+A280399(round(sqrt((1-n)²+1)))/2` -/
def P8204189158505001494.Spec : Prop :=
  ∀ n, P8204189158505001494.a n = (A219751 n : ℚ)

end A219751

/-! ## A219751.P15372523282379273392

`A219755(n)+ceil(A280399(n+1-2%(n+1))/2)`
-/

namespace A219751.P15372523282379273392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219755 n + ⌈(A280399 (n + 1 - 2 % (n + 1)) : ℚ) / 2⌉

end

end A219751.P15372523282379273392

namespace A219751

/-- `A219755(n)+ceil(A280399(n+1-2%(n+1))/2)` -/
def P15372523282379273392.Spec : Prop :=
  ∀ n, P15372523282379273392.a n = A219751 n

end A219751

/-! ## A219751.P16723430669256762622

`A219755(n)+ceil(A280399(A004275(n)+1-n)/2)`
-/

namespace A219751.P16723430669256762622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219755 n + ⌈(A280399 (A004275 n + (1 - (n : ℤ))).toNat : ℚ) / 2⌉

end

end A219751.P16723430669256762622

namespace A219751

/-- `A219755(n)+ceil(A280399(A004275(n)+1-n)/2)` -/
def P16723430669256762622.Spec : Prop :=
  ∀ n, P16723430669256762622.a n = A219751 n

end A219751

/-!
# A219752: Expansion of 2*x^4*(1-2*x+x^4)/((1+x)*(1-2*x)^2*(1-x-x^2)).

The programs for A219752, the canonical program `A219752.P9242710783420030097` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219752 has offset 0).

The definition of A219752 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2x^4-4x^5+2x^8)/(1-4x+2x^2+7x^3-4x^4-4x^5))` (program `A219752.P9242710783420030097`, by `A219752.P9242710783420030097.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219752.P17053855845539772798

`2*A219753(n)`
-/

namespace A219752.P17053855845539772798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A219753 n

end

end A219752.P17053855845539772798

namespace A219752

/-- `2*A219753(n)` -/
def P17053855845539772798.Spec : Prop :=
  ∀ n, P17053855845539772798.a n = A219752 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17053855845539772798.correct : P17053855845539772798.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219752, Nat.add_sub_cancel, A219752.P17053855845539772798.a, A219752.P9242710783420030097.a, A219753, A219753.P4355936149226435933.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 0, 0, 0, 2, -4, 0, 0, 2] [1, -4, 2, 7, -4, -4] [1] [1, -4, 2, 7, -4, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 0, 0, 0, 1, -2, 0, 0, 1] [1, -4, 2, 7, -4, -4] [1] [1, -4, 2, 7, -4, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219752

/-! ## A219752.P9242710783420030097

`ogf((2x^4-4x^5+2x^8)/(1-4x+2x^2+7x^3-4x^4-4x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219752

/-- `ogf((2x^4-4x^5+2x^8)/(1-4x+2x^2+7x^3-4x^4-4x^5))` -/
def P9242710783420030097.Spec : Prop :=
  ∀ n, P9242710783420030097.a n = A219752 n

theorem P9242710783420030097.correct : P9242710783420030097.Spec := by
  intro n
  simp only [A219752]

end A219752

/-! ## A219752.P10519876925996429712

`A219753(A028310(n))+A219753(n)`
-/

namespace A219752.P10519876925996429712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219753 (A028310 n).toNat + A219753 n

end

end A219752.P10519876925996429712

namespace A219752

/-- `A219753(A028310(n))+A219753(n)` -/
def P10519876925996429712.Spec : Prop :=
  ∀ n, P10519876925996429712.a n = A219752 n

end A219752

/-! ## A219752.P12240256551019895991

`A219753(A199969(n+1))+A219753(n)`
-/

namespace A219752.P12240256551019895991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219753 (A199969 (n + 1)).toNat + A219753 n

end

end A219752.P12240256551019895991

namespace A219752

/-- `A219753(A199969(n+1))+A219753(n)` -/
def P12240256551019895991.Spec : Prop :=
  ∀ n, P12240256551019895991.a n = A219752 n

end A219752

/-! ## A219752.P4615337623306823807

`A219753(A233583(n+1))+A219753(n)`
-/

namespace A219752.P4615337623306823807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219753 (A233583 (n + 1)).toNat + A219753 n

end

end A219752.P4615337623306823807

namespace A219752

/-- `A219753(A233583(n+1))+A219753(n)` -/
def P4615337623306823807.Spec : Prop :=
  ∀ n, P4615337623306823807.a n = A219752 n

end A219752

/-! ## A219752.P125294574593673492

`A219753(A005843(n)/2)+A219753(n)`
-/

namespace A219752.P125294574593673492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219753 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A219753 n

end

end A219752.P125294574593673492

namespace A219752

/-- `A219753(A005843(n)/2)+A219753(n)` -/
def P125294574593673492.Spec : Prop :=
  ∀ n, P125294574593673492.a n = A219752 n

end A219752

/-! ## A219752.P6351084910056670351

`A219753(A000007(n)+n)+A219753(n)`
-/

namespace A219752.P6351084910056670351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219753 (A000007 n + (n : ℤ)).toNat + A219753 n

end

end A219752.P6351084910056670351

namespace A219752

/-- `A219753(A000007(n)+n)+A219753(n)` -/
def P6351084910056670351.Spec : Prop :=
  ∀ n, P6351084910056670351.a n = A219752 n

end A219752

/-! ## A219752.P8344275390556052005

`A219753(A005843(n)-n)+A219753(n)`
-/

namespace A219752.P8344275390556052005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219753 (A005843 n - (n : ℤ)).toNat + A219753 n

end

end A219752.P8344275390556052005

namespace A219752

/-- `A219753(A005843(n)-n)+A219753(n)` -/
def P8344275390556052005.Spec : Prop :=
  ∀ n, P8344275390556052005.a n = A219752 n

end A219752

/-! ## A219752.P5471457285880806512

`A219753(n)+A219753(n%A000041(n))`
-/

namespace A219752.P5471457285880806512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219753 n + A219753 (Int.tmod (n : ℤ) (A000041 n)).toNat

end

end A219752.P5471457285880806512

namespace A219752

/-- `A219753(n)+A219753(n%A000041(n))` -/
def P5471457285880806512.Spec : Prop :=
  ∀ n, P5471457285880806512.a n = A219752 n

end A219752

/-! ## A219752.P13314313277434533242

`A219753(n)+A219753(n)%A027038(n)`
-/

namespace A219752.P13314313277434533242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219753 n + Int.tmod (A219753 n) (A027038 n)

end

end A219752.P13314313277434533242

namespace A219752

/-- `A219753(n)+A219753(n)%A027038(n)` -/
def P13314313277434533242.Spec : Prop :=
  ∀ n, P13314313277434533242.a n = A219752 n

end A219752

/-!
# A219753: Expansion of x^4*(1-2*x+x^4)/((1+x)*(1-2*x)^2*(1-x-x^2)).

The programs for A219753, the canonical program `A219753.P4355936149226435933` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219753 has offset 0).

The definition of A219753 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x^4-2x^5+x^8)/(1-4x+2x^2+7x^3-4x^4-4x^5))` (program `A219753.P4355936149226435933`, by `A219753.P4355936149226435933.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219753.P4355936149226435933

`ogf((x^4-2x^5+x^8)/(1-4x+2x^2+7x^3-4x^4-4x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219753

/-- `ogf((x^4-2x^5+x^8)/(1-4x+2x^2+7x^3-4x^4-4x^5))` -/
def P4355936149226435933.Spec : Prop :=
  ∀ n, P4355936149226435933.a n = A219753 n

theorem P4355936149226435933.correct : P4355936149226435933.Spec := by
  intro n
  simp only [A219753]

end A219753

/-! ## A219753.P6206760192638677706

`A219752(n)/2`
-/

namespace A219753.P6206760192638677706
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219752 n : ℚ) / 2

end

end A219753.P6206760192638677706

namespace A219753

/-- `A219752(n)/2` -/
def P6206760192638677706.Spec : Prop :=
  ∀ n, P6206760192638677706.a n = (A219753 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6206760192638677706.correct : P6206760192638677706.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219753, Nat.add_sub_cancel, A219753.P6206760192638677706.a, A219753.P4355936149226435933.a, A219752, A219752.P9242710783420030097.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 0, 0, 0, 1, -2, 0, 0, 1] [1, -4, 2, 7, -4, -4] [1] [1, -4, 2, 7, -4, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 0, 0, 0, 2, -4, 0, 0, 2] [1, -4, 2, 7, -4, -4] [1] [1, -4, 2, 7, -4, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219753

/-! ## A219753.P11264524090150958178

`A014682(A219752(n))`
-/

namespace A219753.P11264524090150958178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A219752 n).toNat

end

end A219753.P11264524090150958178

namespace A219753

/-- `A014682(A219752(n))` -/
def P11264524090150958178.Spec : Prop :=
  ∀ n, P11264524090150958178.a n = A219753 n

end A219753

/-! ## A219753.P11060483121597804220

`A001281(A219752(n))`
-/

namespace A219753.P11060483121597804220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A219752 n).toNat

end

end A219753.P11060483121597804220

namespace A219753

/-- `A001281(A219752(n))` -/
def P11060483121597804220.Spec : Prop :=
  ∀ n, P11060483121597804220.a n = A219753 n

end A219753

/-! ## A219753.P13674070584676594622

`A348960(A054180(n))`
-/

namespace A219753.P13674070584676594622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348960 (A054180 n).toNat

end

end A219753.P13674070584676594622

namespace A219753

/-- `A348960(A054180(n))` -/
def P13674070584676594622.Spec : Prop :=
  ∀ n, P13674070584676594622.a n = A219753 n

end A219753

/-!
# A219754: Expansion of x^4*(1-x-x^2)/((1+x)*(1-2*x)*(1-x-2*x^2)).

The programs for A219754, the canonical program `A219754.P6150118574902133990` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219754 has offset 0).

The definition of A219754 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x^4-x^5-x^6)/(1-2x-3x^2+4x^3+4x^4))` (program `A219754.P6150118574902133990`, by `A219754.P6150118574902133990.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219754.P6150118574902133990

`ogf((x^4-x^5-x^6)/(1-2x-3x^2+4x^3+4x^4))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219754

/-- `ogf((x^4-x^5-x^6)/(1-2x-3x^2+4x^3+4x^4))` -/
def P6150118574902133990.Spec : Prop :=
  ∀ n, P6150118574902133990.a n = A219754 n

theorem P6150118574902133990.correct : P6150118574902133990.Spec := by
  intro n
  simp only [A219754]

end A219754

/-! ## A219754.P12224575274660932617

`A219751(n)-A219755(n)`
-/

namespace A219754.P12224575274660932617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219751 n - A219755 n

end

end A219754.P12224575274660932617

namespace A219754

/-- `A219751(n)-A219755(n)` -/
def P12224575274660932617.Spec : Prop :=
  ∀ n, P12224575274660932617.a n = A219754 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12224575274660932617.correct : P12224575274660932617.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219754, Nat.add_sub_cancel, A219754.P12224575274660932617.a, A219754.P6150118574902133990.a, A219751, A219751.P17769990712458853301.a, A219755, A219755.P810050337168283635.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 0, 0, 0, 1, -1, -1] [1, -2, -3, 4, 4] [1] [1, -2, -3, 4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 0, 0, 0, 1, 0, -3, -1] [1, -2, -3, 4, 4] [1] [1, -2, -3, 4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 0, 0, 0, 2, -3, -1] [1, -3, 0, 4] [1, 1] [1, -2, -3, 4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219754

/-! ## A219754.P2004789756506854497

`A280399(round(sqrt((1-n)²+1)))/2`
-/

namespace A219754.P2004789756506854497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A280399 (SequenceMachineLib.roundAway (Real.sqrt ((1 - (n : ℤ)) ^ 2 + 1 : ℝ))).toNat : ℚ) / 2

end

end A219754.P2004789756506854497

namespace A219754

/-- `A280399(round(sqrt((1-n)²+1)))/2` -/
def P2004789756506854497.Spec : Prop :=
  ∀ n, P2004789756506854497.a n = (A219754 n : ℚ)

end A219754

/-! ## A219754.P4084487842654180516

`A344982(A148675(n))`
-/

namespace A219754.P4084487842654180516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344982 (A148675 n).toNat

end

end A219754.P4084487842654180516

namespace A219754

/-- `A344982(A148675(n))` -/
def P4084487842654180516.Spec : Prop :=
  ∀ n, P4084487842654180516.a n = A219754 n

end A219754

/-!
# A219755: Expansion of x^4*(1-3*x^2-x^3)/((1+x)*(1-2*x)*(1-x-2*x^2)).

The programs for A219755, the canonical program `A219755.P810050337168283635` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219755 has offset 0).

The definition of A219755 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x^4-3x^6-x^7)/(1-2x-3x^2+4x^3+4x^4))` (program `A219755.P810050337168283635`, by `A219755.P810050337168283635.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219755.P810050337168283635

`ogf((x^4-3x^6-x^7)/(1-2x-3x^2+4x^3+4x^4))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219755

/-- `ogf((x^4-3x^6-x^7)/(1-2x-3x^2+4x^3+4x^4))` -/
def P810050337168283635.Spec : Prop :=
  ∀ n, P810050337168283635.a n = A219755 n

theorem P810050337168283635.correct : P810050337168283635.Spec := by
  intro n
  simp only [A219755]

end A219755

/-! ## A219755.P8121365144757657737

`A219751(n)-A219754(n)`
-/

namespace A219755.P8121365144757657737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219751 n - A219754 n

end

end A219755.P8121365144757657737

namespace A219755

/-- `A219751(n)-A219754(n)` -/
def P8121365144757657737.Spec : Prop :=
  ∀ n, P8121365144757657737.a n = A219755 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8121365144757657737.correct : P8121365144757657737.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219755, Nat.add_sub_cancel, A219755.P8121365144757657737.a, A219755.P810050337168283635.a, A219751, A219751.P17769990712458853301.a, A219754, A219754.P6150118574902133990.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 0, 0, 0, 1, 0, -3, -1] [1, -2, -3, 4, 4] [1] [1, -2, -3, 4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 0, 0, 0, 1, -1, -1] [1, -2, -3, 4, 4] [1] [1, -2, -3, 4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 0, 0, 0, 2, -3, -1] [1, -3, 0, 4] [1, 1] [1, -2, -3, 4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219755

/-! ## A219755.P520503690617818260

`A219751(n)+A219754(n)*A260196(n)`
-/

namespace A219755.P520503690617818260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219751 n + A219754 n * A260196 n

end

end A219755.P520503690617818260

namespace A219755

/-- `A219751(n)+A219754(n)*A260196(n)` -/
def P520503690617818260.Spec : Prop :=
  ∀ n, P520503690617818260.a n = A219755 n

end A219755

/-! ## A219755.P6148242678009258789

`A219751(n)-A280399(round(sqrt((1-n)²+1)))/2`
-/

namespace A219755.P6148242678009258789
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219751 n : ℚ) - (A280399 (SequenceMachineLib.roundAway (Real.sqrt ((1 - (n : ℤ)) ^ 2 + 1 : ℝ))).toNat : ℚ) / 2

end

end A219755.P6148242678009258789

namespace A219755

/-- `A219751(n)-A280399(round(sqrt((1-n)²+1)))/2` -/
def P6148242678009258789.Spec : Prop :=
  ∀ n, P6148242678009258789.a n = (A219755 n : ℚ)

end A219755

/-! ## A219755.P13951483605836543419

`A219751(n)-ceil(A280399(n+1-2%(n+1))/2)`
-/

namespace A219755.P13951483605836543419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219751 n - ⌈(A280399 (n + 1 - 2 % (n + 1)) : ℚ) / 2⌉

end

end A219755.P13951483605836543419

namespace A219755

/-- `A219751(n)-ceil(A280399(n+1-2%(n+1))/2)` -/
def P13951483605836543419.Spec : Prop :=
  ∀ n, P13951483605836543419.a n = A219755 n

end A219755

/-! ## A219755.P1158564169449873342

`A219751(n)-ceil(A280399(A004275(n)+1-n)/2)`
-/

namespace A219755.P1158564169449873342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219751 n - ⌈(A280399 (A004275 n + (1 - (n : ℤ))).toNat : ℚ) / 2⌉

end

end A219755.P1158564169449873342

namespace A219755

/-- `A219751(n)-ceil(A280399(A004275(n)+1-n)/2)` -/
def P1158564169449873342.Spec : Prop :=
  ∀ n, P1158564169449873342.a n = A219755 n

end A219755

/-! ## A219755.P383748664535361437

`A219751(n)-ceil(A280399(1-(n-A004275(n)))/2)`
-/

namespace A219755.P383748664535361437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219751 n - ⌈(A280399 (1 - ((n : ℤ) - A004275 n)).toNat : ℚ) / 2⌉

end

end A219755.P383748664535361437

namespace A219755

/-- `A219751(n)-ceil(A280399(1-(n-A004275(n)))/2)` -/
def P383748664535361437.Spec : Prop :=
  ∀ n, P383748664535361437.a n = A219755 n

end A219755

/-!
# A219756: Expansion of x^4*(1-7*x+17*x^2-18*x^3+11*x^4-5*x^5)/((1-x)^2*(1-3*x)^2*(1-3*x+x^2)^2).

The programs for A219756, the canonical program `A219756.P13282820132723392356` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219756 has offset 0).

The definition of A219756 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x^4-7x^5+17x^6-18x^7+11x^8-5x^9)/(1-14x+81x^2-250x^3+444x^4-458x^5+265x^6-78x^7+9x^8))` (program `A219756.P13282820132723392356`, by `A219756.P13282820132723392356.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219756.P13282820132723392356

`ogf((x^4-7x^5+17x^6-18x^7+11x^8-5x^9)/(1-14x+81x^2-250x^3+444x^4-458x^5+265x^6-78x^7+9x^8))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219756

/-- `ogf((x^4-7x^5+17x^6-18x^7+11x^8-5x^9)/(1-14x+81x^2-250x^3+444x^4-458x^5+265x^6-78x^7+9x^8))` -/
def P13282820132723392356.Spec : Prop :=
  ∀ n, P13282820132723392356.a n = A219756 n

theorem P13282820132723392356.correct : P13282820132723392356.Spec := by
  intro n
  simp only [A219756]

end A219756

/-! ## A219756.P865618328094098562

`A326245(n)+A014289(A072863(n))`
-/

namespace A219756.P865618328094098562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326245 n + A014289 (A072863 n).toNat

end

end A219756.P865618328094098562

namespace A219756

/-- `A326245(n)+A014289(A072863(n))` -/
def P865618328094098562.Spec : Prop :=
  ∀ n, P865618328094098562.a n = A219756 n

end A219756

/-! ## A219756.P17687682102423815651

`A326245(n)+A025466(A080874(n))`
-/

namespace A219756.P17687682102423815651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326245 n + A025466 (A080874 n).toNat

end

end A219756.P17687682102423815651

namespace A219756

/-- `A326245(n)+A025466(A080874(n))` -/
def P17687682102423815651.Spec : Prop :=
  ∀ n, P17687682102423815651.a n = A219756 n

end A219756

/-! ## A219756.P730490109772656993

`A326249(A014374(n))+A326245(n)`
-/

namespace A219756.P730490109772656993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326249 (A014374 n).toNat + A326245 n

end

end A219756.P730490109772656993

namespace A219756

/-- `A326249(A014374(n))+A326245(n)` -/
def P730490109772656993.Spec : Prop :=
  ∀ n, P730490109772656993.a n = A219756 n

end A219756

/-! ## A219756.P15881982985069756217

`A326245(n)+A084904(A293607(n))`
-/

namespace A219756.P15881982985069756217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326245 n + A084904 (A293607 n).toNat

end

end A219756.P15881982985069756217

namespace A219756

/-- `A326245(n)+A084904(A293607(n))` -/
def P15881982985069756217.Spec : Prop :=
  ∀ n, P15881982985069756217.a n = A219756 n

end A219756

/-!
# A219757: Expansion of x^4*(2-7*x+6*x^2+x^3-x^4)/((1-x)*(1-2*x)^4*(1-3*x+x^2)).

The programs for A219757, the canonical program `A219757.P2937599457247752046` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219757 has offset 0).

The definition of A219757 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2x^4-7x^5+6x^6+x^7-x^8)/(1-12x+60x^2-161x^3+248x^4-216x^5+96x^6-16x^7))` (program `A219757.P2937599457247752046`, by `A219757.P2937599457247752046.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219757.P2937599457247752046

`ogf((2x^4-7x^5+6x^6+x^7-x^8)/(1-12x+60x^2-161x^3+248x^4-216x^5+96x^6-16x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219757

/-- `ogf((2x^4-7x^5+6x^6+x^7-x^8)/(1-12x+60x^2-161x^3+248x^4-216x^5+96x^6-16x^7))` -/
def P2937599457247752046.Spec : Prop :=
  ∀ n, P2937599457247752046.a n = A219757 n

theorem P2937599457247752046.correct : P2937599457247752046.Spec := by
  intro n
  simp only [A219757]

end A219757

/-! ## A219757.P12045047997515056645

`Δ[A294807(n)-A294802(n)]`
-/

namespace A219757.P12045047997515056645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294807 n - A294802 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219757.P12045047997515056645

namespace A219757

/-- `Δ[A294807(n)-A294802(n)]` -/
def P12045047997515056645.Spec : Prop :=
  ∀ n, P12045047997515056645.a n = A219757 n

end A219757

/-! ## A219757.P5499602083729224436

`A027870(A067336(n))-A294237(n+1)`
-/

namespace A219757.P5499602083729224436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027870 (A067336 n).toNat - A294237 (n + 1)

end

end A219757.P5499602083729224436

namespace A219757

/-- `A027870(A067336(n))-A294237(n+1)` -/
def P5499602083729224436.Spec : Prop :=
  ∀ n, P5499602083729224436.a n = A219757 n

end A219757

/-!
# A219758: Expansion of x^4*(2-6*x+5*x^2+2*x^3-4*x^4)/((1-x)^2*(1-2*x)^5).

The programs for A219758, the canonical program `A219758.P15026606949815149405` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219758 has offset 0).

The definition of A219758 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2x^4-6x^5+5x^6+2x^7-4x^8)/(1-12x+61x^2-170x^3+280x^4-272x^5+144x^6-32x^7))` (program `A219758.P15026606949815149405`, by `A219758.P15026606949815149405.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219758.P15026606949815149405

`ogf((2x^4-6x^5+5x^6+2x^7-4x^8)/(1-12x+61x^2-170x^3+280x^4-272x^5+144x^6-32x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219758

/-- `ogf((2x^4-6x^5+5x^6+2x^7-4x^8)/(1-12x+61x^2-170x^3+280x^4-272x^5+144x^6-32x^7))` -/
def P15026606949815149405.Spec : Prop :=
  ∀ n, P15026606949815149405.a n = A219758 n

theorem P15026606949815149405.correct : P15026606949815149405.Spec := by
  intro n
  simp only [A219758]

end A219758

/-!
# A219759: Expansion of x^4*(2-12*x+24*x^2-8*x^3-41*x^4+57*x^5-16*x^6)/((1-x)*(1-3*x+x^2)*(1-2*x)^6).

The programs for A219759, there is no canonical definition to state claims against.
-/

/-! ## A219759.P7240901063492036907

`A219837(n)+A056976(A008989(n))`
-/

namespace A219759.P7240901063492036907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219837 n + A056976 (A008989 n).toNat

end

end A219759.P7240901063492036907

/-! ## A219759.P12685662504951840895

`A219837(n)+A025466(A070947(n))`
-/

namespace A219759.P12685662504951840895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219837 n + A025466 (A070947 n).toNat

end

end A219759.P12685662504951840895

/-! ## A219759.P9797219977236598880

`A008647(A293507(n)+A070947(n))`
-/

namespace A219759.P9797219977236598880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008647 (A293507 n + A070947 n).toNat

end

end A219759.P9797219977236598880

/-! ## A219759.P14319246503780060912

`A219837(n)+A202523(A014551(n))`
-/

namespace A219759.P14319246503780060912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219837 n + A202523 ((A014551 n).toNat + 31)

end

end A219759.P14319246503780060912

/-!
# A219760: Martin Gardner's minimal no-3-in-a-line problem.

The programs for A219760, there is no canonical definition to state claims against.
-/

/-! ## A219760.P16612108249089885686

`A100995(n²*A110165(n)+1)+n+1`
-/

namespace A219760.P16612108249089885686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100995 ((n ^ 2 : ℤ) * A110165 n + 1).toNat + (n + 1 : ℤ)

end

end A219760.P16612108249089885686

/-! ## A219760.P6706569960294887273

`A018252(∑[A010060(A203074(n))])`
-/

namespace A219760.P6706569960294887273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A203074 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A219760.P6706569960294887273

/-! ## A219760.P4027819168110024259

`A239002(A020639(A087958(n)))+n+1`
-/

namespace A219760.P4027819168110024259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239002 (A020639 (A087958 n).toNat).toNat + (n + 1 : ℤ)

end

end A219760.P4027819168110024259

/-! ## A219760.P15150016005885809164

`A254667(n)+A000034(A199142(n+1))`
-/

namespace A219760.P15150016005885809164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 n + A000034 (A199142 (n + 1)).toNat

end

end A219760.P15150016005885809164

/-! ## A219760.P5655113621675499868

`A001511(A203074(n))*A014684(n+2)`
-/

namespace A219760.P5655113621675499868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A203074 n).toNat * A014684 (n + 2)

end

end A219760.P5655113621675499868

/-!
# A219761: a(1) = 1; for n>1, a(n) = smallest integer > a(n-1) such that a(n)*a(n-i)+1 is prime for all 0 <= i <= n-1.

The programs for A219761, there is no canonical definition to state claims against.
-/

/-! ## A219761.P17742724439492921064

`(round((n-1)/2)+2)*A355648(ceil(2^(n-1)))`
-/

namespace A219761.P17742724439492921064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) / 2) + 2) * A355648 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat

end

end A219761.P17742724439492921064

/-!
# A219762: Start with 0; repeatedly apply the map {0->012, 1->120, 2->201} to the odd-numbered terms and {0->210, 1->021, 2->102} to the even-numbered terms.

The programs for A219762, the canonical program `A219762.P14698714247090451311` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219762 has offset 1).

The definition of A219762 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A099054, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A219762.P14698714247090451311

`A099054(n)-1`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A219762

/-- `A099054(n)-1` -/
def P14698714247090451311.Spec : Prop :=
  ∀ n, P14698714247090451311.a n = A219762 (n + 1)

theorem P14698714247090451311.correct : P14698714247090451311.Spec := by
  intro n
  simp only [A219762, Nat.add_sub_cancel]

end A219762

/-! ## A219762.P946793809546145743

`∑[A241418(abs(1-n))]-1`
-/

namespace A219762.P946793809546145743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241418 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A219762.P946793809546145743

namespace A219762

/-- `∑[A241418(abs(1-n))]-1` -/
def P946793809546145743.Spec : Prop :=
  ∀ n, P946793809546145743.a n = A219762 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P946793809546145743.correct : P946793809546145743.Spec := by
  sequence_tactic Tactics.offset_window_closers [A219762] [A219762.P946793809546145743.f1, A219762.P946793809546145743.a, A219762.P14698714247090451311.a] []

end A219762

/-! ## A219762.P10382577015121656362

`A241418(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A219762.P10382577015121656362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A241418 (n - 1) + a (n - 1)

end

end A219762.P10382577015121656362

namespace A219762

/-- `A241418(n-1)+a(n-1)` -/
def P10382577015121656362.Spec : Prop :=
  ∀ n, P10382577015121656362.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P2035848551384366651

`A001513(n)%A099054(n)`
-/

namespace A219762.P2035848551384366651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001513 n) (A099054 n)

end

end A219762.P2035848551384366651

namespace A219762

/-- `A001513(n)%A099054(n)` -/
def P2035848551384366651.Spec : Prop :=
  ∀ n, P2035848551384366651.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P18413189859749823498

`A001538(n)%A099054(n)`
-/

namespace A219762.P18413189859749823498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001538 n) (A099054 n)

end

end A219762.P18413189859749823498

namespace A219762

/-- `A001538(n)%A099054(n)` -/
def P18413189859749823498.Spec : Prop :=
  ∀ n, P18413189859749823498.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P15592098210578302945

`A002148(n)%A099054(n)`
-/

namespace A219762.P15592098210578302945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002148 n) (A099054 n)

end

end A219762.P15592098210578302945

namespace A219762

/-- `A002148(n)%A099054(n)` -/
def P15592098210578302945.Spec : Prop :=
  ∀ n, P15592098210578302945.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P17206493058028474236

`A004538(n)%A099054(n)`
-/

namespace A219762.P17206493058028474236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004538 n) (A099054 n)

end

end A219762.P17206493058028474236

namespace A219762

/-- `A004538(n)%A099054(n)` -/
def P17206493058028474236.Spec : Prop :=
  ∀ n, P17206493058028474236.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P5152795934299442458

`A016969(n)%A099054(n)`
-/

namespace A219762.P5152795934299442458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016969 n) (A099054 n)

end

end A219762.P5152795934299442458

namespace A219762

/-- `A016969(n)%A099054(n)` -/
def P5152795934299442458.Spec : Prop :=
  ∀ n, P5152795934299442458.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P9419113313587954076

`A016971(n)%A099054(n)`
-/

namespace A219762.P9419113313587954076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016971 n) (A099054 n)

end

end A219762.P9419113313587954076

namespace A219762

/-- `A016971(n)%A099054(n)` -/
def P9419113313587954076.Spec : Prop :=
  ∀ n, P9419113313587954076.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P3639121712313156055

`A016973(n)%A099054(n)`
-/

namespace A219762.P3639121712313156055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016973 n) (A099054 n)

end

end A219762.P3639121712313156055

namespace A219762

/-- `A016973(n)%A099054(n)` -/
def P3639121712313156055.Spec : Prop :=
  ∀ n, P3639121712313156055.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P1432416000604649269

`A016975(n)%A099054(n)`
-/

namespace A219762.P1432416000604649269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016975 n) (A099054 n)

end

end A219762.P1432416000604649269

namespace A219762

/-- `A016975(n)%A099054(n)` -/
def P1432416000604649269.Spec : Prop :=
  ∀ n, P1432416000604649269.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P3584479683064156582

`A017581(n)%A099054(n)`
-/

namespace A219762.P3584479683064156582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017581 n) (A099054 n)

end

end A219762.P3584479683064156582

namespace A219762

/-- `A017581(n)%A099054(n)` -/
def P3584479683064156582.Spec : Prop :=
  ∀ n, P3584479683064156582.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P17669362232960934562

`A017583(n)%A099054(n)`
-/

namespace A219762.P17669362232960934562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017583 n) (A099054 n)

end

end A219762.P17669362232960934562

namespace A219762

/-- `A017583(n)%A099054(n)` -/
def P17669362232960934562.Spec : Prop :=
  ∀ n, P17669362232960934562.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P2252095713642415766

`A017585(n)%A099054(n)`
-/

namespace A219762.P2252095713642415766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017585 n) (A099054 n)

end

end A219762.P2252095713642415766

namespace A219762

/-- `A017585(n)%A099054(n)` -/
def P2252095713642415766.Spec : Prop :=
  ∀ n, P2252095713642415766.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P14965567135158206455

`A017653(n)%A099054(n)`
-/

namespace A219762.P14965567135158206455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017653 n) (A099054 n)

end

end A219762.P14965567135158206455

namespace A219762

/-- `A017653(n)%A099054(n)` -/
def P14965567135158206455.Spec : Prop :=
  ∀ n, P14965567135158206455.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P16686652264844010438

`A017655(n)%A099054(n)`
-/

namespace A219762.P16686652264844010438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017655 n) (A099054 n)

end

end A219762.P16686652264844010438

namespace A219762

/-- `A017655(n)%A099054(n)` -/
def P16686652264844010438.Spec : Prop :=
  ∀ n, P16686652264844010438.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P2449908812457050591

`A017657(n)%A099054(n)`
-/

namespace A219762.P2449908812457050591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017657 n) (A099054 n)

end

end A219762.P2449908812457050591

namespace A219762

/-- `A017657(n)%A099054(n)` -/
def P2449908812457050591.Spec : Prop :=
  ∀ n, P2449908812457050591.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P17872445802795271867

`A031929(n)%A099054(n)`
-/

namespace A219762.P17872445802795271867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A031929 n) (A099054 n)

end

end A219762.P17872445802795271867

namespace A219762

/-- `A031929(n)%A099054(n)` -/
def P17872445802795271867.Spec : Prop :=
  ∀ n, P17872445802795271867.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P8500044445100205869

`A031935(n)%A099054(n)`
-/

namespace A219762.P8500044445100205869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A031935 n) (A099054 n)

end

end A219762.P8500044445100205869

namespace A219762

/-- `A031935(n)%A099054(n)` -/
def P8500044445100205869.Spec : Prop :=
  ∀ n, P8500044445100205869.a n = A219762 (n + 1)

end A219762

/-! ## A219762.P2531568693779067308

`A038867(n)%A099054(n)`
-/

namespace A219762.P2531568693779067308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038867 n) (A099054 n)

end

end A219762.P2531568693779067308

namespace A219762

/-- `A038867(n)%A099054(n)` -/
def P2531568693779067308.Spec : Prop :=
  ∀ n, P2531568693779067308.a n = A219762 (n + 1)

end A219762

/-!
# A219763: Binary numbers with curling number 1.

The programs for A219763, there is no canonical definition to state claims against.
-/

/-! ## A219763.P12307732308646460974

`A007088(A219764(1+n))`
-/

namespace A219763.P12307732308646460974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A219764 (1 + n)).toNat

end

end A219763.P12307732308646460974

/-! ## A219763.P10246227861598561305

`record[(2-A181935(n))*A007088(n)]`
-/

namespace A219763.P10246227861598561305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A181935 n) * A007088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219763.P10246227861598561305

/-! ## A219763.P1636563941339329222

`A185544(2*A219764(n+1))`
-/

namespace A219763.P1636563941339329222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A219764 (n + 1)).toNat

end

end A219763.P1636563941339329222

/-!
# A219764: Numbers whose binary expansion has curling number 1.

The programs for A219764, there is no canonical definition to state claims against.
-/

/-! ## A219764.P14897401708710757503

`comp[A219897(1+n)]`
-/

namespace A219764.P14897401708710757503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219897 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A219764.P14897401708710757503

/-! ## A219764.P14456893878536505971

`eq[1, A181935(n)]`
-/

namespace A219764.P14456893878536505971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181935 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A219764.P14456893878536505971

/-! ## A219764.P3070745556069238116

`lt[A137605(A181935(n)²), 1]`
-/

namespace A219764.P3070745556069238116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137605 (A181935 n ^ 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A219764.P3070745556069238116

/-! ## A219764.P11798704536344825479

`lt[A000005(A181935(n)²), 3]`
-/

namespace A219764.P11798704536344825479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A181935 n ^ 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A219764.P11798704536344825479

/-! ## A219764.P9517947849505453814

`lt[A059471(A181935(n)+1), 4]`
-/

namespace A219764.P9517947849505453814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059471 (A181935 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A219764.P9517947849505453814

/-! ## A219764.P6378590672891514372

`record[n/A056539(A181935(n)²)]`
-/

namespace A219764.P6378590672891514372
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A056539 (A181935 n ^ 2).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219764.P6378590672891514372

/-! ## A219764.P3026045824480463022

`record[n/A166458(A181935(n)²)]`
-/

namespace A219764.P3026045824480463022
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A166458 (A181935 n ^ 2).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219764.P3026045824480463022

/-! ## A219764.P2477290634753717187

`record[n/A306300(A181935(n)²)]`
-/

namespace A219764.P2477290634753717187
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A306300 (A181935 n ^ 2).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219764.P2477290634753717187

/-! ## A219764.P6383521288077381269

`record[n/A330691(A181935(n)²)]`
-/

namespace A219764.P6383521288077381269
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A330691 (A181935 n ^ 2).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219764.P6383521288077381269

/-! ## A219764.P791297791981859343

`record[n/A014682(A181935(n)+1)]`
-/

namespace A219764.P791297791981859343
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A014682 (A181935 n + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219764.P791297791981859343

/-! ## A219764.P16890822064872611551

`record[A014682(2*n)/A181935(n)]`
-/

namespace A219764.P16890822064872611551
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014682 (2 * n) : ℚ) / (A181935 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219764.P16890822064872611551

/-! ## A219764.P6447098444916088140

`lt[A181935(n)², A157532(n+1)]`
-/

namespace A219764.P6447098444916088140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181935 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157532 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A219764.P6447098444916088140

/-! ## A219764.P15879286806538369397

`record[n*A015854(9*A181935(n))]`
-/

namespace A219764.P15879286806538369397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A015854 (9 * A181935 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219764.P15879286806538369397

/-! ## A219764.P137336317142377184

`record[gcd(n, A014682(A181935(n)-1))]`
-/

namespace A219764.P137336317142377184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A014682 (A181935 n - 1).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219764.P137336317142377184

/-! ## A219764.P8790466729187183334

`lt[A181935(n), atan(A181902(n+1))]`
-/

namespace A219764.P8790466729187183334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181935 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A181902 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A219764.P8790466729187183334

/-! ## A219764.P9664100476843867323

`record[A056539(A056539(n))/A181935(n)]`
-/

namespace A219764.P9664100476843867323
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056539 (A056539 n).toNat : ℚ) / (A181935 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219764.P9664100476843867323

/-! ## A219764.P12177726039251541271

`record[n/A181935(A123108(2*n))]`
-/

namespace A219764.P12177726039251541271
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A181935 (A123108 (2 * n)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219764.P12177726039251541271

/-! ## A219764.P14031394744242829630

`record[A056239(n+1)/A181935(A056239(n+1))]`
-/

namespace A219764.P14031394744242829630
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056239 (n + 1) : ℚ) / (A181935 (A056239 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219764.P14031394744242829630

/-!
# A219766: Number of nonsquare simple perfect squared rectangles of order n up to symmetry.

The programs for A219766, there is no canonical definition to state claims against.
-/

/-! ## A219766.P3315029817908909128

`A002839(n+1)-A006983(n+1)`
-/

namespace A219766.P3315029817908909128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002839 (n + 1) - A006983 (n + 1)

end

end A219766.P3315029817908909128

/-! ## A219766.P10487197115452472428

`A002839(n+1)+1-A178688(n+1)`
-/

namespace A219766.P10487197115452472428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002839 (n + 1) + (1 - A178688 (n + 1))

end

end A219766.P10487197115452472428

/-! ## A219766.P11419584660224283419

`A002839(n+1)-A023443(A178688(n+1))`
-/

namespace A219766.P11419584660224283419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002839 (n + 1) - A023443 (A178688 (n + 1)).toNat

end

end A219766.P11419584660224283419

/-! ## A219766.P6423474767504635655

`A002839(A031285(n))-(A178688(n+1)-1)`
-/

namespace A219766.P6423474767504635655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002839 (A031285 n).toNat - (A178688 (n + 1) - 1)

end

end A219766.P6423474767504635655

/-! ## A219766.P5992216304728162912

`A002839(n+1)+A181340(n+1)-A181735(n+1)`
-/

namespace A219766.P5992216304728162912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002839 (n + 1) + (A181340 (n + 1) - A181735 (n + 1))

end

end A219766.P5992216304728162912

/-!
# A219767: Number of n X n arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X n array.

The programs for A219767, there is no canonical definition to state claims against.
-/

/-! ## A219767.P14849018758602535882

`A219773(∑[4*n]+1)`
-/

namespace A219767.P14849018758602535882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219767.P14849018758602535882

/-! ## A219767.P5792081787672212598

`record[A219773(Δ[A235355(n)])]`
-/

namespace A219767.P5792081787672212598
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219767.P5792081787672212598

/-! ## A219767.P463458803070384989

`record[A219773(A330613(n+1))]`
-/

namespace A219767.P463458803070384989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219767.P463458803070384989

/-! ## A219767.P7542935881322728333

`record[A219773(Δ[A079824(n+1)])]`
-/

namespace A219767.P7542935881322728333
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079824 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219767.P7542935881322728333

/-!
# A219768: Number of n X 3 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X 3 array.

The programs for A219768, the canonical program `A219768.P10325786432915697705` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219768 has offset 1).

The definition of A219768 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219768.P464343875762223518

`ogf((3-9x+14x^2-11x^3+6x^4-2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A219768.P464343875762223518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -9, 14, -11, 6, -2] [1, -5, 10, -10, 5, -1] n

end

end A219768.P464343875762223518

namespace A219768

/-- `ogf((3-9x+14x^2-11x^3+6x^4-2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P464343875762223518.Spec : Prop :=
  ∀ n, P464343875762223518.a n = A219768 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P464343875762223518.correct : P464343875762223518.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219768, Nat.add_sub_cancel, A219768.P464343875762223518.a, A219768.P10325786432915697705.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A219768

/-! ## A219768.P10325786432915697705

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=3, a(1)=6, a(2)=14, a(3)=29, a(4)=56, a(5)=101`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219768

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P10325786432915697705.Spec : Prop :=
  ∀ n, P10325786432915697705.a n = A219768 (n + 1)

theorem P10325786432915697705.correct : P10325786432915697705.Spec := by
  intro n
  simp only [A219768, Nat.add_sub_cancel]

end A219768

/-! ## A219768.P9384596902966686591

`∑[∑[a(n-1)+n+1]]` with `a(0)=3, a(1)=0, a(2)=5, a(3)=7`
-/

namespace A219768.P9384596902966686591
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3, 0, 5, 7] fun n f2 =>
  f2 (n - 1) + (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219768.P9384596902966686591

namespace A219768

/-- `∑[∑[a(n-1)+n+1]]` -/
def P9384596902966686591.Spec : Prop :=
  ∀ n, (P9384596902966686591.a n : ℤ) = A219768 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9384596902966686591.correct : P9384596902966686591.Spec := by
  sequence_tactic Tactics.keepers_merged [A219768] [A219768.P9384596902966686591.f2, A219768.P9384596902966686591.f1, A219768.P9384596902966686591.a, A219768.P10325786432915697705.a] []

end A219768

/-! ## A219768.P4120314461527796579

`∑[∑[A060577(n)]+n]+2`
-/

namespace A219768.P4120314461527796579
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060577 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A219768.P4120314461527796579

namespace A219768

/-- `∑[∑[A060577(n)]+n]+2` -/
def P4120314461527796579.Spec : Prop :=
  ∀ n, P4120314461527796579.a n = A219768 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4120314461527796579.correct : P4120314461527796579.Spec := by
  sequence_tactic Tactics.window7_closers_references [A219768] [A219768.P4120314461527796579.f2, A219768.P4120314461527796579.f1, A219768.P4120314461527796579.a, A219768.P10325786432915697705.a] [A060577, A060577.P12981079408110252809.a]

end A219768

/-! ## A219768.P8722067303352651228

`A252814(A028310(n))+A008574(n)`
-/

namespace A219768.P8722067303352651228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252814 (A028310 n).toNat + A008574 n

end

end A219768.P8722067303352651228

namespace A219768

/-- `A252814(A028310(n))+A008574(n)` -/
def P8722067303352651228.Spec : Prop :=
  ∀ n, P8722067303352651228.a n = A219768 (n + 1)

end A219768

/-! ## A219768.P17953057011604307732

`record[A219286(n+1)-∑[A055999(n)]]`
-/

namespace A219768.P17953057011604307732
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055999 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219286 (n + 1) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219768.P17953057011604307732

namespace A219768

/-- `record[A219286(n+1)-∑[A055999(n)]]` -/
def P17953057011604307732.Spec : Prop :=
  ∀ n, P17953057011604307732.a n = A219768 (n + 1)

end A219768

/-! ## A219768.P11020712923505977315

`A252814(A028310(n))+record[A022998(n+1)]`
-/

namespace A219768.P11020712923505977315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252814 (A028310 n).toNat + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219768.P11020712923505977315

namespace A219768

/-- `A252814(A028310(n))+record[A022998(n+1)]` -/
def P11020712923505977315.Spec : Prop :=
  ∀ n, P11020712923505977315.a n = A219768 (n + 1)

end A219768

/-!
# A219769: Number of n X 4 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X 4 array.

The programs for A219769, the canonical program `A219769.P14821327321499424226` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219769 has offset 1).

The definition of A219769 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219769.P14821327321499424226

`ogf((4-27x+96x^2-209x^3+319x^4-357x^5+305x^6-190x^7+94x^8-54x^9+35x^10-12x^11-x^12+x^13)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219769

/-- `ogf((4-27x+96x^2-209x^3+319x^4-357x^5+305x^6-190x^7+94x^8-54x^9+35x^10-12x^11-x^12+x^13)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P14821327321499424226.Spec : Prop :=
  ∀ n, P14821327321499424226.a n = A219769 (n + 1)

theorem P14821327321499424226.correct : P14821327321499424226.Spec := by
  intro n
  simp only [A219769, Nat.add_sub_cancel]

end A219769

/-! ## A219769.P13550610652064384301

`A219773(∑[n+4]+3)`
-/

namespace A219769.P13550610652064384301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A219769.P13550610652064384301

namespace A219769

/-- `A219773(∑[n+4]+3)` -/
def P13550610652064384301.Spec : Prop :=
  ∀ n, P13550610652064384301.a n = A219769 (n + 1)

end A219769

/-!
# A219770: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX5 array.

The programs for A219770, there is no canonical definition to state claims against.
-/

/-! ## A219770.P15973142500989493323

`A219773(∑[n+5]+6)`
-/

namespace A219770.P15973142500989493323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A219770.P15973142500989493323

/-!
# A219771: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX6 array.

The programs for A219771, there is no canonical definition to state claims against.
-/

/-! ## A219771.P1136094111030933988

`A219773(A052905(n+3))`
-/

namespace A219771.P1136094111030933988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (A052905 (n + 3)).toNat

end

end A219771.P1136094111030933988

/-!
# A219772: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX7 array.

The programs for A219772, there is no canonical definition to state claims against.
-/

/-! ## A219772.P5427920520406359641

`A219773(A055999(n+4))`
-/

namespace A219772.P5427920520406359641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (A055999 (n + 4)).toNat

end

end A219772.P5427920520406359641

/-!
# A219773: T(n,k)=Number of nXk arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nXk array.

The programs for A219773, there is no canonical definition to state claims against.
-/

/-! ## A219773.P2992679823089171481

`A220032((n+1)*A174544(n))`
-/

namespace A219773.P2992679823089171481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220032 ((n + 1 : ℤ) * A174544 n).toNat

end

end A219773.P2992679823089171481

/-! ## A219773.P17013217608258964409

`or(A210322(A210341(n)), A220032(n+1))`
-/

namespace A219773.P17013217608258964409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A210322 (A210341 n).toNat) (A220032 (n + 1))

end

end A219773.P17013217608258964409

/-! ## A219773.P10568954291880849436

`or(A220032(n+1), A272615(A174544(n)))`
-/

namespace A219773.P10568954291880849436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A220032 (n + 1)) (A272615 (A174544 n).toNat)

end

end A219773.P10568954291880849436

/-! ## A219773.P16232309766935707118

`A282355(A282338(n+1))+A220032(n+1)`
-/

namespace A219773.P16232309766935707118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282355 (A282338 (n + 1)).toNat + A220032 (n + 1)

end

end A219773.P16232309766935707118

/-!
# A219774: Number of 3 X n arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 3 X n array.

The programs for A219774, the canonical program `A219774.P15353306060297995815` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219774 has offset 1).

The definition of A219774 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219774.P8541017921101826724

`ogf((4-14x+24x^2-17x^3+5x^5+3x^6-6x^7+2x^8)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A219774.P8541017921101826724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -14, 24, -17, 0, 5, 3, -6, 2] [1, -5, 10, -10, 5, -1] n

end

end A219774.P8541017921101826724

namespace A219774

/-- `ogf((4-14x+24x^2-17x^3+5x^5+3x^6-6x^7+2x^8)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P8541017921101826724.Spec : Prop :=
  ∀ n, P8541017921101826724.a n = A219774 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8541017921101826724.correct : P8541017921101826724.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219774, Nat.add_sub_cancel, A219774.P8541017921101826724.a, A219774.P15353306060297995815.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A219774

/-! ## A219774.P15353306060297995815

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=4, a(1)=6, a(2)=14, a(3)=33, a(4)=65, a(5)=114, a(6)=189, a(7)=298, a(8)=450`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219774

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P15353306060297995815.Spec : Prop :=
  ∀ n, P15353306060297995815.a n = A219774 (n + 1)

theorem P15353306060297995815.correct : P15353306060297995815.Spec := by
  intro n
  simp only [A219774, Nat.add_sub_cancel]

end A219774

/-! ## A219774.P15181353875411060761

`A219773(∑[n+2]+4)`
-/

namespace A219774.P15181353875411060761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219774.P15181353875411060761

namespace A219774

/-- `A219773(∑[n+2]+4)` -/
def P15181353875411060761.Spec : Prop :=
  ∀ n, P15181353875411060761.a n = A219774 (n + 1)

end A219774

/-!
# A219775: Number of 4Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 4Xn array.

The programs for A219775, there is no canonical definition to state claims against.
-/

/-! ## A219775.P1231348197393821198

`A219773(∑[n+3]+7)`
-/

namespace A219775.P1231348197393821198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219775.P1231348197393821198

/-!
# A219776: Number of 5Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 5Xn array.

The programs for A219776, there is no canonical definition to state claims against.
-/

/-! ## A219776.P176539491364320506

`A219773(A167499(3+n))`
-/

namespace A219776.P176539491364320506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (A167499 (3 + n)).toNat

end

end A219776.P176539491364320506

/-! ## A219776.P4512696035801901671

`record[A219773(A027379(n)+8)]`
-/

namespace A219776.P4512696035801901671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (A027379 n + 8).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219776.P4512696035801901671

/-!
# A219777: Number of 6Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 6Xn array.

The programs for A219777, there is no canonical definition to state claims against.
-/

/-! ## A219777.P14813758377838921338

`A219773(A166136(n+4))`
-/

namespace A219777.P14813758377838921338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (A166136 (n + 4)).toNat

end

end A219777.P14813758377838921338

/-!
# A219778: Number of 7Xn arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 7Xn array.

The programs for A219778, there is no canonical definition to state claims against.
-/

/-! ## A219778.P2579287243613026387

`A219773(A056119(n)+28)`
-/

namespace A219778.P2579287243613026387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219773 (A056119 n + 28).toNat

end

end A219778.P2579287243613026387

/-!
# A219779: 1 = Sum_{n>=0} a(n) * x^n * (1 - (n+1)*x)^3.

The programs for A219779, the canonical program `A219779.P17941574152578123328` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219779 has offset 0).

The definition of A219779 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219779.P17941574152578123328

`3*n*a(n-1)-3*(n-1)²*a(n-2)+(n-2)^3*a(n-3)` with `a(0)=1, a(1)=3, a(2)=15`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219779

/-- `3*n*a(n-1)-3*(n-1)²*a(n-2)+(n-2)^3*a(n-3)` -/
def P17941574152578123328.Spec : Prop :=
  ∀ n, P17941574152578123328.a n = A219779 n

theorem P17941574152578123328.correct : P17941574152578123328.Spec := by
  intro n
  simp only [A219779]

end A219779

/-!
# A219780: 1 = Sum_{n>=0} a(n) * x^n * (1 - (n+1)*x)^4.

The programs for A219780, there is no canonical definition to state claims against.
-/

/-! ## A219780.P14153444013112540187

`∑[∑[A000062(A060468(n))]]`
-/

namespace A219780.P14153444013112540187
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000062 (A060468 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219780.P14153444013112540187

/-!
# A219785: Primes not neighboring an 11-smooth number.

The programs for A219785, there is no canonical definition to state claims against.
-/

/-! ## A219785.P15409418408860000102

`A093922(A025322(n+1)+1)`
-/

namespace A219785.P15409418408860000102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093922 (A025322 (n + 1) + 1).toNat

end

end A219785.P15409418408860000102

/-!
# A219786: Least number such that there are n-1 composite numbers between n+1 and a(n) (both inclusive).

The programs for A219786, there is no canonical definition to state claims against.
-/

/-! ## A219786.P813296512679003719

`A018252(∑[(2%∏{e}[n+2, #+1])!]+1)`
-/

namespace A219786.P813296512679003719
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (2 % (∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219786.P813296512679003719

/-! ## A219786.P17732115252166089907

`A141468(A171511(n+3))`
-/

namespace A219786.P17732115252166089907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (A171511 (n + 3)).toNat

end

end A219786.P17732115252166089907

/-! ## A219786.P18383985522744712675

`A002808(A171511(n+3)-2)`
-/

namespace A219786.P18383985522744712675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (A171511 (n + 3) - 2).toNat

end

end A219786.P18383985522744712675

/-!
# A219787: Least number such that in the interval [n+1, a(n)] there are n integers b(i) with i | b(i) for i = 1 to n.

The programs for A219787, there is no canonical definition to state claims against.
-/

/-! ## A219787.P6417501675946927672

`A390246(1+n)+n`
-/

namespace A219787.P6417501675946927672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390246 (1 + n) + (n : ℤ)

end

end A219787.P6417501675946927672

/-!
# A219788: Consider the succession rule (x, y, z) -> (z, y+z, x+y+z). Sequence gives z values starting at (0, 1, 2).

The programs for A219788, the canonical program `A219788.P7710788993451539248` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219788 has offset 1).

The definition of A219788 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219788.P4659989372328892103

`ogf((2-x)/(1-2x-x^2+x^3))`
-/

namespace A219788.P4659989372328892103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1] [1, -2, -1, 1] n

end

end A219788.P4659989372328892103

namespace A219788

/-- `ogf((2-x)/(1-2x-x^2+x^3))` -/
def P4659989372328892103.Spec : Prop :=
  ∀ n, P4659989372328892103.a n = A219788 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4659989372328892103.correct : P4659989372328892103.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219788, Nat.add_sub_cancel, A219788.P4659989372328892103.a, A219788.P7710788993451539248.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A219788

/-! ## A219788.P7710788993451539248

`2*a(n-1)+a(n-2)-a(n-3)` with `a(0)=2, a(1)=3, a(2)=8`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219788

/-- `2*a(n-1)+a(n-2)-a(n-3)` -/
def P7710788993451539248.Spec : Prop :=
  ∀ n, P7710788993451539248.a n = A219788 (n + 1)

theorem P7710788993451539248.correct : P7710788993451539248.Spec := by
  intro n
  simp only [A219788, Nat.add_sub_cancel]

end A219788

/-! ## A219788.P16617136891242986259

`2*A006054(n+2)-A006054(n+1)`
-/

namespace A219788.P16617136891242986259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006054 (n + 2) - A006054 (n + 1)

end

end A219788.P16617136891242986259

namespace A219788

/-- `2*A006054(n+2)-A006054(n+1)` -/
def P16617136891242986259.Spec : Prop :=
  ∀ n, P16617136891242986259.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16617136891242986259.correct : P16617136891242986259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P16617136891242986259.a, A219788.P7710788993451539248.a] [A006054, A006054.P6995981439893481194.a]

end A219788

/-! ## A219788.P15620210994134984914

`Δ[A006356(n)]`
-/

namespace A219788.P15620210994134984914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006356 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219788.P15620210994134984914

namespace A219788

/-- `Δ[A006356(n)]` -/
def P15620210994134984914.Spec : Prop :=
  ∀ n, P15620210994134984914.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15620210994134984914.correct : P15620210994134984914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P15620210994134984914.f1, A219788.P15620210994134984914.a, A219788.P7710788993451539248.a] [A006356, A006356.P9763101395776818287.a]

end A219788

/-! ## A219788.P12242674536377408012

`Δ[record[A120771(n)]]`
-/

namespace A219788.P12242674536377408012
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120771 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219788.P12242674536377408012

namespace A219788

/-- `Δ[record[A120771(n)]]` -/
def P12242674536377408012.Spec : Prop :=
  ∀ n, P12242674536377408012.a n = A219788 (n + 1)

end A219788

/-! ## A219788.P15686967992913712246

`Δ[record[A370377(n)]]`
-/

namespace A219788.P15686967992913712246
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370377 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219788.P15686967992913712246

namespace A219788

/-- `Δ[record[A370377(n)]]` -/
def P15686967992913712246.Spec : Prop :=
  ∀ n, P15686967992913712246.a n = A219788 (n + 1)

end A219788

/-! ## A219788.P16362793975687364576

`Δ[A052949(n+1)]`
-/

namespace A219788.P16362793975687364576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052949 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219788.P16362793975687364576

namespace A219788

/-- `Δ[A052949(n+1)]` -/
def P16362793975687364576.Spec : Prop :=
  ∀ n, P16362793975687364576.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16362793975687364576.correct : P16362793975687364576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P16362793975687364576.f1, A219788.P16362793975687364576.a, A219788.P7710788993451539248.a] [A052949, A052949.P8385732411221850163.a]

end A219788

/-! ## A219788.P8644364564410106216

`Δ[A077998(n+1)]`
-/

namespace A219788.P8644364564410106216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077998 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219788.P8644364564410106216

namespace A219788

/-- `Δ[A077998(n+1)]` -/
def P8644364564410106216.Spec : Prop :=
  ∀ n, P8644364564410106216.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8644364564410106216.correct : P8644364564410106216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P8644364564410106216.f1, A219788.P8644364564410106216.a, A219788.P7710788993451539248.a] [A077998, A077998.P10353918802167166776.a]

end A219788

/-! ## A219788.P15780835066345245223

`Δ[A106803(n+2)]`
-/

namespace A219788.P15780835066345245223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106803 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219788.P15780835066345245223

namespace A219788

/-- `Δ[A106803(n+2)]` -/
def P15780835066345245223.Spec : Prop :=
  ∀ n, P15780835066345245223.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15780835066345245223.correct : P15780835066345245223.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P15780835066345245223.f1, A219788.P15780835066345245223.a, A219788.P7710788993451539248.a] [A106803, A106803.P6931847788555504054.a]

end A219788

/-! ## A219788.P5715129529666963777

`Δ[record[A187068(2*n)]]`
-/

namespace A219788.P5715129529666963777
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187068 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219788.P5715129529666963777

namespace A219788

/-- `Δ[record[A187068(2*n)]]` -/
def P5715129529666963777.Spec : Prop :=
  ∀ n, P5715129529666963777.a n = A219788 (n + 1)

end A219788

/-! ## A219788.P17360580397609664713

`Δ[A038196(2*(n+1))]`
-/

namespace A219788.P17360580397609664713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038196 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219788.P17360580397609664713

namespace A219788

/-- `Δ[A038196(2*(n+1))]` -/
def P17360580397609664713.Spec : Prop :=
  ∀ n, P17360580397609664713.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17360580397609664713.correct : P17360580397609664713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P17360580397609664713.f1, A219788.P17360580397609664713.a, A219788.P7710788993451539248.a] [A038196, A038196.P11643554112437182655.a]

end A219788

/-! ## A219788.P4697421427035845811

`Δ[A120771(3*(n+1))]`
-/

namespace A219788.P4697421427035845811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120771 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219788.P4697421427035845811

namespace A219788

/-- `Δ[A120771(3*(n+1))]` -/
def P4697421427035845811.Spec : Prop :=
  ∀ n, P4697421427035845811.a n = A219788 (n + 1)

end A219788

/-! ## A219788.P11774315462785183190

`Δ[A187070(2*(n+2))]`
-/

namespace A219788.P11774315462785183190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187070 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219788.P11774315462785183190

namespace A219788

/-- `Δ[A187070(2*(n+2))]` -/
def P11774315462785183190.Spec : Prop :=
  ∀ n, P11774315462785183190.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11774315462785183190.correct : P11774315462785183190.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P11774315462785183190.f1, A219788.P11774315462785183190.a, A219788.P7710788993451539248.a] [A187070, A187070.P4477383099436312150.a]

end A219788

/-! ## A219788.P7243601163642784183

`Δ[A187068(2*(n+3))]`
-/

namespace A219788.P7243601163642784183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187068 (2 * (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219788.P7243601163642784183

namespace A219788

/-- `Δ[A187068(2*(n+3))]` -/
def P7243601163642784183.Spec : Prop :=
  ∀ n, P7243601163642784183.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7243601163642784183.correct : P7243601163642784183.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P7243601163642784183.f1, A219788.P7243601163642784183.a, A219788.P7710788993451539248.a] [A187068, A187068.P6219689814955623179.a]

end A219788

/-! ## A219788.P15646259022465202359

`A106805(n+1)-a(n-1)` with `a(0)=2`
-/

namespace A219788.P15646259022465202359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A106805 (n + 1) - a (n - 1)

end

end A219788.P15646259022465202359

namespace A219788

/-- `A106805(n+1)-a(n-1)` -/
def P15646259022465202359.Spec : Prop :=
  ∀ n, P15646259022465202359.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15646259022465202359.correct : P15646259022465202359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P15646259022465202359.a, A219788.P7710788993451539248.a] [A106805, A106805.P10230369565004288492.a]

end A219788

/-! ## A219788.P12997969441204474784

`A006054(n+3)-a(n-1)` with `a(0)=2`
-/

namespace A219788.P12997969441204474784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A006054 (n + 3) - a (n - 1)

end

end A219788.P12997969441204474784

namespace A219788

/-- `A006054(n+3)-a(n-1)` -/
def P12997969441204474784.Spec : Prop :=
  ∀ n, P12997969441204474784.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12997969441204474784.correct : P12997969441204474784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P12997969441204474784.a, A219788.P7710788993451539248.a] [A006054, A006054.P6995981439893481194.a]

end A219788

/-! ## A219788.P11614448290429176021

`A106805(n)+A077998(n)`
-/

namespace A219788.P11614448290429176021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106805 n + A077998 n

end

end A219788.P11614448290429176021

namespace A219788

/-- `A106805(n)+A077998(n)` -/
def P11614448290429176021.Spec : Prop :=
  ∀ n, P11614448290429176021.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11614448290429176021.correct : P11614448290429176021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P11614448290429176021.a, A219788.P7710788993451539248.a] [A077998, A077998.P10353918802167166776.a, A106805, A106805.P10230369565004288492.a]

end A219788

/-! ## A219788.P13478191533124908103

`A124400(n+1)+A033999(n)`
-/

namespace A219788.P13478191533124908103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124400 (n + 1) + A033999 n

end

end A219788.P13478191533124908103

namespace A219788

/-- `A124400(n+1)+A033999(n)` -/
def P13478191533124908103.Spec : Prop :=
  ∀ n, P13478191533124908103.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13478191533124908103.correct : P13478191533124908103.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P13478191533124908103.a, A219788.P7710788993451539248.a] [A033999, A033999.P17703899380244199787.a, A124400, A124400.P17438814844429360264.a]

end A219788

/-! ## A219788.P8039538177365061691

`A106805(n)+A106803(n+1)`
-/

namespace A219788.P8039538177365061691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106805 n + A106803 (n + 1)

end

end A219788.P8039538177365061691

namespace A219788

/-- `A106805(n)+A106803(n+1)` -/
def P8039538177365061691.Spec : Prop :=
  ∀ n, P8039538177365061691.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8039538177365061691.correct : P8039538177365061691.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P8039538177365061691.a, A219788.P7710788993451539248.a] [A106803, A106803.P6931847788555504054.a, A106805, A106805.P10230369565004288492.a]

end A219788

/-! ## A219788.P5461027765559404931

`A006356(n+1)-A006356(n)`
-/

namespace A219788.P5461027765559404931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006356 (n + 1) - A006356 n

end

end A219788.P5461027765559404931

namespace A219788

/-- `A006356(n+1)-A006356(n)` -/
def P5461027765559404931.Spec : Prop :=
  ∀ n, P5461027765559404931.a n = A219788 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5461027765559404931.correct : P5461027765559404931.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219788] [A219788.P5461027765559404931.a, A219788.P7710788993451539248.a] [A006356, A006356.P9763101395776818287.a]

end A219788

/-!
# A219789: Least prime in the form x*y-1 with x > 0, y > 0 and x + y = n > 3.

The programs for A219789, there is no canonical definition to state claims against.
-/

/-! ## A219789.P5861792659207278643

`A347904(∑[n]+1)`
-/

namespace A219789.P5861792659207278643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347904 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219789.P5861792659207278643

/-! ## A219789.P16456972668244558782

`A050921(n+1)-A173453(A347646(n))`
-/

namespace A219789.P16456972668244558782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050921 (n + 1) - A173453 (A347646 n).toNat

end

end A219789.P16456972668244558782

/-!
# A219790: Smallest prime not neighboring a prime(n)-smooth number.

The programs for A219790, there is no canonical definition to state claims against.
-/

/-! ## A219790.P15764729736104823540

`A138152(A111490(2*n+3)-1)`
-/

namespace A219790.P15764729736104823540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138152 (A111490 (2 * n + 3) - 1).toNat

end

end A219790.P15764729736104823540

/-! ## A219790.P6365050122713636296

`A383099(A383099(3*(n+1))+A024619(n+1))`
-/

namespace A219790.P6365050122713636296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383099 (A383099 (3 * (n + 1)) + A024619 (n + 1)).toNat

end

end A219790.P6365050122713636296

/-! ## A219790.P10463303968075722059

`A095313(A272668(3*n+4)+A095313(n+1))`
-/

namespace A219790.P10463303968075722059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095313 (A272668 (3 * n + 4) + A095313 (n + 1)).toNat

end

end A219790.P10463303968075722059

/-!
# A219791: Number of ways to write n=x+y (0<x<=y) with (xy)^2+1 prime.

The programs for A219791, there is no canonical definition to state claims against.
-/

/-! ## A219791.P13241076394028039076

`A081603(∑[A321440(A065186(n+1))]²)`
-/

namespace A219791.P13241076394028039076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321440 (A065186 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081603 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2).toNat

end

end A219791.P13241076394028039076

/-!
# A219792: Least k such that phi(k) = lambda(n), or 0 if there is no such k.

The programs for A219792, there is no canonical definition to state claims against.
-/

/-! ## A219792.P5652008507111291282

`A049283(A002322(n+1))`
-/

namespace A219792.P5652008507111291282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049283 (A002322 (n + 1)).toNat

end

end A219792.P5652008507111291282

/-! ## A219792.P5712970865086638833

`A001511(A289625(n+1))`
-/

namespace A219792.P5712970865086638833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A289625 (n + 1)).toNat

end

end A219792.P5712970865086638833

/-!
# A219793: Least k such that phi(n) = lambda(k), or 0 if there is no such k.

The programs for A219793, there is no canonical definition to state claims against.
-/

/-! ## A219793.P6430994532844865411

`A141162(n-∑{#}[n, 1-floor(1/gcd(n+1, #))]+1)`
-/

namespace A219793.P6430994532844865411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141162 ((n : ℤ) - ∑ k ∈ Finset.range (f1 n + 1), (1 - ⌊1 / (Nat.gcd (n + 1) k : ℚ)⌋) + 1).toNat

end

end A219793.P6430994532844865411

/-!
# A219794: First differences of 5-smooth numbers (A051037).

The programs for A219794, there is no canonical definition to state claims against.
-/

/-! ## A219794.P16254864702642283039

`A051037(n+2)-A051037(n+1)`
-/

namespace A219794.P16254864702642283039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (n + 2) - A051037 (n + 1)

end

end A219794.P16254864702642283039

/-! ## A219794.P7798594015950054404

`Δ[A051037(1+n)]`
-/

namespace A219794.P7798594015950054404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219794.P7798594015950054404

/-! ## A219794.P16059978618132655334

`Δ[A080193(1+n)/5]`
-/

namespace A219794.P16059978618132655334
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080193 (1 + n) : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219794.P16059978618132655334

/-! ## A219794.P16590735523251377527

`Δ[A143207(1+n)/30]`
-/

namespace A219794.P16590735523251377527
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143207 (1 + n) : ℚ) / 30

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219794.P16590735523251377527

/-! ## A219794.P2127443544067422407

`Δ[A108651(1+n)/8]`
-/

namespace A219794.P2127443544067422407
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108651 (1 + n) : ℚ) / 8

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219794.P2127443544067422407

/-! ## A219794.P3754350385754548916

`Δ[∩[A002473(n+1), A068095(n+1)]]`
-/

namespace A219794.P3754350385754548916
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068095 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A219794.P3754350385754548916

/-! ## A219794.P5394171084906330960

`Δ[fp[A379005(n+1)]]`
-/

namespace A219794.P5394171084906330960
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379005 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A219794.P5394171084906330960

/-! ## A219794.P15475242482624952927

`Δ[lt[A006530(n+1), 6]]`
-/

namespace A219794.P15475242482624952927
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A219794.P15475242482624952927

/-! ## A219794.P7859124699660315972

`Δ[lt[A061395(n+1)-2, 2]]`
-/

namespace A219794.P7859124699660315972
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (n + 1) - 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A219794.P7859124699660315972

/-! ## A219794.P17974393555684550581

`A076536(Δ[A108651(n+1)])`
-/

namespace A219794.P17974393555684550581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108651 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076536 (f1 (n + 1) - f1 n).toNat

end

end A219794.P17974393555684550581

/-! ## A219794.P1525388542136638070

`Δ[lt[A332881(n+1), 6]]`
-/

namespace A219794.P1525388542136638070
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332881 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A219794.P1525388542136638070

/-! ## A219794.P14683261025936832754

`Δ[lt[A332899(n+1), 4]]`
-/

namespace A219794.P14683261025936832754
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332899 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A219794.P14683261025936832754

/-! ## A219794.P3256109577470779297

`runs[A071520(n+1)]`
-/

namespace A219794.P3256109577470779297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071520 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A219794.P3256109577470779297

/-! ## A219794.P8765033064317228394

`runs[A165704(n+1)]`
-/

namespace A219794.P8765033064317228394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165704 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A219794.P8765033064317228394

/-! ## A219794.P6495301293879727588

`Δ[eq[2, A141256(n)]]`
-/

namespace A219794.P6495301293879727588
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141256 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A219794.P6495301293879727588

/-! ## A219794.P11888229058935882187

`Δ[record[A228732(n+1)]]`
-/

namespace A219794.P11888229058935882187
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228732 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219794.P11888229058935882187

/-! ## A219794.P2954984445619635351

`Δ[record[A355582(n+1)]]`
-/

namespace A219794.P2954984445619635351
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355582 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219794.P2954984445619635351

/-! ## A219794.P5575424637927839076

`Δ[A052126(A080193(n+1))]`
-/

namespace A219794.P5575424637927839076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (A080193 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219794.P5575424637927839076

/-!
# A219795: Sum of the absolute values of the antidiagonals of the triangle A135929(n) companion. See the comment.

The programs for A219795, there is no canonical definition to state claims against.
-/

/-! ## A219795.P13340369682503181677

`A219865(n-1)+a(n-1)` with `a(0)=2`
-/

namespace A219795.P13340369682503181677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A219865 (n - 1) + a (n - 1)

end

end A219795.P13340369682503181677

/-!
# A219796: Number of n X n arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 n X n array.

The programs for A219796, there is no canonical definition to state claims against.
-/

/-! ## A219796.P16189427060493449821

`A219802(∑[4*n]+1)`
-/

namespace A219796.P16189427060493449821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219802 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219796.P16189427060493449821

/-!
# A219797: Number of nX3 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 nX3 array.

The programs for A219797, there is no canonical definition to state claims against.
-/

/-! ## A219797.P5803627266352741470

`A219802(∑[n+3]+1)`
-/

namespace A219797.P5803627266352741470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219802 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219797.P5803627266352741470

/-!
# A219798: Number of nX4 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 nX4 array.

The programs for A219798, there is no canonical definition to state claims against.
-/

/-! ## A219798.P3734675104318373525

`A219802(3+∑[n+4])`
-/

namespace A219798.P3734675104318373525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219802 (3 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219798.P3734675104318373525

/-!
# A219799: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and nonincreasing columns, 0..3 nX5 array.

The programs for A219799, there is no canonical definition to state claims against.
-/

/-! ## A219799.P7958253463578158281

`A219802(Δ[A264443(n)])`
-/

namespace A219799.P7958253463578158281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219802 (f1 (n + 1) - f1 n).toNat

end

end A219799.P7958253463578158281

