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
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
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
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A161500: Primes dividing some member of A073833.

The programs for A161500, there is no canonical definition to state claims against.
-/

/-! ## A161500.P3841063576889812803

`record[p?[A114327(A107143(n+1))]]`
-/

namespace A161500.P3841063576889812803
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114327 (A107143 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161500.P3841063576889812803

/-! ## A161500.P17995091788848310282

`∩[A255737(n), A343591(n+1)]`
-/

namespace A161500.P17995091788848310282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255737 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161500.P17995091788848310282

/-!
# A161501: a(n) is the smallest positive integer that is a palindrome when represented in binary, and is made by appending some number (zero or more) of binary digits on the right of n's binary representation.

The programs for A161501, there is no canonical definition to state claims against.
-/

/-! ## A161501.P5793006893427494173

`A145800(A077741(n+1)*A261913(n))`
-/

namespace A161501.P5793006893427494173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145800 (A077741 (n + 1) * A261913 n).toNat

end

end A161501.P5793006893427494173

/-! ## A161501.P9040246916338299093

`A210709(A008578(n+1))+A145800(n+1)`
-/

namespace A161501.P9040246916338299093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210709 (A008578 (n + 1)).toNat + A145800 (n + 1)

end

end A161501.P9040246916338299093

/-! ## A161501.P13871641515219871935

`A210709(A276498(n+2))+A145800(n+1)`
-/

namespace A161501.P13871641515219871935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210709 (A276498 (n + 2)).toNat + A145800 (n + 1)

end

end A161501.P13871641515219871935

/-!
# A161502: a(n) is the smallest number of binary digits that when appended to the right side of the binary representation of n, forms a binary palindrome.

The programs for A161502, there is no canonical definition to state claims against.
-/

/-! ## A161502.P211905535454291099

`floor(log2(A161501(n+1)/(n+1)))`
-/

namespace A161502.P211905535454291099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 ((A161501 (n + 1) : ℚ) / (n + 1 : ℚ) : ℝ)⌋

end

end A161502.P211905535454291099

/-! ## A161502.P3652835186026989512

`A007814(floor(A161501(n+1)/(n+1)))`
-/

namespace A161502.P3652835186026989512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 ⌊(A161501 (n + 1) : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A161502.P3652835186026989512

/-! ## A161502.P12534356428137634099

`A056239(floor(A161501(n+1)/(n+1)))`
-/

namespace A161502.P12534356428137634099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 ⌊(A161501 (n + 1) : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A161502.P12534356428137634099

/-! ## A161502.P10131777528963631740

`A062799(floor(A161501(n+1)/(n+1)))`
-/

namespace A161502.P10131777528963631740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062799 ⌊(A161501 (n + 1) : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A161502.P10131777528963631740

/-! ## A161502.P18016418144025235005

`A000523(A161501(n+1))-A000523(n+1)`
-/

namespace A161502.P18016418144025235005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A161501 (n + 1)).toNat - A000523 (n + 1)

end

end A161502.P18016418144025235005

/-! ## A161502.P4132597539625921038

`A070939(A161501(n+1))-A070939(n+1)`
-/

namespace A161502.P4132597539625921038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A161501 (n + 1)).toNat - A070939 (n + 1)

end

end A161502.P4132597539625921038

/-! ## A161502.P4593252719699879511

`A070939(A161501(C(n+1, n)))%A070939(n+1)`
-/

namespace A161502.P4593252719699879511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070939 (A161501 (Nat.choose (n + 1) n)).toNat) (A070939 (n + 1))

end

end A161502.P4593252719699879511

/-! ## A161502.P4785499617412281189

`A070939(A161501(n+1))%A000523(A005408(n+1))`
-/

namespace A161502.P4785499617412281189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070939 (A161501 (n + 1)).toNat) (A000523 (A005408 (n + 1)).toNat)

end

end A161502.P4785499617412281189

/-!
# A161503: a(n) = NextPrime(n^n) - PrevPrime(n^n).

The programs for A161503, there is no canonical definition to state claims against.
-/

/-! ## A161503.P14876184718425767614

`A074966(n+2)+A074967(n+2)`
-/

namespace A161503.P14876184718425767614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074966 (n + 2) + A074967 (n + 2)

end

end A161503.P14876184718425767614

/-! ## A161503.P5172406897309552495

`A098682(n+2)-A098681(n+2)`
-/

namespace A161503.P5172406897309552495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098682 (n + 2) - A098681 (n + 2)

end

end A161503.P5172406897309552495

/-! ## A161503.P1779780058624141174

`A074966(n+2)+A074966(n+2)+2*A333184(n+2)`
-/

namespace A161503.P1779780058624141174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074966 (n + 2) + (A074966 (n + 2) + 2 * A333184 (n + 2))

end

end A161503.P1779780058624141174

/-! ## A161503.P9218423304362831131

`2*(A074967(n+2)-A333184(n+2))`
-/

namespace A161503.P9218423304362831131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A074967 (n + 2) - A333184 (n + 2))

end

end A161503.P9218423304362831131

/-! ## A161503.P1874357102611390801

`A317440(A074967(n+2)-A333184(n+2))`
-/

namespace A161503.P1874357102611390801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (A074967 (n + 2) - A333184 (n + 2)).toNat

end

end A161503.P1874357102611390801

/-! ## A161503.P3289831704284474944

`A004277(A074967(n+2)-A333184(n+2))`
-/

namespace A161503.P3289831704284474944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A074967 (n + 2) - A333184 (n + 2)).toNat

end

end A161503.P3289831704284474944

/-! ## A161503.P16622966705535320708

`A005843(A074967(n+2)-A333184(n+2))`
-/

namespace A161503.P16622966705535320708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A074967 (n + 2) - A333184 (n + 2)).toNat

end

end A161503.P16622966705535320708

/-! ## A161503.P17862607181971559743

`A098682(A020725(n+1))%A098681(n+2)`
-/

namespace A161503.P17862607181971559743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A098682 (A020725 (n + 1)).toNat) (A098681 (n + 2))

end

end A161503.P17862607181971559743

/-!
# A161504: Primes congruent to {1, 2, 10, 11, 19, 20} mod 21.

The programs for A161504, the canonical program `A161504.P6427745028966693470` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161504 has offset 1).

The definition of A161504 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3471 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161504.P6427745028966693470

`p?[A063214(n+1)+A063213(n+1)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A161504

/-- `p?[A063214(n+1)+A063213(n+1)]` -/
def P6427745028966693470.Spec : Prop :=
  ∀ n, P6427745028966693470.a n = A161504 (n + 1)

theorem P6427745028966693470.correct : P6427745028966693470.Spec := by
  intro n
  simp only [A161504, Nat.add_sub_cancel]

end A161504

/-! ## A161504.P1289155827912601651

`p?[A185048(n+1)+A054966(n+1)]`
-/

namespace A161504.P1289155827912601651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185048 (n + 1) + A054966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161504.P1289155827912601651

namespace A161504

/-- `p?[A185048(n+1)+A054966(n+1)]` -/
def P1289155827912601651.Spec : Prop :=
  ∀ n, P1289155827912601651.a n = A161504 (n + 1)

end A161504

/-! ## A161504.P9749314813706599844

`p?[6*A004523(A008620(n))+n]`
-/

namespace A161504.P9749314813706599844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A004523 (A008620 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161504.P9749314813706599844

namespace A161504

/-- `p?[6*A004523(A008620(n))+n]` -/
def P9749314813706599844.Spec : Prop :=
  ∀ n, P9749314813706599844.a n = A161504 (n + 1)

end A161504

/-! ## A161504.P14225082046008200356

`p?[A109613(A008619(n))+A047446(n+1)]`
-/

namespace A161504.P14225082046008200356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (A008619 n).toNat + A047446 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161504.P14225082046008200356

namespace A161504

/-- `p?[A109613(A008619(n))+A047446(n+1)]` -/
def P14225082046008200356.Spec : Prop :=
  ∀ n, P14225082046008200356.a n = A161504 (n + 1)

end A161504

/-! ## A161504.P10405305375965092517

`p?[A008458(A265187(n+1))-A008706(n)]`
-/

namespace A161504.P10405305375965092517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A265187 (n + 1)).toNat - A008706 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161504.P10405305375965092517

namespace A161504

/-- `p?[A008458(A265187(n+1))-A008706(n)]` -/
def P10405305375965092517.Spec : Prop :=
  ∀ n, P10405305375965092517.a n = A161504 (n + 1)

end A161504

/-! ## A161504.P10679718439492996468

`p?[A301710(A047263(n+1))-A301293(n)]`
-/

namespace A161504.P10679718439492996468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301710 (A047263 (n + 1)).toNat - A301293 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161504.P10679718439492996468

namespace A161504

/-- `p?[A301710(A047263(n+1))-A301293(n)]` -/
def P10679718439492996468.Spec : Prop :=
  ∀ n, P10679718439492996468.a n = A161504 (n + 1)

end A161504

/-! ## A161504.P16311644302096077919

`p?[A287394(A093390(3*(n+1)))+A092038(n+1)]`
-/

namespace A161504.P16311644302096077919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287394 (A093390 (3 * (n + 1))).toNat + A092038 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161504.P16311644302096077919

namespace A161504

/-- `p?[A287394(A093390(3*(n+1)))+A092038(n+1)]` -/
def P16311644302096077919.Spec : Prop :=
  ∀ n, P16311644302096077919.a n = A161504 (n + 1)

end A161504

/-!
# A161505: Primes congruent to {1, 7, 8, 25, 26, 32} mod 33.

The programs for A161505, the canonical program `A161505.P14222485162780523660` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161505 has offset 1).

The definition of A161505 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2163 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161505.P14222485162780523660

`p?[∑[gcd(18, A005899(n))]]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A161505

/-- `p?[∑[gcd(18, A005899(n))]]` -/
def P14222485162780523660.Spec : Prop :=
  ∀ n, (P14222485162780523660.a n : ℤ) = A161505 (n + 1)

theorem P14222485162780523660.correct : P14222485162780523660.Spec := by
  intro n
  simp only [A161505, Nat.add_sub_cancel]

end A161505

/-! ## A161505.P6031581227344946139

`p?[∑[A010139(A047410(n+1))]]`
-/

namespace A161505.P6031581227344946139
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010139 (A047410 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161505.P6031581227344946139

namespace A161505

/-- `p?[∑[A010139(A047410(n+1))]]` -/
def P6031581227344946139.Spec : Prop :=
  ∀ n, P6031581227344946139.a n = A161505 (n + 1)

end A161505

/-!
# A161506: Number of divisors of n that are greater than phi(n)/2, where phi is Euler's totient function.

The programs for A161506, there is no canonical definition to state claims against.
-/

/-! ## A161506.P13117080688881863357

`A227481(2*(n+1))*A227481(A227481(A326589(n)))`
-/

namespace A161506.P13117080688881863357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227481 (2 * (n + 1)) * A227481 (A227481 (A326589 n).toNat).toNat

end

end A161506.P13117080688881863357

/-! ## A161506.P16478731791780640779

`A395811(A354139(n+1))`
-/

namespace A161506.P16478731791780640779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395811 (A354139 (n + 1)).toNat

end

end A161506.P16478731791780640779

/-! ## A161506.P17226904556159584722

`A007862(A301315(n+1))`
-/

namespace A161506.P17226904556159584722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007862 (A301315 (n + 1)).toNat

end

end A161506.P17226904556159584722

/-!
# A161507: First occurrence of n in A161506.

The programs for A161507, there is no canonical definition to state claims against.
-/

/-! ## A161507.P13067969651547433523

`record[A120108(lcm(n, A206706(n)))]`
-/

namespace A161507.P13067969651547433523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120108 (Int.lcm (n : ℤ) (A206706 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161507.P13067969651547433523

/-! ## A161507.P7337774772890416791

`record[A225641(comp[xor(n, 2*n)])]`
-/

namespace A161507.P7337774772890416791
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225641 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161507.P7337774772890416791

/-! ## A161507.P4528608313570626286

`record[A225640(∑[∑{e}[n+1, #]])]`
-/

namespace A161507.P4528608313570626286
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225640 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161507.P4528608313570626286

/-! ## A161507.P4699916961722085433

`record[A046523(A062993(n))]`
-/

namespace A161507.P4699916961722085433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046523 (A062993 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161507.P4699916961722085433

/-!
# A161508: Numbers k such that 2^k-1 has only one primitive prime factor.

The programs for A161508, there is no canonical definition to state claims against.
-/

/-! ## A161508.P5856778973075389842

`eq[1, A086251(1+n)]+1`
-/

namespace A161508.P5856778973075389842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086251 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A161508.P5856778973075389842

/-! ## A161508.P198299311657050112

`eq[2, A063982(n+1)]+1`
-/

namespace A161508.P198299311657050112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063982 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A161508.P198299311657050112

/-! ## A161508.P1285091107477068820

`eq[2, sqrt(a(A086251(n)))]` with `a(0)=0, a(1)=4`
-/

namespace A161508.P1285091107477068820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℝ := SequenceMachineLib.rec [0, 4] fun n f2 =>
  Real.sqrt (f2 (A086251 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) = f2 j) n

end

end A161508.P1285091107477068820

/-! ## A161508.P11749469992104474516

`eq[1, A086251(A028310(n))]`
-/

namespace A161508.P11749469992104474516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086251 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P11749469992104474516

/-! ## A161508.P1249989774673826763

`A020725(eq[1, A086251(n+1)])`
-/

namespace A161508.P1249989774673826763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A161508.P1249989774673826763

/-! ## A161508.P1582481219327388023

`eq[2, A002378(a(A086251(n)))]` with `a(0)=0, a(1)=1`
-/

namespace A161508.P1582481219327388023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  A002378 (f2 (A086251 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P1582481219327388023

/-! ## A161508.P11766521946545674603

`eq[1, A046800(a(A086251(n)))]` with `a(0)=0, a(1)=2`
-/

namespace A161508.P11766521946545674603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f2 =>
  A046800 (f2 (A086251 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P11766521946545674603

/-! ## A161508.P6323648872083107077

`eq[2, A055010(a(A086251(n)))]` with `a(0)=0, a(1)=1`
-/

namespace A161508.P6323648872083107077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  A055010 (f2 (A086251 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P6323648872083107077

/-! ## A161508.P10775846731705116636

`eq[2, A000045(a(A086251(n)))]` with `a(0)=0, a(1)=3`
-/

namespace A161508.P10775846731705116636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f2 =>
  A000045 (f2 (A086251 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P10775846731705116636

/-! ## A161508.P9069700179699936052

`eq[2, A000010(a(A086251(n)))]` with `a(0)=1, a(1)=3`
-/

namespace A161508.P9069700179699936052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  A000010 (f2 (A086251 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P9069700179699936052

/-! ## A161508.P3553342440582456137

`eq[2, A000040(a(A086251(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A161508.P3553342440582456137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000040 (f2 (A086251 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P3553342440582456137

/-! ## A161508.P17990557963586712023

`eq[2, A000043(a(A086251(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A161508.P17990557963586712023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000043 (f2 (A086251 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P17990557963586712023

/-! ## A161508.P5241985155436380982

`eq[2, A000079(a(A086251(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A161508.P5241985155436380982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000079 (f2 (A086251 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P5241985155436380982

/-! ## A161508.P1358339108547420030

`eq[2, A000124(a(A086251(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A161508.P1358339108547420030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000124 (f2 (A086251 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P1358339108547420030

/-! ## A161508.P12609506655602303080

`eq[2, A000125(a(A086251(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A161508.P12609506655602303080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A000125 (f2 (A086251 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P12609506655602303080

/-! ## A161508.P4813469725961683021

`eq[2, A007318(a(A086251(n)))]` with `a(0)=0, a(1)=4`
-/

namespace A161508.P4813469725961683021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n f2 =>
  A007318 (f2 (A086251 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P4813469725961683021

/-! ## A161508.P8865364277292241721

`eq[2, A129693(a(A086251(n)))]` with `a(0)=3, a(1)=1`
-/

namespace A161508.P8865364277292241721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n f2 =>
  A129693 (f2 (A086251 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161508.P8865364277292241721

/-!
# A161509: The unique primitive prime factor of 2^n-1 for the n in A161508.

The programs for A161509, there is no canonical definition to state claims against.
-/

/-! ## A161509.P18131360429582014638

`A112927(A161508(1+n))`
-/

namespace A161509.P18131360429582014638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112927 (A161508 (1 + n)).toNat

end

end A161509.P18131360429582014638

/-! ## A161509.P1096823939137371255

`A097406(A161508(n+1))`
-/

namespace A161509.P1096823939137371255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097406 (A161508 (n + 1)).toNat

end

end A161509.P1096823939137371255

/-! ## A161509.P7754915802133844594

`A064078(A161508(1+n))`
-/

namespace A161509.P7754915802133844594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064078 (A161508 (1 + n)).toNat

end

end A161509.P7754915802133844594

/-! ## A161509.P2130782879032054280

`p?[A064078(n+1)]`
-/

namespace A161509.P2130782879032054280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064078 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161509.P2130782879032054280

/-! ## A161509.P8849424990251220687

`filter[A064078(n+1), A010051(#)]`
-/

namespace A161509.P8849424990251220687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064078 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A161509.P8849424990251220687

/-!
# A161511: Number of 1...0 pairs in the binary representation of 2n.

The programs for A161511, the canonical program `A161511.P16266007976091900386` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161511 has offset 0).

The definition of A161511 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161511.P16266007976091900386

`a(n-A048896(n-1))+1` with `a(0)=0`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A161511

/-- `a(n-A048896(n-1))+1` -/
def P16266007976091900386.Spec : Prop :=
  ∀ n, (P16266007976091900386.a n : ℤ) = A161511 n

theorem P16266007976091900386.correct : P16266007976091900386.Spec := by
  intro n
  simp only [A161511]

end A161511

/-! ## A161511.P16817904193313847430

`A029931(n)-C(A000120(n), 2)`
-/

namespace A161511.P16817904193313847430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 n - (Nat.choose (A000120 n).toNat 2 : ℤ)

end

end A161511.P16817904193313847430

namespace A161511

/-- `A029931(n)-C(A000120(n), 2)` -/
def P16817904193313847430.Spec : Prop :=
  ∀ n, P16817904193313847430.a n = A161511 n

end A161511

/-! ## A161511.P7356601569225384346

`A227183(A006068(n))`
-/

namespace A161511.P7356601569225384346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227183 (A006068 n).toNat

end

end A161511.P7356601569225384346

namespace A161511

/-- `A227183(A006068(n))` -/
def P7356601569225384346.Spec : Prop :=
  ∀ n, P7356601569225384346.a n = A161511 n

end A161511

/-! ## A161511.P10841502950980583007

`A056239(A005940(n+1))`
-/

namespace A161511.P10841502950980583007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A005940 (n + 1)).toNat

end

end A161511.P10841502950980583007

namespace A161511

/-- `A056239(A005940(n+1))` -/
def P10841502950980583007.Spec : Prop :=
  ∀ n, P10841502950980583007.a n = A161511 n

end A161511

/-! ## A161511.P5867319373359799097

`A243503(A163511(n))`
-/

namespace A161511.P5867319373359799097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243503 (A163511 n).toNat

end

end A161511.P5867319373359799097

namespace A161511

/-- `A243503(A163511(n))` -/
def P5867319373359799097.Spec : Prop :=
  ∀ n, P5867319373359799097.a n = A161511 n

end A161511

/-! ## A161511.P18292788655237134724

`a(n-A001316(n)/2)+1` with `a(0)=0`
-/

namespace A161511.P18292788655237134724
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (SequenceMachineLib.roundAway ((n : ℚ) - (A001316 n : ℚ) / 2)).toNat + 1

end

end A161511.P18292788655237134724

namespace A161511

/-- `a(n-A001316(n)/2)+1` -/
def P18292788655237134724.Spec : Prop :=
  ∀ n, (P18292788655237134724.a n : ℤ) = A161511 n

end A161511

/-! ## A161511.P16256440660012297549

`a(floor(n/2))+(n+1)%2*A000120(floor(n/2))+n%2` with `a(0)=0`
-/

namespace A161511.P16256440660012297549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a ⌊(n : ℚ) / 2⌋.toNat + (((n + 1) % 2 : ℕ) : ℤ) * A000120 ⌊(n : ℚ) / 2⌋.toNat + ((n % 2 : ℕ) : ℤ)

end

end A161511.P16256440660012297549

namespace A161511

/-- `a(floor(n/2))+(n+1)%2*A000120(floor(n/2))+n%2` -/
def P16256440660012297549.Spec : Prop :=
  ∀ n, P16256440660012297549.a n = A161511 n

end A161511

/-! ## A161511.P10570508523246252992

`A055941(n)+A000120(n)`
-/

namespace A161511.P10570508523246252992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055941 n + A000120 n

end

end A161511.P10570508523246252992

namespace A161511

/-- `A055941(n)+A000120(n)` -/
def P10570508523246252992.Spec : Prop :=
  ∀ n, P10570508523246252992.a n = A161511 n

/-- Found by the tactic `unfold_references`. -/
theorem P10570508523246252992.correct : P10570508523246252992.Spec := by
  intro n
  simp only [A161511, Nat.add_sub_cancel, A161511.P10570508523246252992.a, A161511.P16266007976091900386.a, A000120, A000120.P2816527436160941581.a, A048896, A048896.P6461019053085857547.a, A055941, A055941.P14455058881262499734.a, A005187, A005187.P3874015513960485494.a, A048881, A048881.P16567064232951496228.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161511

/-! ## A161511.P2442554734286061428

`A326730(n)-A055941(n)`
-/

namespace A161511.P2442554734286061428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326730 n - A055941 n

end

end A161511.P2442554734286061428

namespace A161511

/-- `A326730(n)-A055941(n)` -/
def P2442554734286061428.Spec : Prop :=
  ∀ n, P2442554734286061428.a n = A161511 n

end A161511

/-! ## A161511.P8257070074936643556

`A281392(n)-A359495(n)`
-/

namespace A161511.P8257070074936643556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281392 n - A359495 n

end

end A161511.P8257070074936643556

namespace A161511

/-- `A281392(n)-A359495(n)` -/
def P8257070074936643556.Spec : Prop :=
  ∀ n, P8257070074936643556.a n = A161511 n

end A161511

/-! ## A161511.P12313393349249037179

`A055941(n)+log2(A001316(n))`
-/

namespace A161511.P12313393349249037179
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A055941 n : ℝ) + Real.logb 2 (A001316 n : ℝ)

end

end A161511.P12313393349249037179

namespace A161511

/-- `A055941(n)+log2(A001316(n))` -/
def P12313393349249037179.Spec : Prop :=
  ∀ n, P12313393349249037179.a n = (A161511 n : ℝ)

end A161511

/-! ## A161511.P3744944293463427286

`A023416(n)+a(n%A053644(n))+1` with `a(0)=0`
-/

namespace A161511.P3744944293463427286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A023416 n + (a (Int.tmod (n : ℤ) (A053644 n)).toNat + 1)

end

end A161511.P3744944293463427286

namespace A161511

/-- `A023416(n)+a(n%A053644(n))+1` -/
def P3744944293463427286.Spec : Prop :=
  ∀ n, P3744944293463427286.a n = A161511 n

end A161511

/-! ## A161511.P1440803243864812233

`A029931(n)-A073642(A001316(n)-1)`
-/

namespace A161511.P1440803243864812233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 n - A073642 (A001316 n - 1).toNat

end

end A161511.P1440803243864812233

namespace A161511

/-- `A029931(n)-A073642(A001316(n)-1)` -/
def P1440803243864812233.Spec : Prop :=
  ∀ n, P1440803243864812233.a n = A161511 n

end A161511

/-! ## A161511.P7544575185527956692

`A302039(A252753(n))`
-/

namespace A161511.P7544575185527956692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302039 (A252753 n).toNat

end

end A161511.P7544575185527956692

namespace A161511

/-- `A302039(A252753(n))` -/
def P7544575185527956692.Spec : Prop :=
  ∀ n, P7544575185527956692.a n = A161511 n

end A161511

/-! ## A161511.P10429033622480075001

`A055941(2*n)`
-/

namespace A161511.P10429033622480075001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055941 (2 * n)

end

end A161511.P10429033622480075001

namespace A161511

/-- `A055941(2*n)` -/
def P10429033622480075001.Spec : Prop :=
  ∀ n, P10429033622480075001.a n = A161511 n

end A161511

/-! ## A161511.P1311289767696256176

`A029931(2*n)-A000217(A000120(n))`
-/

namespace A161511.P1311289767696256176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (2 * n) - A000217 (A000120 n).toNat

end

end A161511.P1311289767696256176

namespace A161511

/-- `A029931(2*n)-A000217(A000120(n))` -/
def P1311289767696256176.Spec : Prop :=
  ∀ n, P1311289767696256176.a n = A161511 n

end A161511

/-! ## A161511.P9108538112729736871

`A281392(A030101(2*n+1))-1`
-/

namespace A161511.P9108538112729736871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281392 (A030101 (2 * n + 1)).toNat - 1

end

end A161511.P9108538112729736871

namespace A161511

/-- `A281392(A030101(2*n+1))-1` -/
def P9108538112729736871.Spec : Prop :=
  ∀ n, P9108538112729736871.a n = A161511 n

end A161511

/-! ## A161511.P7827557647649795597

`A227183(A335858(2*n+1))-1`
-/

namespace A161511.P7827557647649795597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227183 (A335858 (2 * n + 1)).toNat - 1

end

end A161511.P7827557647649795597

namespace A161511

/-- `A227183(A335858(2*n+1))-1` -/
def P7827557647649795597.Spec : Prop :=
  ∀ n, P7827557647649795597.a n = A161511 n

end A161511

/-! ## A161511.P15570938320478684908

`A036042(A166277(2*n+1))-1`
-/

namespace A161511.P15570938320478684908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036042 (A166277 (2 * n + 1)).toNat - 1

end

end A161511.P15570938320478684908

namespace A161511

/-- `A036042(A166277(2*n+1))-1` -/
def P15570938320478684908.Spec : Prop :=
  ∀ n, P15570938320478684908.a n = A161511 n

end A161511

/-! ## A161511.P2389578741046395746

`A326844(2*A253565(2*n))`
-/

namespace A161511.P2389578741046395746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326844 (2 * A253565 (2 * n)).toNat

end

end A161511.P2389578741046395746

namespace A161511

/-- `A326844(2*A253565(2*n))` -/
def P2389578741046395746.Spec : Prop :=
  ∀ n, P2389578741046395746.a n = A161511 n

end A161511

/-!
# A161512: Number of reduced words of length n in the Weyl group A_19.

The programs for A161512, there is no canonical definition to state claims against.
-/

/-! ## A161512.P16700600914791482736

`∑[A161499(n)^A241412(A299905(n))]`
-/

namespace A161512.P16700600914791482736
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161499 n : ℚ) ^ (A241412 (A299905 n).toNat : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161512.P16700600914791482736

/-!
# A161513: Number of reduced words of length n in the Weyl group A_20.

The programs for A161513, there is no canonical definition to state claims against.
-/

/-! ## A161513.P13900023699875321849

`∑[A299905(A060540(n+1))+A161512(n)]`
-/

namespace A161513.P13900023699875321849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299905 (A060540 (n + 1)).toNat + A161512 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161513.P13900023699875321849

/-!
# A161514: Number of digits in n-th even perfect number written in base 8.

The programs for A161514, there is no canonical definition to state claims against.
-/

/-! ## A161514.P15340329973306311144

`ceil(A133033(n+1)/3)`
-/

namespace A161514.P15340329973306311144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A133033 (n + 1) : ℚ) / 3⌉

end

end A161514.P15340329973306311144

/-! ## A161514.P2648551692149117251

`round(A061645(n+1)/3)`
-/

namespace A161514.P2648551692149117251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A061645 (n + 1) : ℚ) / 3)

end

end A161514.P2648551692149117251

/-! ## A161514.P12029462456072601656

`round(2/3*A000043(n+1))`
-/

namespace A161514.P12029462456072601656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℚ) / 3 * (A000043 (n + 1) : ℚ))

end

end A161514.P12029462456072601656

/-! ## A161514.P10894392807374775960

`floor(2*A090748(n+1)/3)+1`
-/

namespace A161514.P10894392807374775960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * ((A090748 (n + 1) : ℚ) / 3)⌋ + 1

end

end A161514.P10894392807374775960

/-! ## A161514.P15612727398356861551

`round(2*(A050475(n+1)-1)/3)`
-/

namespace A161514.P15612727398356861551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 * (A050475 (n + 1) - 1) : ℚ) / 3)

end

end A161514.P15612727398356861551

/-!
# A161515: Expansion of q-series Sum_{n >= 0} (-1)^n*q^(n*(n + 1)/2)*(1 - q)*(1 - q^2)*...*(1 - q^n) / ((1 + q)*(1 + q^2)*(1 + q^3)*...*(1 + q^n)).

The programs for A161515, the canonical program `A161515.P8124412261349323049` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161515 has offset 0).

The definition of A161515 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161515.P8124412261349323049

`(-1)^n*A035185(A017077(n))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A161515

/-- `(-1)^n*A035185(A017077(n))` -/
def P8124412261349323049.Spec : Prop :=
  ∀ n, P8124412261349323049.a n = A161515 n

theorem P8124412261349323049.correct : P8124412261349323049.Spec := by
  intro n
  simp only [A161515]

end A161515

/-! ## A161515.P4975857246188051896

`A035185(A017077(n))*A056594(2*n)`
-/

namespace A161515.P4975857246188051896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 (A017077 n).toNat * A056594 (2 * n)

end

end A161515.P4975857246188051896

namespace A161515

/-- `A035185(A017077(n))*A056594(2*n)` -/
def P4975857246188051896.Spec : Prop :=
  ∀ n, P4975857246188051896.a n = A161515 n

end A161515

/-! ## A161515.P13068561337384340664

`A035185(A017077(n))*A164677(2*n+1)`
-/

namespace A161515.P13068561337384340664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 (A017077 n).toNat * A164677 (2 * n + 1)

end

end A161515.P13068561337384340664

namespace A161515

/-- `A035185(A017077(n))*A164677(2*n+1)` -/
def P13068561337384340664.Spec : Prop :=
  ∀ n, P13068561337384340664.a n = A161515 n

end A161515

/-! ## A161515.P2538427257134284084

`A035185(A017077(n))*A087960(n²)`
-/

namespace A161515.P2538427257134284084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 (A017077 n).toNat * A087960 (n ^ 2)

end

end A161515.P2538427257134284084

namespace A161515

/-- `A035185(A017077(n))*A087960(n²)` -/
def P2538427257134284084.Spec : Prop :=
  ∀ n, P2538427257134284084.a n = A161515 n

end A161515

/-! ## A161515.P3527674265911815509

`A035185(A017077(n))*A294254(A034856(n+1))`
-/

namespace A161515.P3527674265911815509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 (A017077 n).toNat * A294254 (A034856 (n + 1)).toNat

end

end A161515.P3527674265911815509

namespace A161515

/-- `A035185(A017077(n))*A294254(A034856(n+1))` -/
def P3527674265911815509.Spec : Prop :=
  ∀ n, P3527674265911815509.a n = A161515 n

end A161515

/-! ## A161515.P5714773193730415847

`A035185(A139609(3*n)+A139609(n))*A087960(n²)`
-/

namespace A161515.P5714773193730415847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 (A139609 (3 * n) + A139609 n).toNat * A087960 (n ^ 2)

end

end A161515.P5714773193730415847

namespace A161515

/-- `A035185(A139609(3*n)+A139609(n))*A087960(n²)` -/
def P5714773193730415847.Spec : Prop :=
  ∀ n, P5714773193730415847.a n = A161515 n

end A161515

/-!
# A161516: Expansion of 1 + 2*Sum_{n >= 1} (-q)^n*(1 + q^2)*(1 + q^4)*...*(1 + q^(2*k - 2))/ ((1 - q)*(1 - q^3)*...*(1 - q^(2*n - 1))).

The programs for A161516, the canonical program `A161516.P1475536178005719579` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161516 has offset 0).

The definition of A161516 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161516.P1475536178005719579

`(-1)^n*A035185(abs(1-8*n))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A161516

/-- `(-1)^n*A035185(abs(1-8*n))` -/
def P1475536178005719579.Spec : Prop :=
  ∀ n, P1475536178005719579.a n = A161516 n

theorem P1475536178005719579.correct : P1475536178005719579.Spec := by
  intro n
  simp only [A161516]

end A161516

/-! ## A161516.P2915858338654131085

`A035185(abs(1-8*n))*A087960(n²)`
-/

namespace A161516.P2915858338654131085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 |1 - (8 * n : ℤ)|.toNat * A087960 (n ^ 2)

end

end A161516.P2915858338654131085

namespace A161516

/-- `A035185(abs(1-8*n))*A087960(n²)` -/
def P2915858338654131085.Spec : Prop :=
  ∀ n, P2915858338654131085.a n = A161516 n

end A161516

/-! ## A161516.P5960593902228401236

`A002448(A222229(n)*A318909(n+1))`
-/

namespace A161516.P5960593902228401236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002448 (A222229 n * A318909 (n + 1)).toNat

end

end A161516.P5960593902228401236

namespace A161516

/-- `A002448(A222229(n)*A318909(n+1))` -/
def P5960593902228401236.Spec : Prop :=
  ∀ n, P5960593902228401236.a n = A161516 n

end A161516

/-! ## A161516.P15202495174711461062

`A332823(A127582(n))-A062157(n)`
-/

namespace A161516.P15202495174711461062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332823 (A127582 n).toNat - A062157 n

end

end A161516.P15202495174711461062

namespace A161516

/-- `A332823(A127582(n))-A062157(n)` -/
def P15202495174711461062.Spec : Prop :=
  ∀ n, P15202495174711461062.a n = A161516 n

end A161516

/-! ## A161516.P17544928594882522871

`A002448(n^A226080(n+1))`
-/

namespace A161516.P17544928594882522871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002448 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A226080 (n + 1) : ℤ))).toNat

end

end A161516.P17544928594882522871

namespace A161516

/-- `A002448(n^A226080(n+1))` -/
def P17544928594882522871.Spec : Prop :=
  ∀ n, P17544928594882522871.a n = A161516 n

end A161516

/-!
# A161517: Sum of remainders of c mod k where k = 1, 2, 3, ..., c and c is the n-th composite number.

The programs for A161517, the canonical program `A161517.P13785156033217621972` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161517 has offset 1).

The definition of A161517 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004125, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A161517.P13785156033217621972

`A004125(A002808(n+1))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A161517

/-- `A004125(A002808(n+1))` -/
def P13785156033217621972.Spec : Prop :=
  ∀ n, P13785156033217621972.a n = A161517 (n + 1)

theorem P13785156033217621972.correct : P13785156033217621972.Spec := by
  intro n
  simp only [A161517, Nat.add_sub_cancel]

end A161517

/-! ## A161517.P3454046570675598587

`A004125(Δ[A053767(n)])`
-/

namespace A161517.P3454046570675598587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004125 (f1 (n + 1) - f1 n).toNat

end

end A161517.P3454046570675598587

namespace A161517

/-- `A004125(Δ[A053767(n)])` -/
def P3454046570675598587.Spec : Prop :=
  ∀ n, P3454046570675598587.a n = A161517 (n + 1)

end A161517

/-!
# A161518: Number of reduced words of length n in the Weyl group A_21.

The programs for A161518, there is no canonical definition to state claims against.
-/

/-! ## A161518.P14054390090160514138

`∑[A299905(A000217(n))+A161513(n)]`
-/

namespace A161518.P14054390090160514138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299905 (A000217 n).toNat + A161513 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161518.P14054390090160514138

/-!
# A161519: Expansion of Sum_{n >= 1} (-1)^nq^(n^2+n)(1-q^2)(1-q^4)...(1-q^(2n-2))/((1+q)(1+q^2)...(1+q^(2n))).

The programs for A161519, there is no canonical definition to state claims against.
-/

/-! ## A161519.P12325117352185881322

`Δ[A014681(A046951(A158549(n)))]`
-/

namespace A161519.P12325117352185881322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A046951 (A158549 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161519.P12325117352185881322

/-! ## A161519.P3520118414215088531

`A319307(n+3)%A143486(A291443(n+1))`
-/

namespace A161519.P3520118414215088531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A319307 (n + 3)) (A143486 (A291443 (n + 1)).toNat)

end

end A161519.P3520118414215088531

/-!
# A161521: Number of reduced words of length n in the Weyl group A_22.

The programs for A161521, there is no canonical definition to state claims against.
-/

/-! ## A161521.P4719100802836490773

`∑[A161518(n)-A305930(A299905(n))]`
-/

namespace A161521.P4719100802836490773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161518 n - A305930 (A299905 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161521.P4719100802836490773

/-!
# A161522: prime(n)*( prime(n)-n ).

The programs for A161522, the canonical program `A161522.P3302247049362693296` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161522 has offset 1).

The definition of A161522 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)*(A000040(n+1)-(n+1))` (program `A161522.P3302247049362693296`, by `A161522.P3302247049362693296.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161522.P15343640305282241931

`A001248(n+1)-A033286(n+1)`
-/

namespace A161522.P15343640305282241931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) - A033286 (n + 1)

end

end A161522.P15343640305282241931

namespace A161522

/-- `A001248(n+1)-A033286(n+1)` -/
def P15343640305282241931.Spec : Prop :=
  ∀ n, P15343640305282241931.a n = A161522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15343640305282241931.correct : P15343640305282241931.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel, A161522.P15343640305282241931.a, A161522.P3302247049362693296.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, A033286, A033286.P2794343547372572705.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161522

/-! ## A161522.P17798110496075710104

`A000040(n+1)*A014689(n+1)`
-/

namespace A161522.P17798110496075710104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A014689 (n + 1)

end

end A161522.P17798110496075710104

namespace A161522

/-- `A000040(n+1)*A014689(n+1)` -/
def P17798110496075710104.Spec : Prop :=
  ∀ n, P17798110496075710104.a n = A161522 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17798110496075710104.correct : P17798110496075710104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161522] [A161522.P17798110496075710104.a, A161522.P3302247049362693296.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014689, A014689.P6286543075765329050.a]

end A161522

/-! ## A161522.P3302247049362693296

`A000040(n+1)*(A000040(n+1)-(n+1))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A161522

/-- `A000040(n+1)*(A000040(n+1)-(n+1))` -/
def P3302247049362693296.Spec : Prop :=
  ∀ n, P3302247049362693296.a n = A161522 (n + 1)

theorem P3302247049362693296.correct : P3302247049362693296.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel]

end A161522

/-! ## A161522.P16684873657448964767

`Δ[A007504(n)]*A014689(n+1)`
-/

namespace A161522.P16684873657448964767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A014689 (n + 1)

end

end A161522.P16684873657448964767

namespace A161522

/-- `Δ[A007504(n)]*A014689(n+1)` -/
def P16684873657448964767.Spec : Prop :=
  ∀ n, P16684873657448964767.a n = A161522 (n + 1)

end A161522

/-! ## A161522.P3336131175037592929

`lcm(Δ[A008348(n)], A014689(n+1))`
-/

namespace A161522.P3336131175037592929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008348 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A014689 (n + 1))

end

end A161522.P3336131175037592929

namespace A161522

/-- `lcm(Δ[A008348(n)], A014689(n+1))` -/
def P3336131175037592929.Spec : Prop :=
  ∀ n, (P3336131175037592929.a n : ℤ) = A161522 (n + 1)

end A161522

/-! ## A161522.P14025343717643653861

`A036689(n+1)-A117495(n+1)`
-/

namespace A161522.P14025343717643653861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036689 (n + 1) - A117495 (n + 1)

end

end A161522.P14025343717643653861

namespace A161522

/-- `A036689(n+1)-A117495(n+1)` -/
def P14025343717643653861.Spec : Prop :=
  ∀ n, P14025343717643653861.a n = A161522 (n + 1)

end A161522

/-! ## A161522.P3931744974801082344

`A000040(n+1)²-A033286(n+1)`
-/

namespace A161522.P3931744974801082344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2 - A033286 (n + 1)

end

end A161522.P3931744974801082344

namespace A161522

/-- `A000040(n+1)²-A033286(n+1)` -/
def P3931744974801082344.Spec : Prop :=
  ∀ n, P3931744974801082344.a n = A161522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3931744974801082344.correct : P3931744974801082344.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel, A161522.P3931744974801082344.a, A161522.P3302247049362693296.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A033286, A033286.P2794343547372572705.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161522

/-! ## A161522.P12394208332867025801

`(A006093(n+1)+1)*A014689(n+1)`
-/

namespace A161522.P12394208332867025801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) + 1) * A014689 (n + 1)

end

end A161522.P12394208332867025801

namespace A161522

/-- `(A006093(n+1)+1)*A014689(n+1)` -/
def P12394208332867025801.Spec : Prop :=
  ∀ n, P12394208332867025801.a n = A161522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12394208332867025801.correct : P12394208332867025801.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel, A161522.P12394208332867025801.a, A161522.P3302247049362693296.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A014689, A014689.P6286543075765329050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161522

/-! ## A161522.P3585049728630223206

`(A065890(n+1)+1)*A000040(n+1)`
-/

namespace A161522.P3585049728630223206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A065890 (n + 1) + 1) * A000040 (n + 1)

end

end A161522.P3585049728630223206

namespace A161522

/-- `(A065890(n+1)+1)*A000040(n+1)` -/
def P3585049728630223206.Spec : Prop :=
  ∀ n, P3585049728630223206.a n = A161522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3585049728630223206.correct : P3585049728630223206.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel, A161522.P3585049728630223206.a, A161522.P3302247049362693296.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065890, A065890.P15936493256530540462.a, A014689, A014689.P6286543075765329050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161522

/-! ## A161522.P14546901697103089412

`(A014692(n+1)-1)*A000040(n+1)`
-/

namespace A161522.P14546901697103089412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014692 (n + 1) - 1) * A000040 (n + 1)

end

end A161522.P14546901697103089412

namespace A161522

/-- `(A014692(n+1)-1)*A000040(n+1)` -/
def P14546901697103089412.Spec : Prop :=
  ∀ n, P14546901697103089412.a n = A161522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14546901697103089412.correct : P14546901697103089412.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel, A161522.P14546901697103089412.a, A161522.P3302247049362693296.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014692, A014692.P2004927767556050134.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161522

/-! ## A161522.P16076865808625983925

`(A008864(n+1)-1)*A014689(n+1)`
-/

namespace A161522.P16076865808625983925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008864 (n + 1) - 1) * A014689 (n + 1)

end

end A161522.P16076865808625983925

namespace A161522

/-- `(A008864(n+1)-1)*A014689(n+1)` -/
def P16076865808625983925.Spec : Prop :=
  ∀ n, P16076865808625983925.a n = A161522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16076865808625983925.correct : P16076865808625983925.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel, A161522.P16076865808625983925.a, A161522.P3302247049362693296.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A014689, A014689.P6286543075765329050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161522

/-! ## A161522.P3391738227708038962

`(A040976(n+1)+2)*A014689(n+1)`
-/

namespace A161522.P3391738227708038962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040976 (n + 1) + 2) * A014689 (n + 1)

end

end A161522.P3391738227708038962

namespace A161522

/-- `(A040976(n+1)+2)*A014689(n+1)` -/
def P3391738227708038962.Spec : Prop :=
  ∀ n, P3391738227708038962.a n = A161522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3391738227708038962.correct : P3391738227708038962.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel, A161522.P3391738227708038962.a, A161522.P3302247049362693296.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014689, A014689.P6286543075765329050.a, A040976, A040976.P11599754272797435513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161522

/-! ## A161522.P1348809411993938861

`(A014692(n+1)+n)*A014689(n+1)`
-/

namespace A161522.P1348809411993938861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014692 (n + 1) + (n : ℤ)) * A014689 (n + 1)

end

end A161522.P1348809411993938861

namespace A161522

/-- `(A014692(n+1)+n)*A014689(n+1)` -/
def P1348809411993938861.Spec : Prop :=
  ∀ n, P1348809411993938861.a n = A161522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1348809411993938861.correct : P1348809411993938861.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel, A161522.P1348809411993938861.a, A161522.P3302247049362693296.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014689, A014689.P6286543075765329050.a, A014692, A014692.P2004927767556050134.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161522

/-! ## A161522.P7681565437969466179

`(A131733(n+1)+n)*A000040(n+1)`
-/

namespace A161522.P7681565437969466179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A131733 (n + 1) + (n : ℤ)) * A000040 (n + 1)

end

end A161522.P7681565437969466179

namespace A161522

/-- `(A131733(n+1)+n)*A000040(n+1)` -/
def P7681565437969466179.Spec : Prop :=
  ∀ n, P7681565437969466179.a n = A161522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7681565437969466179.correct : P7681565437969466179.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel, A161522.P7681565437969466179.a, A161522.P3302247049362693296.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A131733, A131733.P2209471722626615476.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161522

/-! ## A161522.P3699236964424511608

`(A006093(n+1)-n)*A000040(n+1)`
-/

namespace A161522.P3699236964424511608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) - (n : ℤ)) * A000040 (n + 1)

end

end A161522.P3699236964424511608

namespace A161522

/-- `(A006093(n+1)-n)*A000040(n+1)` -/
def P3699236964424511608.Spec : Prop :=
  ∀ n, P3699236964424511608.a n = A161522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3699236964424511608.correct : P3699236964424511608.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel, A161522.P3699236964424511608.a, A161522.P3302247049362693296.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161522

/-! ## A161522.P12942737162255096176

`A006093(n+1)*A014692(n+1)-n`
-/

namespace A161522.P12942737162255096176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) * A014692 (n + 1) - (n : ℤ)

end

end A161522.P12942737162255096176

namespace A161522

/-- `A006093(n+1)*A014692(n+1)-n` -/
def P12942737162255096176.Spec : Prop :=
  ∀ n, P12942737162255096176.a n = A161522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12942737162255096176.correct : P12942737162255096176.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel, A161522.P12942737162255096176.a, A161522.P3302247049362693296.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A014692, A014692.P2004927767556050134.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161522

/-! ## A161522.P15409623019302232122

`A036689(n+1)-n*A000040(n+1)`
-/

namespace A161522.P15409623019302232122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036689 (n + 1) - (n : ℤ) * A000040 (n + 1)

end

end A161522.P15409623019302232122

namespace A161522

/-- `A036689(n+1)-n*A000040(n+1)` -/
def P15409623019302232122.Spec : Prop :=
  ∀ n, P15409623019302232122.a n = A161522 (n + 1)

end A161522

/-! ## A161522.P10909560407162120063

`(A095116(n+1)-n)*A014689(n+1)`
-/

namespace A161522.P10909560407162120063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A095116 (n + 1) - (n : ℤ)) * A014689 (n + 1)

end

end A161522.P10909560407162120063

namespace A161522

/-- `(A095116(n+1)-n)*A014689(n+1)` -/
def P10909560407162120063.Spec : Prop :=
  ∀ n, P10909560407162120063.a n = A161522 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10909560407162120063.correct : P10909560407162120063.Spec := by
  intro n
  simp only [A161522, Nat.add_sub_cancel, A161522.P10909560407162120063.a, A161522.P3302247049362693296.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014689, A014689.P6286543075765329050.a, A095116, A095116.P2789422422958858773.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161522

/-! ## A161522.P16907295435777731330

`A000040(n+1)²-∑[A090942(n+1)]`
-/

namespace A161522.P16907295435777731330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161522.P16907295435777731330

namespace A161522

/-- `A000040(n+1)²-∑[A090942(n+1)]` -/
def P16907295435777731330.Spec : Prop :=
  ∀ n, P16907295435777731330.a n = A161522 (n + 1)

end A161522

/-! ## A161522.P10148480851242608758

`A000040(n+1)*∑[A054541(n+1)-1]`
-/

namespace A161522.P10148480851242608758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A161522.P10148480851242608758

namespace A161522

/-- `A000040(n+1)*∑[A054541(n+1)-1]` -/
def P10148480851242608758.Spec : Prop :=
  ∀ n, P10148480851242608758.a n = A161522 (n + 1)

end A161522

/-!
# A161523: Number of reduced words of length n in the Weyl group A_23.

The programs for A161523, there is no canonical definition to state claims against.
-/

/-! ## A161523.P9955614295583961922

`∑[A010690(A299905(2*n))*A161521(n)]`
-/

namespace A161523.P9955614295583961922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010690 (A299905 (2 * n)).toNat * A161521 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161523.P9955614295583961922

/-!
# A161524: Number of reduced words of length n in the Weyl group A_24.

The programs for A161524, there is no canonical definition to state claims against.
-/

/-! ## A161524.P13681963244024584052

`∑[A010690(A299905(2*n))*A161523(n)]`
-/

namespace A161524.P13681963244024584052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010690 (A299905 (2 * n)).toNat * A161523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161524.P13681963244024584052

/-!
# A161525: Number of reduced words of length n in the Weyl group A_25.

The programs for A161525, there is no canonical definition to state claims against.
-/

/-! ## A161525.P10762245984101303651

`∑[A161524(n%A396459(n+1))]`
-/

namespace A161525.P10762245984101303651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161524 (Int.tmod (n : ℤ) (A396459 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161525.P10762245984101303651

/-!
# A161526: Number of reduced words of length n in the Weyl group A_26.

The programs for A161526, there is no canonical definition to state claims against.
-/

/-! ## A161526.P6681325366490876825

`∑[∑[A161524(n%A396459(n+1))]]`
-/

namespace A161526.P6681325366490876825
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161524 (Int.tmod (n : ℤ) (A396459 (n + 1))).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161526.P6681325366490876825

/-!
# A161527: Numerators of cumulative sums of rational sequence A038110(k)/A038111(k).

The programs for A161527, the canonical program `A161527.P14768292491964537375` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161527 has offset 1).

The definition of A161527 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161527.P14768292491964537375

`A053144(n+1)/A058250(n+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A161527

/-- `A053144(n+1)/A058250(n+1)` -/
def P14768292491964537375.Spec : Prop :=
  ∀ n, P14768292491964537375.a n = (A161527 (n + 1) : ℚ)

end A161527

/-! ## A161527.P3095386538922032020

`A060753(n+2)-A038110(n+2)`
-/

namespace A161527.P3095386538922032020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060753 (n + 2) - A038110 (n + 2)

end

end A161527.P3095386538922032020

namespace A161527

/-- `A060753(n+2)-A038110(n+2)` -/
def P3095386538922032020.Spec : Prop :=
  ∀ n, P3095386538922032020.a n = A161527 (n + 1)

end A161527

/-! ## A161527.P3079400002999598857

`A060753(n+2)-A076359(A006093(n+2))`
-/

namespace A161527.P3079400002999598857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060753 (n + 2) - A076359 (A006093 (n + 2)).toNat

end

end A161527.P3079400002999598857

namespace A161527

/-- `A060753(n+2)-A076359(A006093(n+2))` -/
def P3079400002999598857.Spec : Prop :=
  ∀ n, P3079400002999598857.a n = A161527 (n + 1)

end A161527

/-! ## A161527.P12297263834439169938

`A060753(n+2)-A076359(A008578(n+2))`
-/

namespace A161527.P12297263834439169938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060753 (n + 2) - A076359 (A008578 (n + 2)).toNat

end

end A161527.P12297263834439169938

namespace A161527

/-- `A060753(n+2)-A076359(A008578(n+2))` -/
def P12297263834439169938.Spec : Prop :=
  ∀ n, P12297263834439169938.a n = A161527 (n + 1)

end A161527

/-! ## A161527.P14886810323595084170

`A060753(n+2)-A076359(A039915(n+2))`
-/

namespace A161527.P14886810323595084170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060753 (n + 2) - A076359 (A039915 (n + 2)).toNat

end

end A161527.P14886810323595084170

namespace A161527

/-- `A060753(n+2)-A076359(A039915(n+2))` -/
def P14886810323595084170.Spec : Prop :=
  ∀ n, P14886810323595084170.a n = A161527 (n + 1)

end A161527

/-! ## A161527.P15916042924219601000

`A060753(n+2)-A076359(A112925(n+2))`
-/

namespace A161527.P15916042924219601000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060753 (n + 2) - A076359 (A112925 (n + 2)).toNat

end

end A161527.P15916042924219601000

namespace A161527

/-- `A060753(n+2)-A076359(A112925(n+2))` -/
def P15916042924219601000.Spec : Prop :=
  ∀ n, P15916042924219601000.a n = A161527 (n + 1)

end A161527

/-! ## A161527.P16990131401275669468

`A060753(n+2)-A076359(A157604(n+2))`
-/

namespace A161527.P16990131401275669468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060753 (n + 2) - A076359 (A157604 (n + 2)).toNat

end

end A161527.P16990131401275669468

namespace A161527

/-- `A060753(n+2)-A076359(A157604(n+2))` -/
def P16990131401275669468.Spec : Prop :=
  ∀ n, P16990131401275669468.a n = A161527 (n + 1)

end A161527

/-! ## A161527.P3102465186156697035

`A038111(n+2)/A000040(n+2)-A038110(n+2)`
-/

namespace A161527.P3102465186156697035
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038111 (n + 2) : ℚ) / (A000040 (n + 2) : ℚ) - (A038110 (n + 2) : ℚ)

end

end A161527.P3102465186156697035

namespace A161527

/-- `A038111(n+2)/A000040(n+2)-A038110(n+2)` -/
def P3102465186156697035.Spec : Prop :=
  ∀ n, P3102465186156697035.a n = (A161527 (n + 1) : ℚ)

end A161527

/-! ## A161527.P1395806574182390331

`(A002110(n+1)-A005867(n+1))/A058250(n+1)`
-/

namespace A161527.P1395806574182390331
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (n + 1) - A005867 (n + 1) : ℚ) / (A058250 (n + 1) : ℚ)

end

end A161527.P1395806574182390331

namespace A161527

/-- `(A002110(n+1)-A005867(n+1))/A058250(n+1)` -/
def P1395806574182390331.Spec : Prop :=
  ∀ n, P1395806574182390331.a n = (A161527 (n + 1) : ℚ)

end A161527

/-! ## A161527.P2949879645713212443

`A002110(n+1)/A058250(n+1)-A038110(n+2)`
-/

namespace A161527.P2949879645713212443
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (n + 1) : ℚ) / (A058250 (n + 1) : ℚ) - (A038110 (n + 2) : ℚ)

end

end A161527.P2949879645713212443

namespace A161527

/-- `A002110(n+1)/A058250(n+1)-A038110(n+2)` -/
def P2949879645713212443.Spec : Prop :=
  ∀ n, P2949879645713212443.a n = (A161527 (n + 1) : ℚ)

end A161527

/-!
# A161528: Expansion of the q-series Sum_{n >= 0} (-1)^nq^(n(n+1)/2)(1-q)(1-q^2)...(1-q^n)/((1-q^(n+1))(1-q^(n+2))...(1-q^(2n+1))).

The programs for A161528, the canonical program `A161528.P12747581726242673171` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161528 has offset 0).

The definition of A161528 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A035187, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A161528.P12747581726242673171

`A035187(5*n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A161528

/-- `A035187(5*n+1)` -/
def P12747581726242673171.Spec : Prop :=
  ∀ n, P12747581726242673171.a n = A161528 n

theorem P12747581726242673171.correct : P12747581726242673171.Spec := by
  intro n
  simp only [A161528]

end A161528

/-! ## A161528.P11892130430721271768

`∑{d}[5*n+1, #²]%5`
-/

namespace A161528.P11892130430721271768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d ^ 2) % 5

end

end A161528.P11892130430721271768

namespace A161528

/-- `∑{d}[5*n+1, #²]%5` -/
def P11892130430721271768.Spec : Prop :=
  ∀ n, (P11892130430721271768.a n : ℤ) = A161528 n

end A161528

/-! ## A161528.P1550958381674201684

`A035202(5*n+1)`
-/

namespace A161528.P1550958381674201684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035202 (5 * n + 1)

end

end A161528.P1550958381674201684

namespace A161528

/-- `A035202(5*n+1)` -/
def P1550958381674201684.Spec : Prop :=
  ∀ n, P1550958381674201684.a n = A161528 n

end A161528

/-! ## A161528.P1773575633038051246

`A035227(5*n+1)`
-/

namespace A161528.P1773575633038051246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035227 (5 * n + 1)

end

end A161528.P1773575633038051246

namespace A161528

/-- `A035227(5*n+1)` -/
def P1773575633038051246.Spec : Prop :=
  ∀ n, P1773575633038051246.a n = A161528 n

end A161528

/-! ## A161528.P18131115274087054372

`A001157(5*n+1)%5`
-/

namespace A161528.P18131115274087054372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001157 (5 * n + 1)) 5

end

end A161528.P18131115274087054372

namespace A161528

/-- `A001157(5*n+1)%5` -/
def P18131115274087054372.Spec : Prop :=
  ∀ n, P18131115274087054372.a n = A161528 n

end A161528

/-! ## A161528.P6877207119629242512

`A078306(5*n+1)%5`
-/

namespace A161528.P6877207119629242512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A078306 (5 * n + 1)) 5

end

end A161528.P6877207119629242512

namespace A161528

/-- `A078306(5*n+1)%5` -/
def P6877207119629242512.Spec : Prop :=
  ∀ n, P6877207119629242512.a n = A161528 n

end A161528

/-!
# A161530: Number of reduced words of length n in the Weyl group A_27.

The programs for A161530, there is no canonical definition to state claims against.
-/

/-! ## A161530.P5056637459513702656

`∑[A161526(n)+A135523(A182892(n)+2)]`
-/

namespace A161530.P5056637459513702656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161526 n + A135523 (A182892 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161530.P5056637459513702656

/-!
# A161531: The number of reachable states in a simple two-player counting game, in which each player starts with the pair (1,1) and one move is to add one of the opponent's numbers to one of your own numbers, but no number can grow above a pre-defined maximum n. The game continues until one of the players has no legal moves left. The winner is the one having the higher sum of his numbers.

The programs for A161531, there is no canonical definition to state claims against.
-/

/-! ## A161531.P1262953097812854798

`A256537(A000079(n))+A160172(n)`
-/

namespace A161531.P1262953097812854798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256537 (A000079 n).toNat + A160172 n

end

end A161531.P1262953097812854798

/-! ## A161531.P13204998057014077849

`∑[A139250(n)+A003987(A092440(n))]`
-/

namespace A161531.P13204998057014077849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139250 n + A003987 (A092440 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161531.P13204998057014077849

/-!
# A161532: a(n) = 2*n^2 + 8*n + 1.

The programs for A161532, the canonical program `A161532.P17103615400908031824` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161532 has offset 0).

The definition of A161532 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n²+8*n+1` (program `A161532.P17103615400908031824`, by `A161532.P17103615400908031824.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161532.P9546202371569114242

`ogf((1+8x-5x^2)/(1-3x+3x^2-x^3))`
-/

namespace A161532.P9546202371569114242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, -5] [1, -3, 3, -1] n

end

end A161532.P9546202371569114242

namespace A161532

/-- `ogf((1+8x-5x^2)/(1-3x+3x^2-x^3))` -/
def P9546202371569114242.Spec : Prop :=
  ∀ n, P9546202371569114242.a n = A161532 n

/-- Found by the tactic `generating_function`. -/
theorem P9546202371569114242.correct : P9546202371569114242.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161532, Nat.add_sub_cancel, A161532.P9546202371569114242.a, A161532.P17103615400908031824.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161532

/-! ## A161532.P17103615400908031824

`2*n²+8*n+1`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161532

/-- `2*n²+8*n+1` -/
def P17103615400908031824.Spec : Prop :=
  ∀ n, (P17103615400908031824.a n : ℤ) = A161532 n

theorem P17103615400908031824.correct : P17103615400908031824.Spec := by
  intro n
  simp only [A161532]

end A161532

/-! ## A161532.P7871135084745432033

`a(n-1)+4*n+6` with `a(0)=1`
-/

namespace A161532.P7871135084745432033
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 4 * n + 6

end

end A161532.P7871135084745432033

namespace A161532

/-- `a(n-1)+4*n+6` -/
def P7871135084745432033.Spec : Prop :=
  ∀ n, (P7871135084745432033.a n : ℤ) = A161532 n

/-- Found by the tactic `induction_first_order`. -/
theorem P7871135084745432033.correct : P7871135084745432033.Spec := by
  intro n
  induction n with
  | zero => simp [A161532, A161532.P7871135084745432033.a, A161532.P17103615400908031824.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A161532, Nat.add_sub_cancel, A161532.P7871135084745432033.a, A161532.P17103615400908031824.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A161532

/-! ## A161532.P17676370845853855368

`∑[4+a(n-1)]` with `a(0)=1, a(1)=10`
-/

namespace A161532.P17676370845853855368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 10] fun n f1 =>
  4 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161532.P17676370845853855368

namespace A161532

/-- `∑[4+a(n-1)]` -/
def P17676370845853855368.Spec : Prop :=
  ∀ n, (P17676370845853855368.a n : ℤ) = A161532 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17676370845853855368.correct : P17676370845853855368.Spec := by
  sequence_tactic Tactics.keepers_merged [A161532] [A161532.P17676370845853855368.f1, A161532.P17676370845853855368.a, A161532.P17103615400908031824.a] []

end A161532

/-! ## A161532.P5836832592543710931

`or(1, 2*(n+4)*n)`
-/

namespace A161532.P5836832592543710931
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * ((n + 4) * n))

end

end A161532.P5836832592543710931

namespace A161532

/-- `or(1, 2*(n+4)*n)` -/
def P5836832592543710931.Spec : Prop :=
  ∀ n, (P5836832592543710931.a n : ℤ) = A161532 n

end A161532

/-! ## A161532.P2575735289642185626

`xor(1, 2*(4+n)*n)`
-/

namespace A161532.P2575735289642185626
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * ((4 + n) * n))

end

end A161532.P2575735289642185626

namespace A161532

/-- `xor(1, 2*(4+n)*n)` -/
def P2575735289642185626.Spec : Prop :=
  ∀ n, (P2575735289642185626.a n : ℤ) = A161532 n

end A161532

/-! ## A161532.P14751740820608875820

`record[2*(2-n)²-7]`
-/

namespace A161532.P14751740820608875820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (2 - (n : ℤ)) ^ 2 - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161532.P14751740820608875820

namespace A161532

/-- `record[2*(2-n)²-7]` -/
def P14751740820608875820.Spec : Prop :=
  ∀ n, P14751740820608875820.a n = A161532 n

end A161532

/-! ## A161532.P6409157326532591772

`∑[ogf((1+8x-5x^2)/(1-2x+x^2))]`
-/

namespace A161532.P6409157326532591772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, -5] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161532.P6409157326532591772

namespace A161532

/-- `∑[ogf((1+8x-5x^2)/(1-2x+x^2))]` -/
def P6409157326532591772.Spec : Prop :=
  ∀ n, P6409157326532591772.a n = A161532 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6409157326532591772.correct : P6409157326532591772.Spec := by
  sequence_tactic Tactics.keepers_merged [A161532] [A161532.P6409157326532591772.f1, A161532.P6409157326532591772.a, A161532.P17103615400908031824.a] []

end A161532

/-! ## A161532.P2379760236562412923

`a(n-1)+lcm(2, n+3+n)` with `a(0)=1`
-/

namespace A161532.P2379760236562412923
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Nat.lcm 2 (n + 3 + n)

end

end A161532.P2379760236562412923

namespace A161532

/-- `a(n-1)+lcm(2, n+3+n)` -/
def P2379760236562412923.Spec : Prop :=
  ∀ n, (P2379760236562412923.a n : ℤ) = A161532 n

end A161532

/-! ## A161532.P6133004436647815505

`Δ[(n+2)²+n²]+a(n-1)` with `a(0)=1`
-/

namespace A161532.P6133004436647815505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2 + n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + a (n - 1)

end

end A161532.P6133004436647815505

namespace A161532

/-- `Δ[(n+2)²+n²]+a(n-1)` -/
def P6133004436647815505.Spec : Prop :=
  ∀ n, P6133004436647815505.a n = A161532 n

/-- Found by the tactic `induction_first_order`. -/
theorem P6133004436647815505.correct : P6133004436647815505.Spec := by
  intro n
  induction n with
  | zero => simp [A161532, A161532.P6133004436647815505.f1, A161532.P6133004436647815505.a, A161532.P17103615400908031824.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A161532, Nat.add_sub_cancel, A161532.P6133004436647815505.f1, A161532.P6133004436647815505.a, A161532.P17103615400908031824.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A161532

/-! ## A161532.P5549939521670812955

`floor((2*n+1)/acot(n+3)+n-2)`
-/

namespace A161532.P5549939521670812955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n + 1 : ℝ) / SequenceMachineLib.acot (n + 3 : ℝ) + ((n : ℤ) - 2 : ℝ)⌋

end

end A161532.P5549939521670812955

namespace A161532

/-- `floor((2*n+1)/acot(n+3)+n-2)` -/
def P5549939521670812955.Spec : Prop :=
  ∀ n, P5549939521670812955.a n = A161532 n

end A161532

/-! ## A161532.P6060622513967638781

`ceil((2*n+1)/acot(n+3)+n-3)`
-/

namespace A161532.P6060622513967638781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * n + 1 : ℝ) / SequenceMachineLib.acot (n + 3 : ℝ) + ((n : ℤ) - 3 : ℝ)⌉

end

end A161532.P6060622513967638781

namespace A161532

/-- `ceil((2*n+1)/acot(n+3)+n-3)` -/
def P6060622513967638781.Spec : Prop :=
  ∀ n, P6060622513967638781.a n = A161532 n

end A161532

/-! ## A161532.P3243418909454608069

`and((2*n+1)*(n+3)+n+2, -5)`
-/

namespace A161532.P3243418909454608069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((2 * n + 1) * (n + 3) + (n + 2) : ℤ) (-5)

end

end A161532.P3243418909454608069

namespace A161532

/-- `and((2*n+1)*(n+3)+n+2, -5)` -/
def P3243418909454608069.Spec : Prop :=
  ∀ n, P3243418909454608069.a n = A161532 n

end A161532

/-! ## A161532.P655925446067006696

`gcd((n+3)*2*n+2*n+1, C(2, n+2))`
-/

namespace A161532.P655925446067006696
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd ((n + 3) * (2 * n) + (2 * n + 1)) (Nat.choose 2 (n + 2))

end

end A161532.P655925446067006696

namespace A161532

/-- `gcd((n+3)*2*n+2*n+1, C(2, n+2))` -/
def P655925446067006696.Spec : Prop :=
  ∀ n, (P655925446067006696.a n : ℤ) = A161532 n

end A161532

/-! ## A161532.P8712230079787345099

`((n+3)*2*n+2*n+1)*gcd(n, n+1)`
-/

namespace A161532.P8712230079787345099
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 3) * (2 * n) + (2 * n + 1)) * Nat.gcd n (n + 1)

end

end A161532.P8712230079787345099

namespace A161532

/-- `((n+3)*2*n+2*n+1)*gcd(n, n+1)` -/
def P8712230079787345099.Spec : Prop :=
  ∀ n, (P8712230079787345099.a n : ℤ) = A161532 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P8712230079787345099.correct : P8712230079787345099.Spec := by
  intro n
  simp only [A161532, Nat.add_sub_cancel, A161532.P8712230079787345099.a, A161532.P17103615400908031824.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A161532

/-! ## A161532.P3684693721070550293

`(n+3)*(lcm(n, 2*n)+(2*n+1)/(n+3))`
-/

namespace A161532.P3684693721070550293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) * ((Nat.lcm n (2 * n) : ℚ) + (2 * n + 1 : ℚ) / (n + 3 : ℚ))

end

end A161532.P3684693721070550293

namespace A161532

/-- `(n+3)*(lcm(n, 2*n)+(2*n+1)/(n+3))` -/
def P3684693721070550293.Spec : Prop :=
  ∀ n, P3684693721070550293.a n = (A161532 n : ℚ)

end A161532

/-! ## A161532.P12601271160135340564

`((n+3)*2*n+2*n+1)*and(1, 2*n+1)`
-/

namespace A161532.P12601271160135340564
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 3) * (2 * n) + (2 * n + 1)) * Nat.land 1 (2 * n + 1)

end

end A161532.P12601271160135340564

namespace A161532

/-- `((n+3)*2*n+2*n+1)*and(1, 2*n+1)` -/
def P12601271160135340564.Spec : Prop :=
  ∀ n, (P12601271160135340564.a n : ℤ) = A161532 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P12601271160135340564.correct : P12601271160135340564.Spec := by
  intro n
  simp only [A161532, Nat.add_sub_cancel, A161532.P12601271160135340564.a, A161532.P17103615400908031824.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A161532

/-! ## A161532.P1654562140907247257

`((2*n+1)/C(n+3, n+2)+2*n)*(n+3)`
-/

namespace A161532.P1654562140907247257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1 : ℚ) / (Nat.choose (n + 3) (n + 2) : ℚ) + (2 * n : ℚ)) * (n + 3 : ℚ)

end

end A161532.P1654562140907247257

namespace A161532

/-- `((2*n+1)/C(n+3, n+2)+2*n)*(n+3)` -/
def P1654562140907247257.Spec : Prop :=
  ∀ n, P1654562140907247257.a n = (A161532 n : ℚ)

end A161532

/-! ## A161532.P575095423980572441

`abs(1-A152811(n+1))`
-/

namespace A161532.P575095423980572441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A152811 (n + 1)|

end

end A161532.P575095423980572441

namespace A161532

/-- `abs(1-A152811(n+1))` -/
def P575095423980572441.Spec : Prop :=
  ∀ n, P575095423980572441.a n = A161532 n

end A161532

/-! ## A161532.P1530329721541825781

`abs(2-A271625(n+1))`
-/

namespace A161532.P1530329721541825781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A271625 (n + 1)|

end

end A161532.P1530329721541825781

namespace A161532

/-- `abs(2-A271625(n+1))` -/
def P1530329721541825781.Spec : Prop :=
  ∀ n, P1530329721541825781.a n = A161532 n

end A161532

/-!
# A161535: Array read by antidiagonals: Row n contains the positive multiples of the first n primes.

The programs for A161535, there is no canonical definition to state claims against.
-/

/-! ## A161535.P15569997298564592506

`A285533(A109979(n))+A125704(n+1)`
-/

namespace A161535.P15569997298564592506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285533 (A109979 n).toNat + A125704 (n + 1)

end

end A161535.P15569997298564592506

/-! ## A161535.P4051306396678313239

`A267936(A251712(n))+A125704(n+1)`
-/

namespace A161535.P4051306396678313239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267936 (A251712 n).toNat + A125704 (n + 1)

end

end A161535.P4051306396678313239

/-! ## A161535.P5333554873367552650

`A111701(A125703(n+1))+1-A186748(n)`
-/

namespace A161535.P5333554873367552650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111701 (A125703 (n + 1)).toNat + (1 - A186748 n)

end

end A161535.P5333554873367552650

/-! ## A161535.P2056579347811617799

`A111701(A125703(n+1))+A063865(A186748(n))`
-/

namespace A161535.P2056579347811617799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111701 (A125703 (n + 1)).toNat + A063865 (A186748 n).toNat

end

end A161535.P2056579347811617799

/-! ## A161535.P16921117855387327900

`A267936(A085771(n))+A111701(A125703(n+1))`
-/

namespace A161535.P16921117855387327900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267936 (A085771 n).toNat + A111701 (A125703 (n + 1)).toNat

end

end A161535.P16921117855387327900

/-!
# A161536: a(1)=1. a(n) = the smallest integer > a(n-1) that is an (odd) palindrome when written in binary, and is such that (a(n)-a(n-1))/2 is prime.

The programs for A161536, there is no canonical definition to state claims against.
-/

/-! ## A161536.P8611237941664823517

`A359402(lt[1, ∑{e}[A359389(n+1)+1, #]])`
-/

namespace A161536.P8611237941664823517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359389 (n + 1) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359402 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A161536.P8611237941664823517

/-! ## A161536.P1190771992036279190

`A006995(A070939(A217101(∑[n+3])))`
-/

namespace A161536.P1190771992036279190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (A070939 (A217101 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat).toNat

end

end A161536.P1190771992036279190

/-!
# A161537: a(n) = n-th composite + n.

The programs for A161537, the canonical program `A161537.P5701896001486132994` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161537 has offset 1).

The definition of A161537 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161537.P5701896001486132994

`A002808(n+1)+n+1`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A161537

/-- `A002808(n+1)+n+1` -/
def P5701896001486132994.Spec : Prop :=
  ∀ n, P5701896001486132994.a n = A161537 (n + 1)

theorem P5701896001486132994.correct : P5701896001486132994.Spec := by
  intro n
  simp only [A161537, Nat.add_sub_cancel]

end A161537

/-! ## A161537.P15427208764243808928

`A079696(1+n)+n`
-/

namespace A161537.P15427208764243808928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079696 (1 + n) + (n : ℤ)

end

end A161537.P15427208764243808928

namespace A161537

/-- `A079696(1+n)+n` -/
def P15427208764243808928.Spec : Prop :=
  ∀ n, P15427208764243808928.a n = A161537 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15427208764243808928.correct : P15427208764243808928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161537] [A161537.P15427208764243808928.a, A161537.P5701896001486132994.a] [A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A079696, A079696.P2621453534582977077.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a]

end A161537

/-! ## A161537.P15596321605212261370

`Δ[A053767(n)+∑[n]]`
-/

namespace A161537.P15596321605212261370
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161537.P15596321605212261370

namespace A161537

/-- `Δ[A053767(n)+∑[n]]` -/
def P15596321605212261370.Spec : Prop :=
  ∀ n, P15596321605212261370.a n = A161537 (n + 1)

end A161537

/-! ## A161537.P15329669822501379946

`comp[A351078(n)]+1+n`
-/

namespace A161537.P15329669822501379946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351078 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + (1 + n)

end

end A161537.P15329669822501379946

namespace A161537

/-- `comp[A351078(n)]+1+n` -/
def P15329669822501379946.Spec : Prop :=
  ∀ n, (P15329669822501379946.a n : ℤ) = A161537 (n + 1)

end A161537

/-! ## A161537.P1265776632687448259

`A018252(n+2)+1+n`
-/

namespace A161537.P1265776632687448259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2) + 1 + (n : ℤ)

end

end A161537.P1265776632687448259

namespace A161537

/-- `A018252(n+2)+1+n` -/
def P1265776632687448259.Spec : Prop :=
  ∀ n, P1265776632687448259.a n = A161537 (n + 1)

end A161537

/-! ## A161537.P1234383498307402536

`A072668(n+1)+2+n`
-/

namespace A161537.P1234383498307402536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072668 (n + 1) + 2 + (n : ℤ)

end

end A161537.P1234383498307402536

namespace A161537

/-- `A072668(n+1)+2+n` -/
def P1234383498307402536.Spec : Prop :=
  ∀ n, P1234383498307402536.a n = A161537 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1234383498307402536.correct : P1234383498307402536.Spec := by
  intro n
  simp only [A161537, Nat.add_sub_cancel, A161537.P1234383498307402536.a, A161537.P5701896001486132994.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A072668, A072668.P5648318357023435289.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161537

/-! ## A161537.P17556749270674314136

`A141468(n+3)+1+n`
-/

namespace A161537.P17556749270674314136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 3) + 1 + (n : ℤ)

end

end A161537.P17556749270674314136

namespace A161537

/-- `A141468(n+3)+1+n` -/
def P17556749270674314136.Spec : Prop :=
  ∀ n, P17556749270674314136.a n = A161537 (n + 1)

end A161537

/-! ## A161537.P13458757517838484580

`A164028(n+1)+4+n`
-/

namespace A161537.P13458757517838484580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164028 (n + 1) + 4 + (n : ℤ)

end

end A161537.P13458757517838484580

namespace A161537

/-- `A164028(n+1)+4+n` -/
def P13458757517838484580.Spec : Prop :=
  ∀ n, P13458757517838484580.a n = A161537 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13458757517838484580.correct : P13458757517838484580.Spec := by
  intro n
  simp only [A161537, Nat.add_sub_cancel, A161537.P13458757517838484580.a, A161537.P5701896001486132994.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A164028, A164028.P16722215845011041546.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161537

/-! ## A161537.P16918677062214825426

`A073169(n+1)+2*(n+1)`
-/

namespace A161537.P16918677062214825426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073169 (n + 1) + (2 * (n + 1) : ℤ)

end

end A161537.P16918677062214825426

namespace A161537

/-- `A073169(n+1)+2*(n+1)` -/
def P16918677062214825426.Spec : Prop :=
  ∀ n, P16918677062214825426.a n = A161537 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16918677062214825426.correct : P16918677062214825426.Spec := by
  intro n
  simp only [A161537, Nat.add_sub_cancel, A161537.P16918677062214825426.a, A161537.P5701896001486132994.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A073169, A073169.P14738260624206914448.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161537

/-! ## A161537.P6651295679418504358

`A282671(n+1)/2+n+1`
-/

namespace A161537.P6651295679418504358
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A282671 (n + 1) : ℚ) / 2 + (n + 1 : ℚ)

end

end A161537.P6651295679418504358

namespace A161537

/-- `A282671(n+1)/2+n+1` -/
def P6651295679418504358.Spec : Prop :=
  ∀ n, P6651295679418504358.a n = (A161537 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6651295679418504358.correct : P6651295679418504358.Spec := by
  intro n
  simp only [A161537, Nat.add_sub_cancel, A161537.P6651295679418504358.a, A161537.P5701896001486132994.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A282671, A282671.P11944958329678511137.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161537

/-! ## A161537.P15737813356297594565

`A222307(2*n+3)+n+1`
-/

namespace A161537.P15737813356297594565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 3) + (n + 1 : ℤ)

end

end A161537.P15737813356297594565

namespace A161537

/-- `A222307(2*n+3)+n+1` -/
def P15737813356297594565.Spec : Prop :=
  ∀ n, P15737813356297594565.a n = A161537 (n + 1)

end A161537

/-! ## A161537.P6372658509886152529

`lt[1, A001222(n+1)]+2+n`
-/

namespace A161537.P6372658509886152529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2 + n

end

end A161537.P6372658509886152529

namespace A161537

/-- `lt[1, A001222(n+1)]+2+n` -/
def P6372658509886152529.Spec : Prop :=
  ∀ n, (P6372658509886152529.a n : ℤ) = A161537 (n + 1)

end A161537

/-! ## A161537.P3405830149082960510

`lt[2, A000005(n+1)]+2+n`
-/

namespace A161537.P3405830149082960510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2 + n

end

end A161537.P3405830149082960510

namespace A161537

/-- `lt[2, A000005(n+1)]+2+n` -/
def P3405830149082960510.Spec : Prop :=
  ∀ n, (P3405830149082960510.a n : ℤ) = A161537 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3405830149082960510.correct : P3405830149082960510.Spec := by
  intro n
  simp only [A161537, Nat.add_sub_cancel, A161537.P3405830149082960510.f1, A161537.P3405830149082960510.f2, A161537.P3405830149082960510.a, A161537.P5701896001486132994.a, A000005, A000005.P16091521709108585461.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161537

/-! ## A161537.P795990129976721937

`lt[A000010(n+1), n]+2+n`
-/

namespace A161537.P795990129976721937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2 + n

end

end A161537.P795990129976721937

namespace A161537

/-- `lt[A000010(n+1), n]+2+n` -/
def P795990129976721937.Spec : Prop :=
  ∀ n, (P795990129976721937.a n : ℤ) = A161537 (n + 1)

end A161537

/-! ## A161537.P3901756239657329548

`lt[A006530(n+1), n]+2+n`
-/

namespace A161537.P3901756239657329548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2 + n

end

end A161537.P3901756239657329548

namespace A161537

/-- `lt[A006530(n+1), n]+2+n` -/
def P3901756239657329548.Spec : Prop :=
  ∀ n, (P3901756239657329548.a n : ℤ) = A161537 (n + 1)

end A161537

/-! ## A161537.P3232990658053801420

`lt[A020639(n+1), n]+2+n`
-/

namespace A161537.P3232990658053801420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2 + n

end

end A161537.P3232990658053801420

namespace A161537

/-- `lt[A020639(n+1), n]+2+n` -/
def P3232990658053801420.Spec : Prop :=
  ∀ n, (P3232990658053801420.a n : ℤ) = A161537 (n + 1)

end A161537

/-! ## A161537.P2011082130260266993

`eq[0, C(2, A000005(n+2))]+n+3`
-/

namespace A161537.P2011082130260266993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A000005 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + (n + 3)

end

end A161537.P2011082130260266993

namespace A161537

/-- `eq[0, C(2, A000005(n+2))]+n+3` -/
def P2011082130260266993.Spec : Prop :=
  ∀ n, (P2011082130260266993.a n : ℤ) = A161537 (n + 1)

end A161537

/-! ## A161537.P9286363877158333809

`A071228(n+1)/(n+1)+n+1`
-/

namespace A161537.P9286363877158333809
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071228 (n + 1) : ℚ) / (n + 1 : ℚ) + (n + 1 : ℚ)

end

end A161537.P9286363877158333809

namespace A161537

/-- `A071228(n+1)/(n+1)+n+1` -/
def P9286363877158333809.Spec : Prop :=
  ∀ n, P9286363877158333809.a n = (A161537 (n + 1) : ℚ)

end A161537

/-! ## A161537.P16135430358979689796

`lt[n+2, A000203(n+1)]+2+n`
-/

namespace A161537.P16135430358979689796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2 + n

end

end A161537.P16135430358979689796

namespace A161537

/-- `lt[n+2, A000203(n+1)]+2+n` -/
def P16135430358979689796.Spec : Prop :=
  ∀ n, (P16135430358979689796.a n : ℤ) = A161537 (n + 1)

end A161537

/-! ## A161537.P17654150373251514346

`A164028(n+1)+A020705(n)`
-/

namespace A161537.P17654150373251514346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164028 (n + 1) + A020705 n

end

end A161537.P17654150373251514346

namespace A161537

/-- `A164028(n+1)+A020705(n)` -/
def P17654150373251514346.Spec : Prop :=
  ∀ n, P17654150373251514346.a n = A161537 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17654150373251514346.correct : P17654150373251514346.Spec := by
  intro n
  simp only [A161537, Nat.add_sub_cancel, A161537.P17654150373251514346.a, A161537.P5701896001486132994.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A020705, A020705.P1213730512334166827.a, A164028, A164028.P16722215845011041546.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161537

/-! ## A161537.P9490076909308330481

`lt[1, ∑{e}[n+2, #]]+n+3`
-/

namespace A161537.P9490076909308330481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + (n + 3)

end

end A161537.P9490076909308330481

namespace A161537

/-- `lt[1, ∑{e}[n+2, #]]+n+3` -/
def P9490076909308330481.Spec : Prop :=
  ∀ n, (P9490076909308330481.a n : ℤ) = A161537 (n + 1)

end A161537

/-!
# A161538: Numbers n such that composite (n) + n is a prime, where composite (n) denotes the n-th composite number.

The programs for A161538, there is no canonical definition to state claims against.
-/

/-! ## A161538.P15486518445081506734

`A026238(A161542(1+n))`
-/

namespace A161538.P15486518445081506734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026238 (A161542 (1 + n)).toNat

end

end A161538.P15486518445081506734

/-! ## A161538.P16324803859185940560

`A161540(n+1)-A161542(n+1)`
-/

namespace A161538.P16324803859185940560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161540 (n + 1) - A161542 (n + 1)

end

end A161538.P16324803859185940560

/-! ## A161538.P4699290513699543949

`eq[1, A001222(A018252(n+1)+n)]`
-/

namespace A161538.P4699290513699543949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161538.P4699290513699543949

/-! ## A161538.P4681728052890573605

`eq[1, A010051(A018252(n+1)+n)]`
-/

namespace A161538.P4681728052890573605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161538.P4681728052890573605

/-! ## A161538.P17025610255069375284

`eq[1, A107279(A018252(n+1)+n)]`
-/

namespace A161538.P17025610255069375284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107279 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161538.P17025610255069375284

/-! ## A161538.P17013902829914779380

`eq[2, A000005(A018252(n+1)+n)]`
-/

namespace A161538.P17013902829914779380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161538.P17013902829914779380

/-! ## A161538.P12893921954493393272

`eq[2, A076984(A018252(n+1)+n)]`
-/

namespace A161538.P12893921954493393272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076984 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161538.P12893921954493393272

/-! ## A161538.P4305422022615297277

`eq[2, A303809(A018252(n+1)+n)]`
-/

namespace A161538.P4305422022615297277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303809 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161538.P4305422022615297277

/-! ## A161538.P9697598384521268046

`eq[1, A032741(comp[A006530(n+1)]+n)]`
-/

namespace A161538.P9697598384521268046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161538.P9697598384521268046

/-! ## A161538.P17432541710886844882

`lt[n+1, A020639(A018252(n+1)+n)]`
-/

namespace A161538.P17432541710886844882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161538.P17432541710886844882

/-!
# A161539: Numbers n such that composite (n) + n is a composite, where composite (n) denotes the n-th composite number.

The programs for A161539, there is no canonical definition to state claims against.
-/

/-! ## A161539.P14365337109287984470

`comp[A161538(1+n)-1]+1`
-/

namespace A161539.P14365337109287984470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161538 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A161539.P14365337109287984470

/-! ## A161539.P3109223155016191280

`lt[1, A001222(A018252(1+n)+n)]`
-/

namespace A161539.P3109223155016191280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A018252 (1 + n) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161539.P3109223155016191280

/-! ## A161539.P1839322236009497734

`lt[1, A072491(A018252(n+1)+n)]`
-/

namespace A161539.P1839322236009497734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072491 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161539.P1839322236009497734

/-! ## A161539.P17968314359302749836

`lt[1, A074206(A018252(n+1)+n)]`
-/

namespace A161539.P17968314359302749836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161539.P17968314359302749836

/-! ## A161539.P6914123737661843527

`lt[1, A078898(A018252(n+1)+n)]`
-/

namespace A161539.P6914123737661843527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161539.P6914123737661843527

/-! ## A161539.P674312822388329855

`lt[A080339(A018252(n+1)+n), 1]`
-/

namespace A161539.P674312822388329855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080339 (A018252 (n + 1) + (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A161539.P674312822388329855

/-! ## A161539.P2032925278851752327

`lt[1, A082023(A018252(n+1)+n)]`
-/

namespace A161539.P2032925278851752327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082023 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161539.P2032925278851752327

/-! ## A161539.P8754110045583682237

`lt[1, A166974(A018252(n+1)+n)]`
-/

namespace A161539.P8754110045583682237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166974 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161539.P8754110045583682237

/-! ## A161539.P4707737630740665954

`lt[1, A223135(A018252(n+1)+n)]`
-/

namespace A161539.P4707737630740665954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223135 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161539.P4707737630740665954

/-! ## A161539.P6102383538361888165

`lt[2, A000005(A018252(n+1)+n)]`
-/

namespace A161539.P6102383538361888165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A018252 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161539.P6102383538361888165

/-!
# A161540: Primes which are the sum of a smaller n and its composite(n) subscript. A002808 + a(n) (= prime).

The programs for A161540, the canonical program `A161540.P11595900627706559669` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161540 has offset 1).

The definition of A161540 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161540.P11595900627706559669

`p?[A161537(n+1)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A161540

/-- `p?[A161537(n+1)]` -/
def P11595900627706559669.Spec : Prop :=
  ∀ n, P11595900627706559669.a n = A161540 (n + 1)

theorem P11595900627706559669.correct : P11595900627706559669.Spec := by
  intro n
  simp only [A161540, Nat.add_sub_cancel]

end A161540

/-! ## A161540.P11873168023809315048

`p?[Δ[A051349(n)]+n]`
-/

namespace A161540.P11873168023809315048
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161540.P11873168023809315048

namespace A161540

/-- `p?[Δ[A051349(n)]+n]` -/
def P11873168023809315048.Spec : Prop :=
  ∀ n, P11873168023809315048.a n = A161540 (n + 1)

end A161540

/-! ## A161540.P4436748661016997707

`p?[A171504(n+1)-1]`
-/

namespace A161540.P4436748661016997707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171504 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161540.P4436748661016997707

namespace A161540

/-- `p?[A171504(n+1)-1]` -/
def P4436748661016997707.Spec : Prop :=
  ∀ n, P4436748661016997707.a n = A161540 (n + 1)

end A161540

/-! ## A161540.P11897975783368684088

`p?[A018252(n+1)+n]`
-/

namespace A161540.P11897975783368684088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161540.P11897975783368684088

namespace A161540

/-- `p?[A018252(n+1)+n]` -/
def P11897975783368684088.Spec : Prop :=
  ∀ n, P11897975783368684088.a n = A161540 (n + 1)

end A161540

/-! ## A161540.P11455091670832230545

`p?[A079696(n+1)+n]`
-/

namespace A161540.P11455091670832230545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079696 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161540.P11455091670832230545

namespace A161540

/-- `p?[A079696(n+1)+n]` -/
def P11455091670832230545.Spec : Prop :=
  ∀ n, P11455091670832230545.a n = A161540 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11455091670832230545.correct : P11455091670832230545.Spec := by
  intro n
  simp only [A161540, Nat.add_sub_cancel, A161540.P11455091670832230545.f1, A161540.P11455091670832230545.a, A161540.P11595900627706559669.f1, A161540.P11595900627706559669.a, A079696, A079696.P2621453534582977077.a, A161537, A161537.P5701896001486132994.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161540

/-! ## A161540.P5674340094476320240

`p?[A141468(n+2)+n]`
-/

namespace A161540.P5674340094476320240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161540.P5674340094476320240

namespace A161540

/-- `p?[A141468(n+2)+n]` -/
def P5674340094476320240.Spec : Prop :=
  ∀ n, P5674340094476320240.a n = A161540 (n + 1)

end A161540

/-! ## A161540.P10706721938360566833

`p?[∑[A054546(n+1)]+n]`
-/

namespace A161540.P10706721938360566833
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054546 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161540.P10706721938360566833

namespace A161540

/-- `p?[∑[A054546(n+1)]+n]` -/
def P10706721938360566833.Spec : Prop :=
  ∀ n, P10706721938360566833.a n = A161540 (n + 1)

end A161540

/-! ## A161540.P17306683565261496327

`p?[comp[A006530(n+1)]+n]`
-/

namespace A161540.P17306683565261496327
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A161540.P17306683565261496327

namespace A161540

/-- `p?[comp[A006530(n+1)]+n]` -/
def P17306683565261496327.Spec : Prop :=
  ∀ n, (P17306683565261496327.a n : ℤ) = A161540 (n + 1)

end A161540

/-! ## A161540.P519008037397697197

`p?[comp[A008578(n+1)]+n]`
-/

namespace A161540.P519008037397697197
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A161540.P519008037397697197

namespace A161540

/-- `p?[comp[A008578(n+1)]+n]` -/
def P519008037397697197.Spec : Prop :=
  ∀ n, (P519008037397697197.a n : ℤ) = A161540 (n + 1)

end A161540

/-! ## A161540.P16266049261278812920

`p?[comp[A020639(n+1)]+n]`
-/

namespace A161540.P16266049261278812920
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A161540.P16266049261278812920

namespace A161540

/-- `p?[comp[A020639(n+1)]+n]` -/
def P16266049261278812920.Spec : Prop :=
  ∀ n, (P16266049261278812920.a n : ℤ) = A161540 (n + 1)

end A161540

/-! ## A161540.P15219490505342523649

`p?[comp[A025473(n+1)]+n]`
-/

namespace A161540.P15219490505342523649
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025473 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A161540.P15219490505342523649

namespace A161540

/-- `p?[comp[A025473(n+1)]+n]` -/
def P15219490505342523649.Spec : Prop :=
  ∀ n, (P15219490505342523649.a n : ℤ) = A161540 (n + 1)

end A161540

/-! ## A161540.P7248968076788044723

`p?[comp[A182986(n+1)]+n]`
-/

namespace A161540.P7248968076788044723
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A161540.P7248968076788044723

namespace A161540

/-- `p?[comp[A182986(n+1)]+n]` -/
def P7248968076788044723.Spec : Prop :=
  ∀ n, (P7248968076788044723.a n : ℤ) = A161540 (n + 1)

end A161540

/-! ## A161540.P17339914386266789106

`p?[A222307(2*n+1)+n]`
-/

namespace A161540.P17339914386266789106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161540.P17339914386266789106

namespace A161540

/-- `p?[A222307(2*n+1)+n]` -/
def P17339914386266789106.Spec : Prop :=
  ∀ n, P17339914386266789106.a n = A161540 (n + 1)

end A161540

/-! ## A161540.P13829108046950306680

`filter[A161537(n+1), A010051(#)]`
-/

namespace A161540.P13829108046950306680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A161540.P13829108046950306680

namespace A161540

/-- `filter[A161537(n+1), A010051(#)]` -/
def P13829108046950306680.Spec : Prop :=
  ∀ n, P13829108046950306680.a n = A161540 (n + 1)

end A161540

/-! ## A161540.P6374434482938837781

`∩[A000040(n+1), A161537(n+1)]`
-/

namespace A161540.P6374434482938837781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161540.P6374434482938837781

namespace A161540

/-- `∩[A000040(n+1), A161537(n+1)]` -/
def P6374434482938837781.Spec : Prop :=
  ∀ n, (P6374434482938837781.a n : ℤ) = A161540 (n + 1)

end A161540

/-! ## A161540.P7373904935085851457

`∩[A006005(n+1), A161537(n+1)]`
-/

namespace A161540.P7373904935085851457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161540.P7373904935085851457

namespace A161540

/-- `∩[A006005(n+1), A161537(n+1)]` -/
def P7373904935085851457.Spec : Prop :=
  ∀ n, (P7373904935085851457.a n : ℤ) = A161540 (n + 1)

end A161540

/-! ## A161540.P10784611661115626460

`∩[A008578(n+1), A161537(n+1)]`
-/

namespace A161540.P10784611661115626460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161540.P10784611661115626460

namespace A161540

/-- `∩[A008578(n+1), A161537(n+1)]` -/
def P10784611661115626460.Spec : Prop :=
  ∀ n, (P10784611661115626460.a n : ℤ) = A161540 (n + 1)

end A161540

/-! ## A161540.P18282043130086748201

`∩[A033946(n+1), A161537(n+1)]`
-/

namespace A161540.P18282043130086748201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161540.P18282043130086748201

namespace A161540

/-- `∩[A033946(n+1), A161537(n+1)]` -/
def P18282043130086748201.Spec : Prop :=
  ∀ n, (P18282043130086748201.a n : ℤ) = A161540 (n + 1)

end A161540

/-! ## A161540.P16350260477167748294

`∩[A045344(n+1), A161537(n+1)]`
-/

namespace A161540.P16350260477167748294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161540.P16350260477167748294

namespace A161540

/-- `∩[A045344(n+1), A161537(n+1)]` -/
def P16350260477167748294.Spec : Prop :=
  ∀ n, (P16350260477167748294.a n : ℤ) = A161540 (n + 1)

end A161540

/-!
# A161541: Composite which are the sum of a smaller n and its composite(n) subscript A002808 + a(n) (= composite).

The programs for A161541, there is no canonical definition to state claims against.
-/

/-! ## A161541.P5283355444290217297

`A161537(A161539(1+n))`
-/

namespace A161541.P5283355444290217297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (A161539 (1 + n)).toNat

end

end A161541.P5283355444290217297

/-! ## A161541.P18242922821343892928

`filter[A161537(1+n), A005171(#)]`
-/

namespace A161541.P18242922821343892928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A161541.P18242922821343892928

/-! ## A161541.P17476474910736622295

`filter[A161537(1+n), A066247(#)]`
-/

namespace A161541.P17476474910736622295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A161541.P17476474910736622295

/-! ## A161541.P17075233523854015462

`A161543(n+1)+A161539(n+1)`
-/

namespace A161541.P17075233523854015462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161543 (n + 1) + A161539 (n + 1)

end

end A161541.P17075233523854015462

/-! ## A161541.P3844803223537077764

`∩[A002808(n+1), A161537(n+1)]`
-/

namespace A161541.P3844803223537077764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161541.P3844803223537077764

/-! ## A161541.P143958374847982964

`∩[A018252(n+1), A161537(n+1)]`
-/

namespace A161541.P143958374847982964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161541.P143958374847982964

/-! ## A161541.P17933211789470810632

`∩[A056653(n+1), A161537(n+1)]`
-/

namespace A161541.P17933211789470810632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161541.P17933211789470810632

/-! ## A161541.P2594028322426641524

`∩[A065090(n+1), A161537(n+1)]`
-/

namespace A161541.P2594028322426641524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161541.P2594028322426641524

/-! ## A161541.P694160848604710377

`∩[A141468(n+1), A161537(n+1)]`
-/

namespace A161541.P694160848604710377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161541.P694160848604710377

/-! ## A161541.P2182759636419120022

`∩[A161537(n+1), A171581(n+1)]`
-/

namespace A161541.P2182759636419120022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161537 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161541.P2182759636419120022

/-!
# A161542: m-th composite composite(m) is included iff composite(m) + m is prime.

The programs for A161542, the canonical program `A161542.P13832799179824774982` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161542 has offset 1).

The definition of A161542 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161542.P13832799179824774982

`record[A006530(A161537(n+1))-(n+1)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A161542

/-- `record[A006530(A161537(n+1))-(n+1)]` -/
def P13832799179824774982.Spec : Prop :=
  ∀ n, P13832799179824774982.a n = A161542 (n + 1)

theorem P13832799179824774982.correct : P13832799179824774982.Spec := by
  intro n
  simp only [A161542, Nat.add_sub_cancel]

end A161542

/-! ## A161542.P3246305834706824943

`record[A020639(A002808(n+1)+n+1)-(n+1)]`
-/

namespace A161542.P3246305834706824943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A002808 (n + 1) + (n + 1 : ℤ)).toNat - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161542.P3246305834706824943

namespace A161542

/-- `record[A020639(A002808(n+1)+n+1)-(n+1)]` -/
def P3246305834706824943.Spec : Prop :=
  ∀ n, P3246305834706824943.a n = A161542 (n + 1)

end A161542

/-! ## A161542.P11776340039897836143

`record[A002808(n+1)/A001222(A161537(n+1))]`
-/

namespace A161542.P11776340039897836143
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002808 (n + 1) : ℚ) / (A001222 (A161537 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161542.P11776340039897836143

namespace A161542

/-- `record[A002808(n+1)/A001222(A161537(n+1))]` -/
def P11776340039897836143.Spec : Prop :=
  ∀ n, P11776340039897836143.a n = (A161542 (n + 1) : ℚ)

end A161542

/-! ## A161542.P6902278037409826277

`record[A018252(n+2)%A020639(A161537(n+1))]`
-/

namespace A161542.P6902278037409826277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A018252 (n + 2)) (A020639 (A161537 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161542.P6902278037409826277

namespace A161542

/-- `record[A018252(n+2)%A020639(A161537(n+1))]` -/
def P6902278037409826277.Spec : Prop :=
  ∀ n, P6902278037409826277.a n = A161542 (n + 1)

end A161542

/-! ## A161542.P8126892364833286094

`record[A001478(n+1)+A014963(A161537(n+1))]`
-/

namespace A161542.P8126892364833286094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + A014963 (A161537 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161542.P8126892364833286094

namespace A161542

/-- `record[A001478(n+1)+A014963(A161537(n+1))]` -/
def P8126892364833286094.Spec : Prop :=
  ∀ n, P8126892364833286094.a n = A161542 (n + 1)

end A161542

/-! ## A161542.P15571388674674112570

`A002808(A161538(n+1))`
-/

namespace A161542.P15571388674674112570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (A161538 (n + 1)).toNat

end

end A161542.P15571388674674112570

namespace A161542

/-- `A002808(A161538(n+1))` -/
def P15571388674674112570.Spec : Prop :=
  ∀ n, P15571388674674112570.a n = A161542 (n + 1)

end A161542

/-! ## A161542.P10902639268644807178

`A018252(A161538(n+1)+1)`
-/

namespace A161542.P10902639268644807178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (A161538 (n + 1) + 1).toNat

end

end A161542.P10902639268644807178

namespace A161542

/-- `A018252(A161538(n+1)+1)` -/
def P10902639268644807178.Spec : Prop :=
  ∀ n, P10902639268644807178.a n = A161542 (n + 1)

end A161542

/-! ## A161542.P13710173486392939388

`A065090(A161538(n+1)+2)`
-/

namespace A161542.P13710173486392939388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (A161538 (n + 1) + 2).toNat

end

end A161542.P13710173486392939388

namespace A161542

/-- `A065090(A161538(n+1)+2)` -/
def P13710173486392939388.Spec : Prop :=
  ∀ n, P13710173486392939388.a n = A161542 (n + 1)

end A161542

/-! ## A161542.P16957742509714250120

`A067747(2*A161538(n+1))`
-/

namespace A161542.P16957742509714250120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (2 * A161538 (n + 1)).toNat

end

end A161542.P16957742509714250120

namespace A161542

/-- `A067747(2*A161538(n+1))` -/
def P16957742509714250120.Spec : Prop :=
  ∀ n, P16957742509714250120.a n = A161542 (n + 1)

end A161542

/-! ## A161542.P3780538663505287546

`A161540(n+1)-A161538(n+1)`
-/

namespace A161542.P3780538663505287546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161540 (n + 1) - A161538 (n + 1)

end

end A161542.P3780538663505287546

namespace A161542

/-- `A161540(n+1)-A161538(n+1)` -/
def P3780538663505287546.Spec : Prop :=
  ∀ n, P3780538663505287546.a n = A161542 (n + 1)

end A161542

/-!
# A161543: The m-th composite number composite(m) is a term iff composite(m) + m is composite.

The programs for A161543, there is no canonical definition to state claims against.
-/

/-! ## A161543.P14835522055946091034

`A002808(A161539(1+n))`
-/

namespace A161543.P14835522055946091034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (A161539 (1 + n)).toNat

end

end A161543.P14835522055946091034

/-! ## A161543.P9362355209251217278

`A018252(A161539(n+1)+1)`
-/

namespace A161543.P9362355209251217278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (A161539 (n + 1) + 1).toNat

end

end A161543.P9362355209251217278

/-! ## A161543.P15169700634610707193

`A065090(A161539(n+1)+2)`
-/

namespace A161543.P15169700634610707193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (A161539 (n + 1) + 2).toNat

end

end A161543.P15169700634610707193

/-! ## A161543.P16311552643629128207

`A141468(A161539(n+1)+2)`
-/

namespace A161543.P16311552643629128207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (A161539 (n + 1) + 2).toNat

end

end A161543.P16311552643629128207

/-! ## A161543.P17589865543519246190

`A067747(2*A161539(n+1))`
-/

namespace A161543.P17589865543519246190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (2 * A161539 (n + 1)).toNat

end

end A161543.P17589865543519246190

/-! ## A161543.P5838114829789811577

`A161541(n+1)-A161539(n+1)`
-/

namespace A161543.P5838114829789811577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161541 (n + 1) - A161539 (n + 1)

end

end A161543.P5838114829789811577

/-!
# A161546: Composite numbers whose Spanish names have a composite number of letters.

The programs for A161546, there is no canonical definition to state claims against.
-/

/-! ## A161546.P14448460109618552093

`eq[0, A127786(A305812(A103889(n+1)))]`
-/

namespace A161546.P14448460109618552093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127786 (A305812 (A103889 (n + 1)).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161546.P14448460109618552093

/-! ## A161546.P3479270277318968388

`A018252(lt[A343175(n+1), A008306(3*n+2)])`
-/

namespace A161546.P3479270277318968388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343175 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008306 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A161546.P3479270277318968388

/-!
# A161547: Composite numbers whose Spanish names have a prime number of letters.

The programs for A161547, there is no canonical definition to state claims against.
-/

/-! ## A161547.P17390161901013671746

`eq[A055671(n), A244417(A011762(n))]`
-/

namespace A161547.P17390161901013671746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244417 (A011762 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161547.P17390161901013671746

/-! ## A161547.P9065683034472719599

`filter[A151716(n+1), A066247(#)]`
-/

namespace A161547.P9065683034472719599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151716 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A161547.P9065683034472719599

/-! ## A161547.P2622662894336041110

`filter[A151716(n+2), A005171(#)]`
-/

namespace A161547.P2622662894336041110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151716 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A161547.P2622662894336041110

/-! ## A161547.P3192668883199763243

`∩[A002808(n+1), A151716(n+1)]`
-/

namespace A161547.P3192668883199763243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151716 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161547.P3192668883199763243

/-! ## A161547.P11509589655545437366

`∩[A062973(n+1), A151716(n+1)]`
-/

namespace A161547.P11509589655545437366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062973 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151716 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161547.P11509589655545437366

/-!
# A161549: a(n) = 2*n^2 + 14*n + 1.

The programs for A161549, the canonical program `A161549.P10873518887571627308` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161549 has offset 0).

The definition of A161549 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n²+14*n+1` (program `A161549.P10873518887571627308`, by `A161549.P10873518887571627308.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161549.P3176536067416219465

`ogf((1+14x-11x^2)/(1-3x+3x^2-x^3))`
-/

namespace A161549.P3176536067416219465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 14, -11] [1, -3, 3, -1] n

end

end A161549.P3176536067416219465

namespace A161549

/-- `ogf((1+14x-11x^2)/(1-3x+3x^2-x^3))` -/
def P3176536067416219465.Spec : Prop :=
  ∀ n, P3176536067416219465.a n = A161549 n

/-- Found by the tactic `generating_function`. -/
theorem P3176536067416219465.correct : P3176536067416219465.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161549, Nat.add_sub_cancel, A161549.P3176536067416219465.a, A161549.P10873518887571627308.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161549

/-! ## A161549.P10873518887571627308

`2*n²+14*n+1`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161549

/-- `2*n²+14*n+1` -/
def P10873518887571627308.Spec : Prop :=
  ∀ n, (P10873518887571627308.a n : ℤ) = A161549 n

theorem P10873518887571627308.correct : P10873518887571627308.Spec := by
  intro n
  simp only [A161549]

end A161549

/-! ## A161549.P14229664742363386013

`a(n-1)+4*n+12` with `a(0)=1`
-/

namespace A161549.P14229664742363386013
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 4 * n + 12

end

end A161549.P14229664742363386013

namespace A161549

/-- `a(n-1)+4*n+12` -/
def P14229664742363386013.Spec : Prop :=
  ∀ n, (P14229664742363386013.a n : ℤ) = A161549 n

/-- Found by the tactic `induction_first_order`. -/
theorem P14229664742363386013.correct : P14229664742363386013.Spec := by
  intro n
  induction n with
  | zero => simp [A161549, A161549.P14229664742363386013.a, A161549.P10873518887571627308.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A161549, Nat.add_sub_cancel, A161549.P14229664742363386013.a, A161549.P10873518887571627308.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A161549

/-! ## A161549.P14569101928604479568

`∑[4+a(n-1)]` with `a(0)=1, a(1)=16`
-/

namespace A161549.P14569101928604479568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 16] fun n f1 =>
  4 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161549.P14569101928604479568

namespace A161549

/-- `∑[4+a(n-1)]` -/
def P14569101928604479568.Spec : Prop :=
  ∀ n, (P14569101928604479568.a n : ℤ) = A161549 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14569101928604479568.correct : P14569101928604479568.Spec := by
  sequence_tactic Tactics.keepers_merged [A161549] [A161549.P14569101928604479568.f1, A161549.P14569101928604479568.a, A161549.P10873518887571627308.a] []

end A161549

/-! ## A161549.P11827863828947068669

`or(1, 2*n*(n+7))`
-/

namespace A161549.P11827863828947068669
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * (n * (n + 7)))

end

end A161549.P11827863828947068669

namespace A161549

/-- `or(1, 2*n*(n+7))` -/
def P11827863828947068669.Spec : Prop :=
  ∀ n, (P11827863828947068669.a n : ℤ) = A161549 n

end A161549

/-! ## A161549.P6166027115971360720

`xor(1, 2*(7+n)*n)`
-/

namespace A161549.P6166027115971360720
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * (7 + n) * n)

end

end A161549.P6166027115971360720

namespace A161549

/-- `xor(1, 2*(7+n)*n)` -/
def P6166027115971360720.Spec : Prop :=
  ∀ n, (P6166027115971360720.a n : ℤ) = A161549 n

end A161549

/-! ## A161549.P4164766079673301397

`a(n-1)+4*(n+3)` with `a(0)=1`
-/

namespace A161549.P4164766079673301397
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 4 * (n + 3)

end

end A161549.P4164766079673301397

namespace A161549

/-- `a(n-1)+4*(n+3)` -/
def P4164766079673301397.Spec : Prop :=
  ∀ n, (P4164766079673301397.a n : ℤ) = A161549 n

/-- Found by the tactic `induction_first_order`. -/
theorem P4164766079673301397.correct : P4164766079673301397.Spec := by
  intro n
  induction n with
  | zero => simp [A161549, A161549.P4164766079673301397.a, A161549.P10873518887571627308.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A161549, Nat.add_sub_cancel, A161549.P4164766079673301397.a, A161549.P10873518887571627308.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A161549

/-! ## A161549.P5219891509996551955

`Δ[(n+3)²+(n+2)²]+a(n-1)` with `a(0)=1`
-/

namespace A161549.P5219891509996551955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 3) ^ 2 + (n + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + a (n - 1)

end

end A161549.P5219891509996551955

namespace A161549

/-- `Δ[(n+3)²+(n+2)²]+a(n-1)` -/
def P5219891509996551955.Spec : Prop :=
  ∀ n, P5219891509996551955.a n = A161549 n

/-- Found by the tactic `induction_first_order`. -/
theorem P5219891509996551955.correct : P5219891509996551955.Spec := by
  intro n
  induction n with
  | zero => simp [A161549, A161549.P5219891509996551955.f1, A161549.P5219891509996551955.a, A161549.P10873518887571627308.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A161549, Nat.add_sub_cancel, A161549.P5219891509996551955.f1, A161549.P5219891509996551955.a, A161549.P10873518887571627308.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A161549

/-! ## A161549.P1656209058752890564

`∑[gcd(4*(n+3), A073097(2*n))]`
-/

namespace A161549.P1656209058752890564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (4 * (n + 3) : ℤ) (A073097 (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161549.P1656209058752890564

namespace A161549

/-- `∑[gcd(4*(n+3), A073097(2*n))]` -/
def P1656209058752890564.Spec : Prop :=
  ∀ n, (P1656209058752890564.a n : ℤ) = A161549 n

end A161549

/-! ## A161549.P12651818757151569244

`abs(1-A017545(n)-A046092(n))`
-/

namespace A161549.P12651818757151569244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A017545 n - A046092 n|

end

end A161549.P12651818757151569244

namespace A161549

/-- `abs(1-A017545(n)-A046092(n))` -/
def P12651818757151569244.Spec : Prop :=
  ∀ n, P12651818757151569244.a n = A161549 n

end A161549

/-! ## A161549.P4510864546982349477

`∑[record[A019425(n+8)]]`
-/

namespace A161549.P4510864546982349477
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019425 (n + 8)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161549.P4510864546982349477

namespace A161549

/-- `∑[record[A019425(n+8)]]` -/
def P4510864546982349477.Spec : Prop :=
  ∀ n, P4510864546982349477.a n = A161549 n

end A161549

/-! ## A161549.P7149481077812466284

`∑[A008574(A062545(n)-n)]`
-/

namespace A161549.P7149481077812466284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A062545 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161549.P7149481077812466284

namespace A161549

/-- `∑[A008574(A062545(n)-n)]` -/
def P7149481077812466284.Spec : Prop :=
  ∀ n, P7149481077812466284.a n = A161549 n

end A161549

/-! ## A161549.P2022389807658342997

`∑[A008574(A089389(2*(n+1)))]`
-/

namespace A161549.P2022389807658342997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A089389 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161549.P2022389807658342997

namespace A161549

/-- `∑[A008574(A089389(2*(n+1)))]` -/
def P2022389807658342997.Spec : Prop :=
  ∀ n, P2022389807658342997.a n = A161549 n

end A161549

/-! ## A161549.P8981707204130507279

`record[A001844(n)-16*n]`
-/

namespace A161549.P8981707204130507279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 n - (16 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161549.P8981707204130507279

namespace A161549

/-- `record[A001844(n)-16*n]` -/
def P8981707204130507279.Spec : Prop :=
  ∀ n, P8981707204130507279.a n = A161549 n

end A161549

/-! ## A161549.P1289800901308334004

`A093544(∑[n+3]-2)`
-/

namespace A161549.P1289800901308334004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093544 (∑ j ∈ Finset.range (n + 1), f1 j - 2)

end

end A161549.P1289800901308334004

namespace A161549

/-- `A093544(∑[n+3]-2)` -/
def P1289800901308334004.Spec : Prop :=
  ∀ n, P1289800901308334004.a n = A161549 n

end A161549

/-! ## A161549.P15138796176376352667

`A016813(∑[n+3]-3)`
-/

namespace A161549.P15138796176376352667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 (∑ j ∈ Finset.range (n + 1), f1 j - 3)

end

end A161549.P15138796176376352667

namespace A161549

/-- `A016813(∑[n+3]-3)` -/
def P15138796176376352667.Spec : Prop :=
  ∀ n, P15138796176376352667.a n = A161549 n

end A161549

/-! ## A161549.P10276474596057717995

`∑[A004526(A325516(∑[n+3]))]`
-/

namespace A161549.P10276474596057717995
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A325516 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161549.P10276474596057717995

namespace A161549

/-- `∑[A004526(A325516(∑[n+3]))]` -/
def P10276474596057717995.Spec : Prop :=
  ∀ n, P10276474596057717995.a n = A161549 n

end A161549

/-!
# A161550: Largest prime <= n^2+n.

The programs for A161550, the canonical program `A161550.P16972993627378925115` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161550 has offset 1).

The definition of A161550 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161550.P16972993627378925115

`A151799((n+1)*(n+2)+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A161550

/-- `A151799((n+1)*(n+2)+1)` -/
def P16972993627378925115.Spec : Prop :=
  ∀ n, P16972993627378925115.a n = A161550 (n + 1)

theorem P16972993627378925115.correct : P16972993627378925115.Spec := by
  intro n
  simp only [A161550, Nat.add_sub_cancel]

end A161550

/-! ## A161550.P14490817889954674957

`A007917((n+1)²+n+1)`
-/

namespace A161550.P14490817889954674957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007917 ((n + 1) ^ 2 + (n + 1))

end

end A161550.P14490817889954674957

namespace A161550

/-- `A007917((n+1)²+n+1)` -/
def P14490817889954674957.Spec : Prop :=
  ∀ n, P14490817889954674957.a n = A161550 (n + 1)

end A161550

/-! ## A161550.P12047487544554819809

`2*∑[n+1]-A289357(n+1)`
-/

namespace A161550.P12047487544554819809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) - A289357 (n + 1)

end

end A161550.P12047487544554819809

namespace A161550

/-- `2*∑[n+1]-A289357(n+1)` -/
def P12047487544554819809.Spec : Prop :=
  ∀ n, P12047487544554819809.a n = A161550 (n + 1)

end A161550

/-! ## A161550.P410184500239076804

`A000040(∑[A108309(n+1)]+1)`
-/

namespace A161550.P410184500239076804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108309 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A161550.P410184500239076804

namespace A161550

/-- `A000040(∑[A108309(n+1)]+1)` -/
def P410184500239076804.Spec : Prop :=
  ∀ n, P410184500239076804.a n = A161550 (n + 1)

end A161550

/-! ## A161550.P3675685944700519421

`A151799(1+2*C(n+2, 2))`
-/

namespace A161550.P3675685944700519421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (1 + 2 * Nat.choose (n + 2) 2)

end

end A161550.P3675685944700519421

namespace A161550

/-- `A151799(1+2*C(n+2, 2))` -/
def P3675685944700519421.Spec : Prop :=
  ∀ n, P3675685944700519421.a n = A161550 (n + 1)

end A161550

/-! ## A161550.P5401165009759923874

`A050376(A302778((n+1)*(n+2)))`
-/

namespace A161550.P5401165009759923874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050376 (A302778 ((n + 1) * (n + 2))).toNat

end

end A161550.P5401165009759923874

namespace A161550

/-- `A050376(A302778((n+1)*(n+2)))` -/
def P5401165009759923874.Spec : Prop :=
  ∀ n, P5401165009759923874.a n = A161550 (n + 1)

end A161550

/-! ## A161550.P8028485484562494911

`A081259(A007980(n))`
-/

namespace A161550.P8028485484562494911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081259 (A007980 n).toNat

end

end A161550.P8028485484562494911

namespace A161550

/-- `A081259(A007980(n))` -/
def P8028485484562494911.Spec : Prop :=
  ∀ n, P8028485484562494911.a n = A161550 (n + 1)

end A161550

/-! ## A161550.P15482290378573755787

`A060308(∑[n+1])`
-/

namespace A161550.P15482290378573755787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060308 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A161550.P15482290378573755787

namespace A161550

/-- `A060308(∑[n+1])` -/
def P15482290378573755787.Spec : Prop :=
  ∀ n, P15482290378573755787.a n = A161550 (n + 1)

end A161550

/-! ## A161550.P6625194897127868289

`A000040(A099802(∑[n+1]))`
-/

namespace A161550.P6625194897127868289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A099802 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A161550.P6625194897127868289

namespace A161550

/-- `A000040(A099802(∑[n+1]))` -/
def P6625194897127868289.Spec : Prop :=
  ∀ n, P6625194897127868289.a n = A161550 (n + 1)

end A161550

/-! ## A161550.P3572538137282873276

`A065769(A151800((n+2)*(n+1)))`
-/

namespace A161550.P3572538137282873276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065769 (A151800 ((n + 2) * (n + 1))).toNat

end

end A161550.P3572538137282873276

namespace A161550

/-- `A065769(A151800((n+2)*(n+1)))` -/
def P3572538137282873276.Spec : Prop :=
  ∀ n, P3572538137282873276.a n = A161550 (n + 1)

end A161550

/-! ## A161550.P17467912348995673296

`p?[A002262(n+2)*A060308(n+1)]`
-/

namespace A161550.P17467912348995673296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (n + 2) * A060308 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161550.P17467912348995673296

namespace A161550

/-- `p?[A002262(n+2)*A060308(n+1)]` -/
def P17467912348995673296.Spec : Prop :=
  ∀ n, P17467912348995673296.a n = A161550 (n + 1)

end A161550

/-!
# A161552: E.g.f. satisfies: A(x,y) = exp(x*y*exp(x*A(x,y))).

The programs for A161552, the canonical program `A161552.P13157273873934043573` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161552 has offset 0).

The definition of A161552 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161552.P13157273873934043573

`C(row(n), col(n))*(row(n)-col(n)+1)^(col(n)-1)*col(n)^(row(n)-col(n))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161552

/-- `C(row(n), col(n))*(row(n)-col(n)+1)^(col(n)-1)*col(n)^(row(n)-col(n))` -/
def P13157273873934043573.Spec : Prop :=
  ∀ n, P13157273873934043573.a n = (A161552 n : ℚ)

end A161552

/-! ## A161552.P2623612057955738276

`A003992(abs(1-n))*A059297(n)`
-/

namespace A161552.P2623612057955738276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003992 |1 - (n : ℤ)|.toNat * A059297 n

end

end A161552.P2623612057955738276

namespace A161552

/-- `A003992(abs(1-n))*A059297(n)` -/
def P2623612057955738276.Spec : Prop :=
  ∀ n, P2623612057955738276.a n = A161552 n

end A161552

/-! ## A161552.P5711489546993257673

`A009998(A056943(n))*A059297(n)`
-/

namespace A161552.P5711489546993257673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009998 (A056943 n).toNat * A059297 n

end

end A161552.P5711489546993257673

namespace A161552

/-- `A009998(A056943(n))*A059297(n)` -/
def P5711489546993257673.Spec : Prop :=
  ∀ n, P5711489546993257673.a n = A161552 n

end A161552

/-! ## A161552.P10266497919290760150

`A007318(n)*A055570(A123125(n))`
-/

namespace A161552.P10266497919290760150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A055570 (A123125 n).toNat

end

end A161552.P10266497919290760150

namespace A161552

/-- `A007318(n)*A055570(A123125(n))` -/
def P10266497919290760150.Spec : Prop :=
  ∀ n, P10266497919290760150.a n = A161552 n

end A161552

/-! ## A161552.P3382461909511077743

`A055570(A123125(n))*A091918(n)`
-/

namespace A161552.P3382461909511077743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055570 (A123125 n).toNat * A091918 n

end

end A161552.P3382461909511077743

namespace A161552

/-- `A055570(A123125(n))*A091918(n)` -/
def P3382461909511077743.Spec : Prop :=
  ∀ n, P3382461909511077743.a n = A161552 n

end A161552

/-!
# A161553: Table which contains in row n the fundamental Pisano period of the Fibonacci sequence (mod n).

The programs for A161553, there is no canonical definition to state claims against.
-/

/-! ## A161553.P5225135135138908016

`A001842(record[A000211(A029916(n))])`
-/

namespace A161553.P5225135135138908016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000211 (A029916 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001842 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A161553.P5225135135138908016

/-! ## A161553.P12650811953927856810

`A308427(A105543(n)+A059995(n))`
-/

namespace A161553.P12650811953927856810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308427 (A105543 n + A059995 n).toNat

end

end A161553.P12650811953927856810

/-! ## A161553.P2561773246129454748

`A280748(∑[n-floor((n+1)/6)]-n+7)`
-/

namespace A161553.P2561773246129454748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ⌊(n + 1 : ℚ) / 6⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280748 (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ) + 7).toNat

end

end A161553.P2561773246129454748

/-! ## A161553.P15997633015776044950

`A146093(A034297(n)+3)`
-/

namespace A161553.P15997633015776044950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146093 (A034297 n + 3).toNat

end

end A161553.P15997633015776044950

/-! ## A161553.P9877089898090526610

`A315327(A182522(n))%3`
-/

namespace A161553.P9877089898090526610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A315327 (A182522 n).toNat) 3

end

end A161553.P9877089898090526610

/-!
# A161555: Numerators of sequence of fractions of primes that minimize absolute value of difference between the fractions and 1/4.

The programs for A161555, there is no canonical definition to state claims against.
-/

/-! ## A161555.P11132197728461371374

`A006530(a(n-1)*A024698(n+1))` with `a(0)=2`
-/

namespace A161555.P11132197728461371374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A006530 (a (n - 1) * A024698 (n + 1)).toNat

end

end A161555.P11132197728461371374

/-!
# A161556: Exponential Riordan array [1 + (sqrt(Pi)/2)*x*exp(x^2/4)*erf(x/2), x].

The programs for A161556, the canonical program `A161556.P15517187539568904594` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161556 has offset 0).

The definition of A161556 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161556.P2816833721068900202

`A081123(C(row(n)+2, 2)-(n+1))*A119467(n)`
-/

namespace A161556.P2816833721068900202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081123 (Nat.choose (SequenceMachineLib.triRow n + 2) 2 - (n + 1)) * A119467 n

end

end A161556.P2816833721068900202

namespace A161556

/-- `A081123(C(row(n)+2, 2)-(n+1))*A119467(n)` -/
def P2816833721068900202.Spec : Prop :=
  ∀ n, P2816833721068900202.a n = A161556 n

end A161556

/-! ## A161556.P15517187539568904594

`A072346(A025581(n))*A119467(n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A161556

/-- `A072346(A025581(n))*A119467(n)` -/
def P15517187539568904594.Spec : Prop :=
  ∀ n, P15517187539568904594.a n = A161556 n

theorem P15517187539568904594.correct : P15517187539568904594.Spec := by
  intro n
  simp only [A161556]

end A161556

/-! ## A161556.P9682370586550656850

`A081123(A193739(n))*A119467(n)`
-/

namespace A161556.P9682370586550656850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081123 (A193739 n).toNat * A119467 n

end

end A161556.P9682370586550656850

namespace A161556

/-- `A081123(A193739(n))*A119467(n)` -/
def P9682370586550656850.Spec : Prop :=
  ∀ n, P9682370586550656850.a n = A161556 n

end A161556

/-! ## A161556.P1181251294069310615

`A067147(n)/A001405(A025581(n))`
-/

namespace A161556.P1181251294069310615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A067147 n : ℚ) / (A001405 (A025581 n).toNat : ℚ)

end

end A161556.P1181251294069310615

namespace A161556

/-- `A067147(n)/A001405(A025581(n))` -/
def P1181251294069310615.Spec : Prop :=
  ∀ n, P1181251294069310615.a n = (A161556 n : ℚ)

end A161556

/-! ## A161556.P4535222868216193522

`A116447(A004736(n+1))*A119467(n)`
-/

namespace A161556.P4535222868216193522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116447 (A004736 (n + 1)).toNat * A119467 n

end

end A161556.P4535222868216193522

namespace A161556

/-- `A116447(A004736(n+1))*A119467(n)` -/
def P4535222868216193522.Spec : Prop :=
  ∀ n, P4535222868216193522.a n = A161556 n

end A161556

/-! ## A161556.P16025991022426579783

`A130595(n)/A046854(n)*A242653(n)`
-/

namespace A161556.P16025991022426579783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130595 n : ℚ) / (A046854 n : ℚ) * (A242653 n : ℚ)

end

end A161556.P16025991022426579783

namespace A161556

/-- `A130595(n)/A046854(n)*A242653(n)` -/
def P16025991022426579783.Spec : Prop :=
  ∀ n, P16025991022426579783.a n = (A161556 n : ℚ)

end A161556

/-! ## A161556.P16799147042851444856

`A114162(n*A128174(n+1))*A128174(n+1)`
-/

namespace A161556.P16799147042851444856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114162 ((n : ℤ) * A128174 (n + 1)).toNat * A128174 (n + 1)

end

end A161556.P16799147042851444856

namespace A161556

/-- `A114162(n*A128174(n+1))*A128174(n+1)` -/
def P16799147042851444856.Spec : Prop :=
  ∀ n, P16799147042851444856.a n = A161556 n

end A161556

/-! ## A161556.P6945914343685331338

`lcm(A104975(n), A114162(n))`
-/

namespace A161556.P6945914343685331338
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A104975 n) (A114162 n)

end

end A161556.P6945914343685331338

namespace A161556

/-- `lcm(A104975(n), A114162(n))` -/
def P6945914343685331338.Spec : Prop :=
  ∀ n, (P6945914343685331338.a n : ℤ) = A161556 n

end A161556

/-! ## A161556.P7540649132577976572

`A114162(n)*A128174(n+1)`
-/

namespace A161556.P7540649132577976572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114162 n * A128174 (n + 1)

end

end A161556.P7540649132577976572

namespace A161556

/-- `A114162(n)*A128174(n+1)` -/
def P7540649132577976572.Spec : Prop :=
  ∀ n, P7540649132577976572.a n = A161556 n

end A161556

/-! ## A161556.P581710798025672279

`A059841(A025581(n))*A114162(n)`
-/

namespace A161556.P581710798025672279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A025581 n).toNat * A114162 n

end

end A161556.P581710798025672279

namespace A161556

/-- `A059841(A025581(n))*A114162(n)` -/
def P581710798025672279.Spec : Prop :=
  ∀ n, P581710798025672279.a n = A161556 n

end A161556

/-!
# A161560: a(n) = floor(A000069(n)/2-1/2).

The programs for A161560, the canonical program `A161560.P15052176189256135490` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161560 has offset 1).

The definition of A161560 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(A000069(n+1)/2-1/2)` (program `A161560.P15052176189256135490`, by `A161560.P15052176189256135490.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161560.P398602460433173259

`n-A000120(n)%2`
-/

namespace A161560.P398602460433173259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.tmod (A000120 n) 2

end

end A161560.P398602460433173259

namespace A161560

/-- `n-A000120(n)%2` -/
def P398602460433173259.Spec : Prop :=
  ∀ n, P398602460433173259.a n = A161560 (n + 1)

end A161560

/-! ## A161560.P5440181137994840925

`A000069(n+1)-(n+1)`
-/

namespace A161560.P5440181137994840925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (n + 1) - (n + 1 : ℤ)

end

end A161560.P5440181137994840925

namespace A161560

/-- `A000069(n+1)-(n+1)` -/
def P5440181137994840925.Spec : Prop :=
  ∀ n, P5440181137994840925.a n = A161560 (n + 1)

end A161560

/-! ## A161560.P15052176189256135490

`floor(A000069(n+1)/2-1/2)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A161560

/-- `floor(A000069(n+1)/2-1/2)` -/
def P15052176189256135490.Spec : Prop :=
  ∀ n, P15052176189256135490.a n = A161560 (n + 1)

theorem P15052176189256135490.correct : P15052176189256135490.Spec := by
  intro n
  simp only [A161560, Nat.add_sub_cancel]

end A161560

/-! ## A161560.P16640762491330587004

`n-char[comp[xor(2*n, n)]]`
-/

namespace A161560.P16640762491330587004
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A161560.P16640762491330587004

namespace A161560

/-- `n-char[comp[xor(2*n, n)]]` -/
def P16640762491330587004.Spec : Prop :=
  ∀ n, P16640762491330587004.a n = A161560 (n + 1)

end A161560

/-! ## A161560.P16588506889795765468

`char[xor(2*n, n)]-1+n`
-/

namespace A161560.P16588506889795765468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - 1 + (n : ℤ)

end

end A161560.P16588506889795765468

namespace A161560

/-- `char[xor(2*n, n)]-1+n` -/
def P16588506889795765468.Spec : Prop :=
  ∀ n, P16588506889795765468.a n = A161560 (n + 1)

end A161560

/-! ## A161560.P9414786292171924607

`n-(1-char[xor(n, 2*n)])`
-/

namespace A161560.P9414786292171924607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A161560.P9414786292171924607

namespace A161560

/-- `n-(1-char[xor(n, 2*n)])` -/
def P9414786292171924607.Spec : Prop :=
  ∀ n, P9414786292171924607.a n = A161560 (n + 1)

end A161560

/-! ## A161560.P16057482170546054898

`comp[xor(n, 2*(n+1))]-n`
-/

namespace A161560.P16057482170546054898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)

end

end A161560.P16057482170546054898

namespace A161560

/-- `comp[xor(n, 2*(n+1))]-n` -/
def P16057482170546054898.Spec : Prop :=
  ∀ n, P16057482170546054898.a n = A161560 (n + 1)

end A161560

/-! ## A161560.P18185930779374617628

`comp[xor(n, 2*n)]-1-n`
-/

namespace A161560.P18185930779374617628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - 1 - (n : ℤ)

end

end A161560.P18185930779374617628

namespace A161560

/-- `comp[xor(n, 2*n)]-1-n` -/
def P18185930779374617628.Spec : Prop :=
  ∀ n, P18185930779374617628.a n = A161560 (n + 1)

end A161560

/-! ## A161560.P97586618381862949

`comp[xor(n, 2*n)]%(n+1)`
-/

namespace A161560.P97586618381862949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % (n + 1)

end

end A161560.P97586618381862949

namespace A161560

/-- `comp[xor(n, 2*n)]%(n+1)` -/
def P97586618381862949.Spec : Prop :=
  ∀ n, (P97586618381862949.a n : ℤ) = A161560 (n + 1)

end A161560

/-! ## A161560.P5217584789217328022

`n-char[xor(n, n+1+n)]`
-/

namespace A161560.P5217584789217328022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 1 + n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A161560.P5217584789217328022

namespace A161560

/-- `n-char[xor(n, n+1+n)]` -/
def P5217584789217328022.Spec : Prop :=
  ∀ n, P5217584789217328022.a n = A161560 (n + 1)

end A161560

/-! ## A161560.P9854410410874766552

`n+1-gcd(2, a(and(n, n-1)))` with `a(0)=0`
-/

namespace A161560.P9854410410874766552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n + 1 : ℤ) - (Int.gcd 2 (a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat) : ℤ)

end

end A161560.P9854410410874766552

namespace A161560

/-- `n+1-gcd(2, a(and(n, n-1)))` -/
def P9854410410874766552.Spec : Prop :=
  ∀ n, P9854410410874766552.a n = A161560 (n + 1)

end A161560

/-! ## A161560.P4676498890279678993

`and(1, a(and(n, n-1)))+n-1` with `a(0)=0`
-/

namespace A161560.P4676498890279678993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.land 1 (a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat) + ((n : ℤ) - 1)

end

end A161560.P4676498890279678993

namespace A161560

/-- `and(1, a(and(n, n-1)))+n-1` -/
def P4676498890279678993.Spec : Prop :=
  ∀ n, P4676498890279678993.a n = A161560 (n + 1)

end A161560

/-! ## A161560.P7459427977503308516

`n-A010060(n)`
-/

namespace A161560.P7459427977503308516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A010060 n

end

end A161560.P7459427977503308516

namespace A161560

/-- `n-A010060(n)` -/
def P7459427977503308516.Spec : Prop :=
  ∀ n, P7459427977503308516.a n = A161560 (n + 1)

end A161560

/-! ## A161560.P18079616200549343711

`n-log2(A001285(n))`
-/

namespace A161560.P18079616200549343711
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) - Real.logb 2 (A001285 n : ℝ)

end

end A161560.P18079616200549343711

namespace A161560

/-- `n-log2(A001285(n))` -/
def P18079616200549343711.Spec : Prop :=
  ∀ n, P18079616200549343711.a n = (A161560 (n + 1) : ℝ)

end A161560

/-!
# A161561: The smallest number larger than n with digital sum equal to n.

The programs for A161561, there is no canonical definition to state claims against.
-/

/-! ## A161561.P1391150586438562405

`A175674(A175674(n+1)+n+1)+A051885(n+1)`
-/

namespace A161561.P1391150586438562405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175674 (A175674 (n + 1) + (n + 1 : ℤ)).toNat + A051885 (n + 1)

end

end A161561.P1391150586438562405

/-! ## A161561.P11700632357016851258

`A199344(a(n-1))` with `a(0)=10`
-/

namespace A161561.P11700632357016851258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10] fun n a =>
  A199344 (a (n - 1)).toNat

end

end A161561.P11700632357016851258

/-! ## A161561.P12200491810904756478

`a(n-1)+10^A102683(a(n-1))` with `a(0)=10`
-/

namespace A161561.P12200491810904756478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [10] fun n a =>
  a (n - 1) + (10 : ℚ) ^ (A102683 (SequenceMachineLib.roundAway (a (n - 1))).toNat : ℤ)

end

end A161561.P12200491810904756478

/-! ## A161561.P5300781755685088052

`eq[A033339(n+1), A138471(n)]`
-/

namespace A161561.P5300781755685088052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033339 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138471 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161561.P5300781755685088052

/-! ## A161561.P121219729196984531

`eq[A016042(n), A138471(n)]`
-/

namespace A161561.P121219729196984531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016042 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138471 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161561.P121219729196984531

/-!
# A161562: Even numbers n such that { n-p ; p prime, 2 < p < n/2 } contains at least twice as many primes as composites.

The programs for A161562, there is no canonical definition to state claims against.
-/

/-! ## A161562.P7787097813079122269

`∑[A033926(A299195(n))+1]`
-/

namespace A161562.P7787097813079122269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033926 (A299195 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161562.P7787097813079122269

/-! ## A161562.P9852661416485580849

`∑[A296076(A264879(n+4))]`
-/

namespace A161562.P9852661416485580849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296076 (A264879 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161562.P9852661416485580849

/-! ## A161562.P13232410149937829934

`∑[A202111(A204514(n+3))+1]`
-/

namespace A161562.P13232410149937829934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202111 (A204514 (n + 3)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161562.P13232410149937829934

/-! ## A161562.P7046662915348382433

`∑[A057467(∑[A302647(n+6)]+1)]`
-/

namespace A161562.P7046662915348382433
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302647 (n + 6)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057467 (∑ j ∈ Finset.range (n + 1), f2 j + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161562.P7046662915348382433

/-! ## A161562.P7281269163166302388

`∑[A291448(∑[n*A291448(n)])+1]`
-/

namespace A161562.P7281269163166302388
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A291448 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291448 (∑ j ∈ Finset.range (n + 1), f2 j).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161562.P7281269163166302388

/-!
# A161563: Factorials of double factorials.

The programs for A161563, there is no canonical definition to state claims against.
-/

/-! ## A161563.P15770989612944644605

`∏[n/a(n-1)]!` with `a(0)=1`
-/

namespace A161563.P15770989612944644605
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (n : ℚ) / f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (∏ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A161563.P15770989612944644605

/-! ## A161563.P1044883515635571556

`A006882(n)!`
-/

namespace A161563.P1044883515635571556
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A006882 n).toNat

end

end A161563.P1044883515635571556

/-! ## A161563.P11051959408447869380

`A072346(∏[n/a(n-1)])` with `a(0)=2, a(1)=1`
-/

namespace A161563.P11051959408447869380
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  (n : ℚ) / f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072346 (SequenceMachineLib.roundAway (∏ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A161563.P11051959408447869380

/-!
# A161565: E.g.f. satisfies: A(x) = exp(x*exp(2*x*A(x))).

The programs for A161565, the canonical program `A161565.P7449357376470817668` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161565 has offset 0).

The definition of A161565 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161565.P7449357376470817668

`∑{#}[n, 2^(n-#)*C(n, #)*(n-#+1)^(#-1)*#^(n-#)]`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161565

/-- `∑{#}[n, 2^(n-#)*C(n, #)*(n-#+1)^(#-1)*#^(n-#)]` -/
def P7449357376470817668.Spec : Prop :=
  ∀ n, P7449357376470817668.a n = (A161565 n : ℚ)

end A161565

/-! ## A161565.P12086751027832730981

`A211275(round(1/acot(n))+((n+2)^(n+1)-1)/(n+1)²)`
-/

namespace A161565.P12086751027832730981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211275 (SequenceMachineLib.roundAway ((SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (n : ℝ)) : ℚ) + (((n + 2) ^ (n + 1) : ℤ) - 1 : ℚ) / ((n + 1) ^ 2 : ℚ))).toNat

end

end A161565.P12086751027832730981

namespace A161565

/-- `A211275(round(1/acot(n))+((n+2)^(n+1)-1)/(n+1)²)` -/
def P12086751027832730981.Spec : Prop :=
  ∀ n, P12086751027832730981.a n = A161565 n

end A161565

/-!
# A161566: E.g.f. satisfies: A(x) = exp(2*x*exp(x*A(x))).

The programs for A161566, the canonical program `A161566.P10986821119857685053` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161566 has offset 0).

The definition of A161566 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161566.P10986821119857685053

`∑{#}[n, 2^#*C(n, #)*(n-#+1)^(#-1)*#^(n-#)]`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161566

/-- `∑{#}[n, 2^#*C(n, #)*(n-#+1)^(#-1)*#^(n-#)]` -/
def P10986821119857685053.Spec : Prop :=
  ∀ n, P10986821119857685053.a n = (A161566 n : ℚ)

end A161566

/-!
# A161567: E.g.f. satisfies: A(x) = exp(x*exp(x*A(x)^2)).

The programs for A161567, the canonical program `A161567.P404725685307104984` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161567 has offset 0).

The definition of A161567 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161567.P404725685307104984

`∑{#}[n, C(n, #)*(2*(n-#)+1)^(#-1)*#^(n-#)]`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161567

/-- `∑{#}[n, C(n, #)*(2*(n-#)+1)^(#-1)*#^(n-#)]` -/
def P404725685307104984.Spec : Prop :=
  ∀ n, P404725685307104984.a n = (A161567 n : ℚ)

end A161567

/-! ## A161567.P6105922440973890859

`A395376(n*(n-2-col(n))²)`
-/

namespace A161567.P6105922440973890859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395376 ((n : ℤ) * ((n : ℤ) - 2 - (SequenceMachineLib.triCol n : ℤ)) ^ 2).toNat

end

end A161567.P6105922440973890859

namespace A161567

/-- `A395376(n*(n-2-col(n))²)` -/
def P6105922440973890859.Spec : Prop :=
  ∀ n, P6105922440973890859.a n = A161567 n

end A161567

/-!
# A161568: E.g.f. satisfies: A(x) = exp(2*x*exp(3*x*A(x))).

The programs for A161568, the canonical program `A161568.P1088159935657421375` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161568 has offset 0).

The definition of A161568 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161568.P1088159935657421375

`∑{#}[n, C(n, #)*2^#*3^(n-#)*(n-#+1)^(#-1)*#^(n-#)]`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161568

/-- `∑{#}[n, C(n, #)*2^#*3^(n-#)*(n-#+1)^(#-1)*#^(n-#)]` -/
def P1088159935657421375.Spec : Prop :=
  ∀ n, P1088159935657421375.a n = (A161568 n : ℚ)

end A161568

/-!
# A161569: Sum of first n nonprimes minus their indices.

The programs for A161569, the canonical program `A161569.P6850851275196449247` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161569 has offset 1).

The definition of A161569 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161569.P6064078859823928138

`A051349(n+1)-(n+1)*(n+2)/2`
-/

namespace A161569.P6064078859823928138
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051349 (n + 1) : ℚ) - ((n + 1) * (n + 2) : ℚ) / 2

end

end A161569.P6064078859823928138

namespace A161569

/-- `A051349(n+1)-(n+1)*(n+2)/2` -/
def P6064078859823928138.Spec : Prop :=
  ∀ n, P6064078859823928138.a n = (A161569 (n + 1) : ℚ)

end A161569

/-! ## A161569.P6850851275196449247

`a(n-1)+A018252(n+1)-(n+1)` with `a(0)=0`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A161569

/-- `a(n-1)+A018252(n+1)-(n+1)` -/
def P6850851275196449247.Spec : Prop :=
  ∀ n, P6850851275196449247.a n = A161569 (n + 1)

theorem P6850851275196449247.correct : P6850851275196449247.Spec := by
  intro n
  simp only [A161569, Nat.add_sub_cancel]

end A161569

/-! ## A161569.P9701514302156641996

`∑[A073425(n)]`
-/

namespace A161569.P9701514302156641996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073425 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P9701514302156641996

namespace A161569

/-- `∑[A073425(n)]` -/
def P9701514302156641996.Spec : Prop :=
  ∀ n, P9701514302156641996.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P4933228257185081852

`∑[fp[A014689(n+1)]]`
-/

namespace A161569.P4933228257185081852
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P4933228257185081852

namespace A161569

/-- `∑[fp[A014689(n+1)]]` -/
def P4933228257185081852.Spec : Prop :=
  ∀ n, (P4933228257185081852.a n : ℤ) = A161569 (n + 1)

end A161569

/-! ## A161569.P10908499080386305918

`A053767(n)-(∑[n]+n)`
-/

namespace A161569.P10908499080386305918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n - ((∑ j ∈ Finset.range (n + 1), f1 j + n : ℕ) : ℤ)

end

end A161569.P10908499080386305918

namespace A161569

/-- `A053767(n)-(∑[n]+n)` -/
def P10908499080386305918.Spec : Prop :=
  ∀ n, P10908499080386305918.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P6227760060354248229

`∑[∑[A054546(n+1)-1]]`
-/

namespace A161569.P6227760060354248229
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054546 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P6227760060354248229

namespace A161569

/-- `∑[∑[A054546(n+1)-1]]` -/
def P6227760060354248229.Spec : Prop :=
  ∀ n, P6227760060354248229.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P13189964927659149636

`∑[comp[A006093(n+1)]-n]`
-/

namespace A161569.P13189964927659149636
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P13189964927659149636

namespace A161569

/-- `∑[comp[A006093(n+1)]-n]` -/
def P13189964927659149636.Spec : Prop :=
  ∀ n, P13189964927659149636.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P1943564225523041180

`∑[A018252(n+1)-(n+1)]`
-/

namespace A161569.P1943564225523041180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P1943564225523041180

namespace A161569

/-- `∑[A018252(n+1)-(n+1)]` -/
def P1943564225523041180.Spec : Prop :=
  ∀ n, P1943564225523041180.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P1754666888584634092

`∑[A060462(n+1)-n]-1`
-/

namespace A161569.P1754666888584634092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060462 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A161569.P1754666888584634092

namespace A161569

/-- `∑[A060462(n+1)-n]-1` -/
def P1754666888584634092.Spec : Prop :=
  ∀ n, P1754666888584634092.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P2542244382577381703

`∑[A141468(n+2)-(n+1)]`
-/

namespace A161569.P2542244382577381703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P2542244382577381703

namespace A161569

/-- `∑[A141468(n+2)-(n+1)]` -/
def P2542244382577381703.Spec : Prop :=
  ∀ n, P2542244382577381703.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P9619425618535587616

`∑[eq[1, A005171(n+1)]-n]`
-/

namespace A161569.P9619425618535587616
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P9619425618535587616

namespace A161569

/-- `∑[eq[1, A005171(n+1)]-n]` -/
def P9619425618535587616.Spec : Prop :=
  ∀ n, P9619425618535587616.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P1214647648110688060

`∑[lt[A010051(n+1), 1]-n]`
-/

namespace A161569.P1214647648110688060
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P1214647648110688060

namespace A161569

/-- `∑[lt[A010051(n+1), 1]-n]` -/
def P1214647648110688060.Spec : Prop :=
  ∀ n, P1214647648110688060.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P284180528493080032

`∑[comp[record[A000010(n+1)]]-n]`
-/

namespace A161569.P284180528493080032
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P284180528493080032

namespace A161569

/-- `∑[comp[record[A000010(n+1)]]-n]` -/
def P284180528493080032.Spec : Prop :=
  ∀ n, P284180528493080032.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P16626132120492316184

`∑[comp[A000040(n+1)-1]-n]`
-/

namespace A161569.P16626132120492316184
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P16626132120492316184

namespace A161569

/-- `∑[comp[A000040(n+1)-1]-n]` -/
def P16626132120492316184.Spec : Prop :=
  ∀ n, P16626132120492316184.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P3605117185242462062

`∑[comp[A006530(n+2)-1]-n]`
-/

namespace A161569.P3605117185242462062
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) - 1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P3605117185242462062

namespace A161569

/-- `∑[comp[A006530(n+2)-1]-n]` -/
def P3605117185242462062.Spec : Prop :=
  ∀ n, P3605117185242462062.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P10852975902201133750

`∑[comp[A020639(n+2)-1]-n]`
-/

namespace A161569.P10852975902201133750
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) - 1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P10852975902201133750

namespace A161569

/-- `∑[comp[A020639(n+2)-1]-n]` -/
def P10852975902201133750.Spec : Prop :=
  ∀ n, P10852975902201133750.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P5280524396964214058

`∑[comp[eq[2, A000005(n+1)]]-n]`
-/

namespace A161569.P5280524396964214058
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P5280524396964214058

namespace A161569

/-- `∑[comp[eq[2, A000005(n+1)]]-n]` -/
def P5280524396964214058.Spec : Prop :=
  ∀ n, P5280524396964214058.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P4565378752057257512

`∑[A000720(A018252(n+1))]`
-/

namespace A161569.P4565378752057257512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A018252 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P4565378752057257512

namespace A161569

/-- `∑[A000720(A018252(n+1))]` -/
def P4565378752057257512.Spec : Prop :=
  ∀ n, P4565378752057257512.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P6835302083771245159

`∑[A023443(A018252(n+1)-n)]`
-/

namespace A161569.P6835302083771245159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A018252 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P6835302083771245159

namespace A161569

/-- `∑[A023443(A018252(n+1)-n)]` -/
def P6835302083771245159.Spec : Prop :=
  ∀ n, P6835302083771245159.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P12935461596317336187

`∑[A199969(A018252(n+1)-n)]`
-/

namespace A161569.P12935461596317336187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199969 (A018252 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P12935461596317336187

namespace A161569

/-- `∑[A199969(A018252(n+1)-n)]` -/
def P12935461596317336187.Spec : Prop :=
  ∀ n, P12935461596317336187.a n = A161569 (n + 1)

end A161569

/-! ## A161569.P16833618070001019589

`∑[lt[∑{p}[n+1, #], n+1]-n]`
-/

namespace A161569.P16833618070001019589
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), p

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f2 j < f4 j) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161569.P16833618070001019589

namespace A161569

/-- `∑[lt[∑{p}[n+1, #], n+1]-n]` -/
def P16833618070001019589.Spec : Prop :=
  ∀ n, P16833618070001019589.a n = A161569 (n + 1)

end A161569

/-!
# A161570: Sum of all numbers from n up to A018252(n).

The programs for A161570, the canonical program `A161570.P5322671682470775106` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161570 has offset 1).

The definition of A161570 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161570.P5322671682470775106

`A000217(A018252(n+1))-A000217(n)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A161570

/-- `A000217(A018252(n+1))-A000217(n)` -/
def P5322671682470775106.Spec : Prop :=
  ∀ n, P5322671682470775106.a n = A161570 (n + 1)

theorem P5322671682470775106.correct : P5322671682470775106.Spec := by
  intro n
  simp only [A161570, Nat.add_sub_cancel]

end A161570

/-! ## A161570.P9811021339782461750

`A324600(n+1)-∑[n]`
-/

namespace A161570.P9811021339782461750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324600 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A161570.P9811021339782461750

namespace A161570

/-- `A324600(n+1)-∑[n]` -/
def P9811021339782461750.Spec : Prop :=
  ∀ n, P9811021339782461750.a n = A161570 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9811021339782461750.correct : P9811021339782461750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161570] [A161570.P9811021339782461750.f1, A161570.P9811021339782461750.a, A161570.P5322671682470775106.a] [A000217, A000217.P10269402890581615239.a, A018252, A018252.P12209368398324920531.a, A324600, A324600.P4691746058931788140.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A161570

/-! ## A161570.P17999374857574203113

`C(Δ[A051349(n)]+1, 2)-∑[n]`
-/

namespace A161570.P17999374857574203113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (f1 (n + 1) - f1 n + 1).toNat 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A161570.P17999374857574203113

namespace A161570

/-- `C(Δ[A051349(n)]+1, 2)-∑[n]` -/
def P17999374857574203113.Spec : Prop :=
  ∀ n, P17999374857574203113.a n = A161570 (n + 1)

end A161570

/-! ## A161570.P14144234513746663128

`C(A018252(n+1)+1, 2)-∑[n]`
-/

namespace A161570.P14144234513746663128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A018252 (n + 1) + 1).toNat 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A161570.P14144234513746663128

namespace A161570

/-- `C(A018252(n+1)+1, 2)-∑[n]` -/
def P14144234513746663128.Spec : Prop :=
  ∀ n, P14144234513746663128.a n = A161570 (n + 1)

end A161570

/-! ## A161570.P4662177037736028191

`C(A141468(n+2)+1, 2)-∑[n]`
-/

namespace A161570.P4662177037736028191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A141468 (n + 2) + 1).toNat 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A161570.P4662177037736028191

namespace A161570

/-- `C(A141468(n+2)+1, 2)-∑[n]` -/
def P4662177037736028191.Spec : Prop :=
  ∀ n, P4662177037736028191.a n = A161570 (n + 1)

end A161570

/-! ## A161570.P8222851950863816594

`C(comp[A000040(n+1)-1]+2, 2)-∑[n]`
-/

namespace A161570.P8222851950863816594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A161570.P8222851950863816594

namespace A161570

/-- `C(comp[A000040(n+1)-1]+2, 2)-∑[n]` -/
def P8222851950863816594.Spec : Prop :=
  ∀ n, P8222851950863816594.a n = A161570 (n + 1)

end A161570

/-! ## A161570.P7748426097631126392

`C(comp[A006530(n+2)-1]+2, 2)-∑[n]`
-/

namespace A161570.P7748426097631126392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A161570.P7748426097631126392

namespace A161570

/-- `C(comp[A006530(n+2)-1]+2, 2)-∑[n]` -/
def P7748426097631126392.Spec : Prop :=
  ∀ n, P7748426097631126392.a n = A161570 (n + 1)

end A161570

/-! ## A161570.P3878650409858598252

`C(comp[A020639(n+2)-1]+2, 2)-∑[n]`
-/

namespace A161570.P3878650409858598252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2) 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A161570.P3878650409858598252

namespace A161570

/-- `C(comp[A020639(n+2)-1]+2, 2)-∑[n]` -/
def P3878650409858598252.Spec : Prop :=
  ∀ n, P3878650409858598252.a n = A161570 (n + 1)

end A161570

/-! ## A161570.P9537718174504322271

`A000217(Δ[A051349(n)])-∑[n]`
-/

namespace A161570.P9537718174504322271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (f1 (n + 1) - f1 n).toNat - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A161570.P9537718174504322271

namespace A161570

/-- `A000217(Δ[A051349(n)])-∑[n]` -/
def P9537718174504322271.Spec : Prop :=
  ∀ n, P9537718174504322271.a n = A161570 (n + 1)

end A161570

/-! ## A161570.P9959286562210903862

`A000124(Δ[A051349(n)])-A000124(n)`
-/

namespace A161570.P9959286562210903862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (f1 (n + 1) - f1 n).toNat - A000124 n

end

end A161570.P9959286562210903862

namespace A161570

/-- `A000124(Δ[A051349(n)])-A000124(n)` -/
def P9959286562210903862.Spec : Prop :=
  ∀ n, P9959286562210903862.a n = A161570 (n + 1)

end A161570

/-! ## A161570.P8742089652461621456

`A000124(A018252(n+1))-A000124(n)`
-/

namespace A161570.P8742089652461621456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A018252 (n + 1)).toNat - A000124 n

end

end A161570.P8742089652461621456

namespace A161570

/-- `A000124(A018252(n+1))-A000124(n)` -/
def P8742089652461621456.Spec : Prop :=
  ∀ n, P8742089652461621456.a n = A161570 (n + 1)

end A161570

/-!
# A161571: Number of reduced words of length n in the Weyl group A_28.

The programs for A161571, there is no canonical definition to state claims against.
-/

/-! ## A161571.P719947211015567049

`∑[A161530(n)*A306671(A275434(n)+1)]`
-/

namespace A161571.P719947211015567049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161530 n * A306671 (A275434 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161571.P719947211015567049

/-!
# A161572: Number of reduced words of length n in the Weyl group A_29.

The programs for A161572, there is no canonical definition to state claims against.
-/

/-! ## A161572.P8299211622600887355

`∑[A305930(A299905(2*n))+A161571(n)]`
-/

namespace A161572.P8299211622600887355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305930 (A299905 (2 * n)).toNat + A161571 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161572.P8299211622600887355

/-!
# A161574: a(n) = the second smallest positive integer with exactly n divisors.

The programs for A161574, there is no canonical definition to state claims against.
-/

/-! ## A161574.P8252313187786798601

`A073915(∑[n+1]+2)`
-/

namespace A161574.P8252313187786798601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073915 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A161574.P8252313187786798601

/-! ## A161574.P13569998403357339013

`A079427(A005179(n+2))`
-/

namespace A161574.P13569998403357339013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079427 (A005179 (n + 2)).toNat

end

end A161574.P13569998403357339013

/-! ## A161574.P1601787314239750716

`A359036(A005179(A358820(A128555(n+2))))`
-/

namespace A161574.P1601787314239750716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359036 (A005179 (A358820 (A128555 (n + 2)).toNat).toNat).toNat

end

end A161574.P1601787314239750716

/-! ## A161574.P12046130856270011658

`A119586(∑[n+2])`
-/

namespace A161574.P12046130856270011658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119586 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A161574.P12046130856270011658

/-!
# A161576: a(1)=1. a(n) = the smallest integer > a(n-1) such that d(a(n)) > d(n), where d(n) = the number of divisors of n.

The programs for A161576, there is no canonical definition to state claims against.
-/

/-! ## A161576.P7250816887832544030

`A382019(3*n+1)+A010051(A382019(3*n+1))`
-/

namespace A161576.P7250816887832544030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382019 (3 * n + 1) + A010051 (A382019 (3 * n + 1)).toNat

end

end A161576.P7250816887832544030

/-! ## A161576.P10165277757501553743

`A004539(A091523(n+2))+2*n+1`
-/

namespace A161576.P10165277757501553743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004539 (A091523 (n + 2)).toNat + (2 * n + 1 : ℤ)

end

end A161576.P10165277757501553743

/-! ## A161576.P17507662748721690192

`A346418(A346455(3*n+5))+A189726(3*n+1)`
-/

namespace A161576.P17507662748721690192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346418 (A346455 (3 * n + 5)).toNat + A189726 (3 * n + 1)

end

end A161576.P17507662748721690192

/-! ## A161576.P18409782879249304620

`2*(n+1)-A361024(A050468(n+1))`
-/

namespace A161576.P18409782879249304620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A361024 (A050468 (n + 1)).toNat

end

end A161576.P18409782879249304620

/-! ## A161576.P4376720831839302784

`A382960(2*(n+1))-A382972(A320160(n+1))`
-/

namespace A161576.P4376720831839302784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382960 (2 * (n + 1)) - A382972 (A320160 (n + 1)).toNat

end

end A161576.P4376720831839302784

/-!
# A161578: a(1)=2. a(n) = the smallest integer > a(n-1) such that d(a(n)) <= d(n), where d(n) = the number of divisors of n.

The programs for A161578, there is no canonical definition to state claims against.
-/

/-! ## A161578.P7643784863329723927

`lt[A003415(n), A218825(A005250(2*(n+1)))]`
-/

namespace A161578.P7643784863329723927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218825 (A005250 (2 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161578.P7643784863329723927

/-! ## A161578.P5452130054613245165

`lt[A107393(n), A001222(A374985(n))]`
-/

namespace A161578.P5452130054613245165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A374985 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161578.P5452130054613245165

/-! ## A161578.P16590338942657911229

`A186891(n+2)-A185238(A056970(3*n))`
-/

namespace A161578.P16590338942657911229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186891 (n + 2) - A185238 (A056970 (3 * n)).toNat

end

end A161578.P16590338942657911229

/-! ## A161578.P17643355650681945797

`∪[A000040(n+1), A261133(A045453(n+1))]`
-/

namespace A161578.P17643355650681945797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261133 (A045453 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161578.P17643355650681945797

/-!
# A161579: Positions n such that A010060(n) = A010060(n+3).

The programs for A161579, the canonical program `A161579.P6316794683403160465` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161579 has offset 1).

The definition of A161579 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161579.P6316794683403160465

`lt[1, xor(n, n+3)%6]`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161579

/-- `lt[1, xor(n, n+3)%6]` -/
def P6316794683403160465.Spec : Prop :=
  ∀ n, (P6316794683403160465.a n : ℤ) = A161579 (n + 1)

theorem P6316794683403160465.correct : P6316794683403160465.Spec := by
  intro n
  simp only [A161579, Nat.add_sub_cancel]

end A161579

/-! ## A161579.P15457165052472079518

`comp[A161580(1+n)]`
-/

namespace A161579.P15457165052472079518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161580 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A161579.P15457165052472079518

namespace A161579

/-- `comp[A161580(1+n)]` -/
def P15457165052472079518.Spec : Prop :=
  ∀ n, (P15457165052472079518.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P2172138460016831938

`lt[A316828(xor(2*(n+3), 2*n)), 1]`
-/

namespace A161579.P2172138460016831938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316828 (Nat.xor (2 * (n + 3)) (2 * n))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A161579.P2172138460016831938

namespace A161579

/-- `lt[A316828(xor(2*(n+3), 2*n)), 1]` -/
def P2172138460016831938.Spec : Prop :=
  ∀ n, (P2172138460016831938.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P10121596445205797544

`eq[A010060(n+3), A010060(n)]`
-/

namespace A161579.P10121596445205797544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161579.P10121596445205797544

namespace A161579

/-- `eq[A010060(n+3), A010060(n)]` -/
def P10121596445205797544.Spec : Prop :=
  ∀ n, (P10121596445205797544.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P2429334251679726187

`comp[A121539(n+1)+A121539(n+2)]`
-/

namespace A161579.P2429334251679726187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121539 (n + 1) + A121539 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A161579.P2429334251679726187

namespace A161579

/-- `comp[A121539(n+1)+A121539(n+2)]` -/
def P2429334251679726187.Spec : Prop :=
  ∀ n, (P2429334251679726187.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P5101551835455899063

`comp[A003159(n+2)-(2-A003159(n+1))]`
-/

namespace A161579.P5101551835455899063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003159 (n + 2) - (2 - A003159 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A161579.P5101551835455899063

namespace A161579

/-- `comp[A003159(n+2)-(2-A003159(n+1))]` -/
def P5101551835455899063.Spec : Prop :=
  ∀ n, (P5101551835455899063.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P9034774708154548768

`eq[A035263(ceil(n/2)+1), A035263(n+1)]`
-/

namespace A161579.P9034774708154548768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035263 (⌈(n : ℚ) / 2⌉ + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035263 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161579.P9034774708154548768

namespace A161579

/-- `eq[A035263(ceil(n/2)+1), A035263(n+1)]` -/
def P9034774708154548768.Spec : Prop :=
  ∀ n, (P9034774708154548768.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P5882655617317993481

`∑[gcd(2, Δ[A026465(n+1)])]-1`
-/

namespace A161579.P5882655617317993481
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026465 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A161579.P5882655617317993481

namespace A161579

/-- `∑[gcd(2, Δ[A026465(n+1)])]-1` -/
def P5882655617317993481.Spec : Prop :=
  ∀ n, P5882655617317993481.a n = A161579 (n + 1)

end A161579

/-! ## A161579.P1692459025289601049

`lt[gcd(2, A324468(n+1)), 2]`
-/

namespace A161579.P1692459025289601049
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A324468 (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161579.P1692459025289601049

namespace A161579

/-- `lt[gcd(2, A324468(n+1)), 2]` -/
def P1692459025289601049.Spec : Prop :=
  ∀ n, (P1692459025289601049.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P13961000894736693938

`eq[1, A324468(A324468(n+1)²)]`
-/

namespace A161579.P13961000894736693938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324468 (A324468 (n + 1) ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161579.P13961000894736693938

namespace A161579

/-- `eq[1, A324468(A324468(n+1)²)]` -/
def P13961000894736693938.Spec : Prop :=
  ∀ n, (P13961000894736693938.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P4753018534649555485

`eq[A035263(n+1), A039963(n+1)]`
-/

namespace A161579.P4753018534649555485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035263 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039963 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161579.P4753018534649555485

namespace A161579

/-- `eq[A035263(n+1), A039963(n+1)]` -/
def P4753018534649555485.Spec : Prop :=
  ∀ n, (P4753018534649555485.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P16480456352891529236

`eq[abs(A029883(n+3)), A039963(n)]`
-/

namespace A161579.P16480456352891529236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A029883 (n + 3)|

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039963 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161579.P16480456352891529236

namespace A161579

/-- `eq[abs(A029883(n+3)), A039963(n)]` -/
def P16480456352891529236.Spec : Prop :=
  ∀ n, (P16480456352891529236.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P13366427483570716731

`eq[Δ[A096268(n+1)]², 1-A096268(n)]`
-/

namespace A161579.P13366427483570716731
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096268 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A096268 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n

end

end A161579.P13366427483570716731

namespace A161579

/-- `eq[Δ[A096268(n+1)]², 1-A096268(n)]` -/
def P13366427483570716731.Spec : Prop :=
  ∀ n, (P13366427483570716731.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P18015446984561431691

`A121539(n+1)-A328981(A121539(n+1)+2)`
-/

namespace A161579.P18015446984561431691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121539 (n + 1) - A328981 (A121539 (n + 1) + 2).toNat

end

end A161579.P18015446984561431691

namespace A161579

/-- `A121539(n+1)-A328981(A121539(n+1)+2)` -/
def P18015446984561431691.Spec : Prop :=
  ∀ n, P18015446984561431691.a n = A161579 (n + 1)

end A161579

/-! ## A161579.P16023194857230289132

`eq[A268676(n+3), A268676(n)]`
-/

namespace A161579.P16023194857230289132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268676 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268676 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161579.P16023194857230289132

namespace A161579

/-- `eq[A268676(n+3), A268676(n)]` -/
def P16023194857230289132.Spec : Prop :=
  ∀ n, (P16023194857230289132.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P5205093851363726095

`A161824(Δ[n²])/2`
-/

namespace A161579.P5205093851363726095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161824 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A161579.P5205093851363726095

namespace A161579

/-- `A161824(Δ[n²])/2` -/
def P5205093851363726095.Spec : Prop :=
  ∀ n, P5205093851363726095.a n = (A161579 (n + 1) : ℚ)

end A161579

/-! ## A161579.P16401115806198317436

`floor(A161824(2*(n+1))/2)`
-/

namespace A161579.P16401115806198317436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A161824 (2 * (n + 1)) : ℚ) / 2⌋

end

end A161579.P16401115806198317436

namespace A161579

/-- `floor(A161824(2*(n+1))/2)` -/
def P16401115806198317436.Spec : Prop :=
  ∀ n, P16401115806198317436.a n = A161579 (n + 1)

end A161579

/-! ## A161579.P12734933596058750572

`eq[A039963(2*n), A039963(n+1)]`
-/

namespace A161579.P12734933596058750572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039963 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039963 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161579.P12734933596058750572

namespace A161579

/-- `eq[A039963(2*n), A039963(n+1)]` -/
def P12734933596058750572.Spec : Prop :=
  ∀ n, (P12734933596058750572.a n : ℤ) = A161579 (n + 1)

end A161579

/-! ## A161579.P15943674672390215989

`A140427(A161580(n+1))`
-/

namespace A161579.P15943674672390215989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140427 (A161580 (n + 1)).toNat

end

end A161579.P15943674672390215989

namespace A161579

/-- `A140427(A161580(n+1))` -/
def P15943674672390215989.Spec : Prop :=
  ∀ n, P15943674672390215989.a n = A161579 (n + 1)

end A161579

/-! ## A161579.P2640459630248027874

`A004524(A161580(n+1)+1)-1`
-/

namespace A161579.P2640459630248027874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A161580 (n + 1) + 1).toNat - 1

end

end A161579.P2640459630248027874

namespace A161579

/-- `A004524(A161580(n+1)+1)-1` -/
def P2640459630248027874.Spec : Prop :=
  ∀ n, P2640459630248027874.a n = A161579 (n + 1)

end A161579

/-!
# A161580: Positions n such that A010060(n) + A010060(n+3) = 1.

The programs for A161580, the canonical program `A161580.P16151939867536482856` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161580 has offset 1).

The definition of A161580 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161580.P16151939867536482856

`eq[1, xor(n, n+3)%3]`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161580

/-- `eq[1, xor(n, n+3)%3]` -/
def P16151939867536482856.Spec : Prop :=
  ∀ n, (P16151939867536482856.a n : ℤ) = A161580 (n + 1)

theorem P16151939867536482856.correct : P16151939867536482856.Spec := by
  intro n
  simp only [A161580, Nat.add_sub_cancel]

end A161580

/-! ## A161580.P12514509741993267982

`lt[gcd(2, val(C(n+3, 3), 2)), 2]`
-/

namespace A161580.P12514509741993267982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (SequenceMachineLib.valuation (Nat.choose (n + 3) 3) 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161580.P12514509741993267982

namespace A161580

/-- `lt[gcd(2, val(C(n+3, 3), 2)), 2]` -/
def P12514509741993267982.Spec : Prop :=
  ∀ n, (P12514509741993267982.a n : ℤ) = A161580 (n + 1)

end A161580

/-! ## A161580.P1201230070949779422

`lt[1, and(n+3, -(n+1))%3]`
-/

namespace A161580.P1201230070949779422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land (n + 3 : ℤ) (-(n + 1 : ℤ))) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161580.P1201230070949779422

namespace A161580

/-- `lt[1, and(n+3, -(n+1))%3]` -/
def P1201230070949779422.Spec : Prop :=
  ∀ n, (P1201230070949779422.a n : ℤ) = A161580 (n + 1)

end A161580

/-! ## A161580.P8143560651988011202

`eq[2, and(n+2, -n)%3]-1`
-/

namespace A161580.P8143560651988011202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land (n + 2 : ℤ) (-(n : ℤ))) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A161580.P8143560651988011202

namespace A161580

/-- `eq[2, and(n+2, -n)%3]-1` -/
def P8143560651988011202.Spec : Prop :=
  ∀ n, P8143560651988011202.a n = A161580 (n + 1)

end A161580

/-! ## A161580.P7586757122214096801

`lt[(n+1-and(n, n+3))%3, 1]`
-/

namespace A161580.P7586757122214096801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n + 1 : ℤ) - (Nat.land n (n + 3) : ℤ)) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A161580.P7586757122214096801

namespace A161580

/-- `lt[(n+1-and(n, n+3))%3, 1]` -/
def P7586757122214096801.Spec : Prop :=
  ∀ n, (P7586757122214096801.a n : ℤ) = A161580 (n + 1)

end A161580

/-! ## A161580.P13429706879726681477

`eq[0, A272727(val(C(n+3, 3), 2)+1)]`
-/

namespace A161580.P13429706879726681477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272727 (SequenceMachineLib.valuation (Nat.choose (n + 3) 3) 2 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161580.P13429706879726681477

namespace A161580

/-- `eq[0, A272727(val(C(n+3, 3), 2)+1)]` -/
def P13429706879726681477.Spec : Prop :=
  ∀ n, (P13429706879726681477.a n : ℤ) = A161580 (n + 1)

end A161580

/-! ## A161580.P17381167329099851478

`eq[2, A020639(val(C(n+3, 3), 2)+1)]`
-/

namespace A161580.P17381167329099851478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (SequenceMachineLib.valuation (Nat.choose (n + 3) 3) 2 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161580.P17381167329099851478

namespace A161580

/-- `eq[2, A020639(val(C(n+3, 3), 2)+1)]` -/
def P17381167329099851478.Spec : Prop :=
  ∀ n, (P17381167329099851478.a n : ℤ) = A161580 (n + 1)

end A161580

/-! ## A161580.P12775084719946051881

`comp[A162648(n+1)]+comp[2*n*gcd(64, n)]`
-/

namespace A161580.P12775084719946051881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162648 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n * Nat.gcd 64 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

end

end A161580.P12775084719946051881

namespace A161580

/-- `comp[A162648(n+1)]+comp[2*n*gcd(64, n)]` -/
def P12775084719946051881.Spec : Prop :=
  ∀ n, (P12775084719946051881.a n : ℤ) = A161580 (n + 1)

end A161580

/-! ## A161580.P17655417714131369357

`A395089(n)+A079523(n+1)`
-/

namespace A161580.P17655417714131369357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395089 n + A079523 (n + 1)

end

end A161580.P17655417714131369357

namespace A161580

/-- `A395089(n)+A079523(n+1)` -/
def P17655417714131369357.Spec : Prop :=
  ∀ n, P17655417714131369357.a n = A161580 (n + 1)

end A161580

/-! ## A161580.P18286257108386399457

`A036554(n+1)-A395088(n)`
-/

namespace A161580.P18286257108386399457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1) - A395088 n

end

end A161580.P18286257108386399457

namespace A161580

/-- `A036554(n+1)-A395088(n)` -/
def P18286257108386399457.Spec : Prop :=
  ∀ n, P18286257108386399457.a n = A161580 (n + 1)

end A161580

/-! ## A161580.P12898871887297528947

`A003159(n+1)+A003160(n+1)+n`
-/

namespace A161580.P12898871887297528947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003159 (n + 1) + (A003160 (n + 1) + (n : ℤ))

end

end A161580.P12898871887297528947

namespace A161580

/-- `A003159(n+1)+A003160(n+1)+n` -/
def P12898871887297528947.Spec : Prop :=
  ∀ n, P12898871887297528947.a n = A161580 (n + 1)

end A161580

/-! ## A161580.P3389254479924712805

`∑[A194688(n+1)]-A194688(n+1)/2`
-/

namespace A161580.P3389254479924712805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194688 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) - (A194688 (n + 1) : ℚ) / 2

end

end A161580.P3389254479924712805

namespace A161580

/-- `∑[A194688(n+1)]-A194688(n+1)/2` -/
def P3389254479924712805.Spec : Prop :=
  ∀ n, P3389254479924712805.a n = (A161580 (n + 1) : ℚ)

end A161580

/-! ## A161580.P5136973941285913244

`A121539(n+1)+A121539(n+2)`
-/

namespace A161580.P5136973941285913244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121539 (n + 1) + A121539 (n + 2)

end

end A161580.P5136973941285913244

namespace A161580

/-- `A121539(n+1)+A121539(n+2)` -/
def P5136973941285913244.Spec : Prop :=
  ∀ n, P5136973941285913244.a n = A161580 (n + 1)

end A161580

/-! ## A161580.P9935667933578820768

`A284391(n+2)+A079523(n+1)`
-/

namespace A161580.P9935667933578820768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284391 (n + 2) + A079523 (n + 1)

end

end A161580.P9935667933578820768

namespace A161580

/-- `A284391(n+2)+A079523(n+1)` -/
def P9935667933578820768.Spec : Prop :=
  ∀ n, P9935667933578820768.a n = A161580 (n + 1)

end A161580

/-! ## A161580.P11558487566394480654

`A003159(n+2)+A003159(n+1)-2`
-/

namespace A161580.P11558487566394480654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003159 (n + 2) + (A003159 (n + 1) - 2)

end

end A161580.P11558487566394480654

namespace A161580

/-- `A003159(n+2)+A003159(n+1)-2` -/
def P11558487566394480654.Spec : Prop :=
  ∀ n, P11558487566394480654.a n = A161580 (n + 1)

end A161580

/-! ## A161580.P373408894434322230

`A003156(n+2)-A026465(n+2)+n`
-/

namespace A161580.P373408894434322230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003156 (n + 2) - A026465 (n + 2) + (n : ℤ)

end

end A161580.P373408894434322230

namespace A161580

/-- `A003156(n+2)-A026465(n+2)+n` -/
def P373408894434322230.Spec : Prop :=
  ∀ n, P373408894434322230.a n = A161580 (n + 1)

end A161580

/-! ## A161580.P15050654846867899550

`A162648(n+1)+Δ[A162648(n+1)/2]`
-/

namespace A161580.P15050654846867899550
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162648 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162648 (n + 1) : ℚ) + (f1 (n + 1) - f1 n)

end

end A161580.P15050654846867899550

namespace A161580

/-- `A162648(n+1)+Δ[A162648(n+1)/2]` -/
def P15050654846867899550.Spec : Prop :=
  ∀ n, P15050654846867899550.a n = (A161580 (n + 1) : ℚ)

end A161580

/-! ## A161580.P17800350857740554062

`A036554(n+1)+A286044(n+2)-A092606(n+1)`
-/

namespace A161580.P17800350857740554062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1) + (A286044 (n + 2) - A092606 (n + 1))

end

end A161580.P17800350857740554062

namespace A161580

/-- `A036554(n+1)+A286044(n+2)-A092606(n+1)` -/
def P17800350857740554062.Spec : Prop :=
  ∀ n, P17800350857740554062.a n = A161580 (n + 1)

end A161580

/-! ## A161580.P18097098410481449927

`A036554(n+1)-(A286044(n+1)+A286044(n+2))`
-/

namespace A161580.P18097098410481449927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1) - (A286044 (n + 1) + A286044 (n + 2))

end

end A161580.P18097098410481449927

namespace A161580

/-- `A036554(n+1)-(A286044(n+1)+A286044(n+2))` -/
def P18097098410481449927.Spec : Prop :=
  ∀ n, P18097098410481449927.a n = A161580 (n + 1)

end A161580

/-! ## A161580.P7271608832390795398

`A096268(A003159(n+1))+A079523(n+1)`
-/

namespace A161580.P7271608832390795398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096268 (A003159 (n + 1)).toNat + A079523 (n + 1)

end

end A161580.P7271608832390795398

namespace A161580

/-- `A096268(A003159(n+1))+A079523(n+1)` -/
def P7271608832390795398.Spec : Prop :=
  ∀ n, P7271608832390795398.a n = A161580 (n + 1)

end A161580

/-!
# A161581: a(n) = (3n)!/(n!(n+1)!(n+2)!).

The programs for A161581, the canonical program `A161581.P6997675696429681006` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161581 has offset 3).

The definition of A161581 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161581.P6997675696429681006

`1/2*A005789(n+3)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A161581

/-- `1/2*A005789(n+3)` -/
def P6997675696429681006.Spec : Prop :=
  ∀ n, P6997675696429681006.a n = (A161581 (n + 3) : ℚ)

end A161581

/-! ## A161581.P11356537841607389644

`A006480(n+3)/((n+4)²*(n+5))`
-/

namespace A161581.P11356537841607389644
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006480 (n + 3) : ℚ) / ((n + 4) ^ 2 * (n + 5) : ℚ)

end

end A161581.P11356537841607389644

namespace A161581

/-- `A006480(n+3)/((n+4)²*(n+5))` -/
def P11356537841607389644.Spec : Prop :=
  ∀ n, P11356537841607389644.a n = (A161581 (n + 3) : ℚ)

end A161581

/-! ## A161581.P2930347410887823949

`A005789(3+n)/2`
-/

namespace A161581.P2930347410887823949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005789 (3 + n) : ℚ) / 2

end

end A161581.P2930347410887823949

namespace A161581

/-- `A005789(3+n)/2` -/
def P2930347410887823949.Spec : Prop :=
  ∀ n, P2930347410887823949.a n = (A161581 (n + 3) : ℚ)

end A161581

/-! ## A161581.P15717190699551295244

`A060854(A167614(n+3))/2`
-/

namespace A161581.P15717190699551295244
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060854 (A167614 (n + 3)).toNat : ℚ) / 2

end

end A161581.P15717190699551295244

namespace A161581

/-- `A060854(A167614(n+3))/2` -/
def P15717190699551295244.Spec : Prop :=
  ∀ n, P15717190699551295244.a n = (A161581 (n + 3) : ℚ)

end A161581

/-! ## A161581.P13112351345194765798

`A060854(A055998(n+3)+1)/2`
-/

namespace A161581.P13112351345194765798
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060854 (A055998 (n + 3) + 1).toNat : ℚ) / 2

end

end A161581.P13112351345194765798

namespace A161581

/-- `A060854(A055998(n+3)+1)/2` -/
def P13112351345194765798.Spec : Prop :=
  ∀ n, P13112351345194765798.a n = (A161581 (n + 3) : ℚ)

end A161581

/-!
# A161582: The list of the k values in the common solutions to the 2 equations 5*k+1 = A^2, 9*k+1 = B^2.

The programs for A161582, the canonical program `A161582.P12958749018995494899` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161582 has offset 1).

The definition of A161582 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161582.P6668201262541223424

`ogf(7x/(1-48x+48x^2-x^3))`
-/

namespace A161582.P6668201262541223424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7] [1, -48, 48, -1] n

end

end A161582.P6668201262541223424

namespace A161582

/-- `ogf(7x/(1-48x+48x^2-x^3))` -/
def P6668201262541223424.Spec : Prop :=
  ∀ n, P6668201262541223424.a n = A161582 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6668201262541223424.correct : P6668201262541223424.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161582, Nat.add_sub_cancel, A161582.P6668201262541223424.a, A161582.P12958749018995494899.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161582

/-! ## A161582.P12958749018995494899

`48*a(n-1)-48*a(n-2)+a(n-3)` with `a(0)=0, a(1)=7, a(2)=336`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161582

/-- `48*a(n-1)-48*a(n-2)+a(n-3)` -/
def P12958749018995494899.Spec : Prop :=
  ∀ n, P12958749018995494899.a n = A161582 (n + 1)

theorem P12958749018995494899.correct : P12958749018995494899.Spec := by
  intro n
  simp only [A161582, Nat.add_sub_cancel]

end A161582

/-! ## A161582.P14421623685321441908

`(-1)^(n+2)*7*A156093(n)`
-/

namespace A161582.P14421623685321441908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n + 2) * 7 * A156093 n

end

end A161582.P14421623685321441908

namespace A161582

/-- `(-1)^(n+2)*7*A156093(n)` -/
def P14421623685321441908.Spec : Prop :=
  ∀ n, P14421623685321441908.a n = A161582 (n + 1)

end A161582

/-! ## A161582.P1079017829120518402

`(-1)^(n+2)*7*A156092(n)/9`
-/

namespace A161582.P1079017829120518402
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ (n + 2) * 7 * A156092 n : ℚ) / 9

end

end A161582.P1079017829120518402

namespace A161582

/-- `(-1)^(n+2)*7*A156092(n)/9` -/
def P1079017829120518402.Spec : Prop :=
  ∀ n, P1079017829120518402.a n = (A161582 (n + 1) : ℚ)

end A161582

/-! ## A161582.P12371879323547303756

`∑[A049686(n)]`
-/

namespace A161582.P12371879323547303756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049686 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161582.P12371879323547303756

namespace A161582

/-- `∑[A049686(n)]` -/
def P12371879323547303756.Spec : Prop :=
  ∀ n, P12371879323547303756.a n = A161582 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12371879323547303756.correct : P12371879323547303756.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161582] [A161582.P12371879323547303756.f1, A161582.P12371879323547303756.a, A161582.P12958749018995494899.a] [A049686, A049686.P13805215257628979111.a]

end A161582

/-! ## A161582.P4910410645577480638

`record[∑[A156088(n)]]`
-/

namespace A161582.P4910410645577480638
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156088 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161582.P4910410645577480638

namespace A161582

/-- `record[∑[A156088(n)]]` -/
def P4910410645577480638.Spec : Prop :=
  ∀ n, P4910410645577480638.a n = A161582 (n + 1)

end A161582

/-! ## A161582.P16625870582831149236

`∑[A004187(2*n)]`
-/

namespace A161582.P16625870582831149236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004187 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161582.P16625870582831149236

namespace A161582

/-- `∑[A004187(2*n)]` -/
def P16625870582831149236.Spec : Prop :=
  ∀ n, P16625870582831149236.a n = A161582 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16625870582831149236.correct : P16625870582831149236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161582] [A161582.P16625870582831149236.f1, A161582.P16625870582831149236.a, A161582.P12958749018995494899.a] [A004187, A004187.P8580463108432200656.a]

end A161582

/-! ## A161582.P4328240268910397460

`∑[A000045(8*n)/3]`
-/

namespace A161582.P4328240268910397460
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (8 * n) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161582.P4328240268910397460

namespace A161582

/-- `∑[A000045(8*n)/3]` -/
def P4328240268910397460.Spec : Prop :=
  ∀ n, P4328240268910397460.a n = (A161582 (n + 1) : ℚ)

end A161582

/-! ## A161582.P11350669132777216334

`A004187(n+n)+a(n-1)` with `a(0)=0`
-/

namespace A161582.P11350669132777216334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A004187 (n + n) + a (n - 1)

end

end A161582.P11350669132777216334

namespace A161582

/-- `A004187(n+n)+a(n-1)` -/
def P11350669132777216334.Spec : Prop :=
  ∀ n, P11350669132777216334.a n = A161582 (n + 1)

end A161582

/-! ## A161582.P7628757763080852668

`floor((A000045(2*(2*n+1))/3)²)`
-/

namespace A161582.P7628757763080852668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A000045 (2 * (2 * n + 1)) : ℚ) / 3) ^ 2⌋

end

end A161582.P7628757763080852668

namespace A161582

/-- `floor((A000045(2*(2*n+1))/3)²)` -/
def P7628757763080852668.Spec : Prop :=
  ∀ n, P7628757763080852668.a n = A161582 (n + 1)

end A161582

/-!
# A161583: The list of the k values in the common solutions to the 2 equations 15*k+1 = A^2, 19*k+1 = B^2.

The programs for A161583, the canonical program `A161583.P30962155620804538` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161583 has offset 1).

The definition of A161583 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161583.P30962155620804538

`ogf(17x/(1-288x+288x^2-x^3))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161583

/-- `ogf(17x/(1-288x+288x^2-x^3))` -/
def P30962155620804538.Spec : Prop :=
  ∀ n, P30962155620804538.a n = A161583 (n + 1)

theorem P30962155620804538.correct : P30962155620804538.Spec := by
  intro n
  simp only [A161583, Nat.add_sub_cancel]

end A161583

/-! ## A161583.P6245621350163321228

`(A161599(n+1)-A078366(n))*A078366(n)`
-/

namespace A161583.P6245621350163321228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A161599 (n + 1) - A078366 n) * A078366 n

end

end A161583.P6245621350163321228

namespace A161583

/-- `(A161599(n+1)-A078366(n))*A078366(n)` -/
def P6245621350163321228.Spec : Prop :=
  ∀ n, P6245621350163321228.a n = A161583 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6245621350163321228.correct : P6245621350163321228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161583] [A161583.P6245621350163321228.a, A161583.P30962155620804538.a] [A078366, A078366.P135284017620035086.a, A161599, A161599.P14859172815607287984.a]

end A161583

/-! ## A161583.P14844330080561058463

`round(A161595(n+1)²/15)`
-/

namespace A161583.P14844330080561058463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A161595 (n + 1) ^ 2 : ℚ) / 15)

end

end A161583.P14844330080561058463

namespace A161583

/-- `round(A161595(n+1)²/15)` -/
def P14844330080561058463.Spec : Prop :=
  ∀ n, P14844330080561058463.a n = A161583 (n + 1)

end A161583

/-! ## A161583.P4669963688067910294

`round(A161599(n+1)²/19)`
-/

namespace A161583.P4669963688067910294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A161599 (n + 1) ^ 2 : ℚ) / 19)

end

end A161583.P4669963688067910294

namespace A161583

/-- `round(A161599(n+1)²/19)` -/
def P4669963688067910294.Spec : Prop :=
  ∀ n, P4669963688067910294.a n = A161583 (n + 1)

end A161583

/-! ## A161583.P14366109798159037484

`A097831(2*n)-A078366(n)²`
-/

namespace A161583.P14366109798159037484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097831 (2 * n) - A078366 n ^ 2

end

end A161583.P14366109798159037484

namespace A161583

/-- `A097831(2*n)-A078366(n)²` -/
def P14366109798159037484.Spec : Prop :=
  ∀ n, P14366109798159037484.a n = A161583 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14366109798159037484.correct : P14366109798159037484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161583] [A161583.P14366109798159037484.a, A161583.P30962155620804538.a] [A078366, A078366.P135284017620035086.a, A097831, A097831.P4610691169848550978.a]

end A161583

/-!
# A161584: The list of the k values in the common solutions to the 2 equations 13*k+1 = A^2, 17*k+1 = B^2.

The programs for A161584, the canonical program `A161584.P2950343829253495090` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161584 has offset 1).

The definition of A161584 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161584.P2950343829253495090

`ogf(15x/(1-224x+224x^2-x^3))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161584

/-- `ogf(15x/(1-224x+224x^2-x^3))` -/
def P2950343829253495090.Spec : Prop :=
  ∀ n, P2950343829253495090.a n = A161584 (n + 1)

theorem P2950343829253495090.correct : P2950343829253495090.Spec := by
  intro n
  simp only [A161584, Nat.add_sub_cancel]

end A161584

/-! ## A161584.P10221159874305590357

`∑[record[A000035(n)*A078364(n)]]`
-/

namespace A161584.P10221159874305590357
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A078364 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161584.P10221159874305590357

namespace A161584

/-- `∑[record[A000035(n)*A078364(n)]]` -/
def P10221159874305590357.Spec : Prop :=
  ∀ n, P10221159874305590357.a n = A161584 (n + 1)

end A161584

/-! ## A161584.P14889785025417742269

`(A161591(n+1)-A078364(n))*A078364(n)`
-/

namespace A161584.P14889785025417742269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A161591 (n + 1) - A078364 n) * A078364 n

end

end A161584.P14889785025417742269

namespace A161584

/-- `(A161591(n+1)-A078364(n))*A078364(n)` -/
def P14889785025417742269.Spec : Prop :=
  ∀ n, P14889785025417742269.a n = A161584 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14889785025417742269.correct : P14889785025417742269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161584] [A161584.P14889785025417742269.a, A161584.P2950343829253495090.a] [A078364, A078364.P15419036456267862370.a, A161591, A161591.P6909622671025786595.a]

end A161584

/-! ## A161584.P4379632214996778651

`round(A160682(n+1)²/13)`
-/

namespace A161584.P4379632214996778651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A160682 (n + 1) ^ 2 : ℚ) / 13)

end

end A161584.P4379632214996778651

namespace A161584

/-- `round(A160682(n+1)²/13)` -/
def P4379632214996778651.Spec : Prop :=
  ∀ n, P4379632214996778651.a n = A161584 (n + 1)

end A161584

/-! ## A161584.P1109751781519705434

`A097829(2*n)-A078364(n)²`
-/

namespace A161584.P1109751781519705434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097829 (2 * n) - A078364 n ^ 2

end

end A161584.P1109751781519705434

namespace A161584

/-- `A097829(2*n)-A078364(n)²` -/
def P1109751781519705434.Spec : Prop :=
  ∀ n, P1109751781519705434.a n = A161584 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1109751781519705434.correct : P1109751781519705434.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161584] [A161584.P1109751781519705434.a, A161584.P2950343829253495090.a] [A078364, A078364.P15419036456267862370.a, A097829, A097829.P16679827882363471065.a]

end A161584

/-!
# A161585: The list of the k values in the common solutions to the 2 equations 7*k+1 = A^2, 11*k+1 = B^2.

The programs for A161585, the canonical program `A161585.P17085343342767612232` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161585 has offset 1).

The definition of A161585 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161585.P17085343342767612232

`ogf(9x/(1-80x+80x^2-x^3))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161585

/-- `ogf(9x/(1-80x+80x^2-x^3))` -/
def P17085343342767612232.Spec : Prop :=
  ∀ n, P17085343342767612232.a n = A161585 (n + 1)

theorem P17085343342767612232.correct : P17085343342767612232.Spec := by
  intro n
  simp only [A161585, Nat.add_sub_cancel]

end A161585

/-! ## A161585.P9051720325880647148

`∑[A018913(2*n)]`
-/

namespace A161585.P9051720325880647148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018913 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161585.P9051720325880647148

namespace A161585

/-- `∑[A018913(2*n)]` -/
def P9051720325880647148.Spec : Prop :=
  ∀ n, P9051720325880647148.a n = A161585 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9051720325880647148.correct : P9051720325880647148.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161585] [A161585.P9051720325880647148.f1, A161585.P9051720325880647148.a, A161585.P17085343342767612232.a] [A018913, A018913.P2691531204528918259.a]

end A161585

/-! ## A161585.P1466294705906096358

`A018913(n*2)+a(n-1)` with `a(0)=0`
-/

namespace A161585.P1466294705906096358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A018913 (n * 2) + a (n - 1)

end

end A161585.P1466294705906096358

namespace A161585

/-- `A018913(n*2)+a(n-1)` -/
def P1466294705906096358.Spec : Prop :=
  ∀ n, P1466294705906096358.a n = A161585 (n + 1)

end A161585

/-! ## A161585.P12522000104866268972

`∑[record[A018913(A230641(n))]]`
-/

namespace A161585.P12522000104866268972
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018913 (A230641 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161585.P12522000104866268972

namespace A161585

/-- `∑[record[A018913(A230641(n))]]` -/
def P12522000104866268972.Spec : Prop :=
  ∀ n, P12522000104866268972.a n = A161585 (n + 1)

end A161585

/-! ## A161585.P10612206796589891786

`∑[A018913(A004277(n))]-1`
-/

namespace A161585.P10612206796589891786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018913 (A004277 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A161585.P10612206796589891786

namespace A161585

/-- `∑[A018913(A004277(n))]-1` -/
def P10612206796589891786.Spec : Prop :=
  ∀ n, P10612206796589891786.a n = A161585 (n + 1)

end A161585

/-! ## A161585.P712479720518511826

`lcm(∑[A070998(n)], A018913(n))`
-/

namespace A161585.P712479720518511826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070998 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (A018913 n)

end

end A161585.P712479720518511826

namespace A161585

/-- `lcm(∑[A070998(n)], A018913(n))` -/
def P712479720518511826.Spec : Prop :=
  ∀ n, (P712479720518511826.a n : ℤ) = A161585 (n + 1)

end A161585

/-! ## A161585.P203485088247826027

`A018913(n+1)*A018913(n)`
-/

namespace A161585.P203485088247826027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018913 (n + 1) * A018913 n

end

end A161585.P203485088247826027

namespace A161585

/-- `A018913(n+1)*A018913(n)` -/
def P203485088247826027.Spec : Prop :=
  ∀ n, P203485088247826027.a n = A161585 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P203485088247826027.correct : P203485088247826027.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161585] [A161585.P203485088247826027.a, A161585.P17085343342767612232.a] [A018913, A018913.P2691531204528918259.a]

end A161585

/-! ## A161585.P12216965937228651426

`A018913(n)/3*A065100(n)`
-/

namespace A161585.P12216965937228651426
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A018913 n : ℚ) / 3 * (A065100 n : ℚ)

end

end A161585.P12216965937228651426

namespace A161585

/-- `A018913(n)/3*A065100(n)` -/
def P12216965937228651426.Spec : Prop :=
  ∀ n, P12216965937228651426.a n = (A161585 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12216965937228651426.correct : P12216965937228651426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161585] [A161585.P12216965937228651426.a, A161585.P17085343342767612232.a] [A018913, A018913.P2691531204528918259.a, A065100, A065100.P9079584606151478998.a]

end A161585

/-! ## A161585.P10294359358894378876

`(A057081(n)-A018913(n))*A018913(n)`
-/

namespace A161585.P10294359358894378876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057081 n - A018913 n) * A018913 n

end

end A161585.P10294359358894378876

namespace A161585

/-- `(A057081(n)-A018913(n))*A018913(n)` -/
def P10294359358894378876.Spec : Prop :=
  ∀ n, P10294359358894378876.a n = A161585 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10294359358894378876.correct : P10294359358894378876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161585] [A161585.P10294359358894378876.a, A161585.P17085343342767612232.a] [A018913, A018913.P2691531204528918259.a, A057081, A057081.P13507815277657479236.a]

end A161585

/-! ## A161585.P2422606754019983761

`∑[∑[A056918(2*n+1)]-A056918(2*n+1)]`
-/

namespace A161585.P2422606754019983761
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056918 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A056918 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161585.P2422606754019983761

namespace A161585

/-- `∑[∑[A056918(2*n+1)]-A056918(2*n+1)]` -/
def P2422606754019983761.Spec : Prop :=
  ∀ n, P2422606754019983761.a n = A161585 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P2422606754019983761.correct : P2422606754019983761.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A161585] [A161585.P2422606754019983761.f2, A161585.P2422606754019983761.f1, A161585.P2422606754019983761.a, A161585.P17085343342767612232.a] [A056918, A056918.P5865921965296774137.a]

end A161585

/-!
# A161586: The list of the k values in the common solutions to the 2 equations 9*k+1=A^2, 13*k+1=B^2.

The programs for A161586, the canonical program `A161586.P17861199773777285848` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161586 has offset 1).

The definition of A161586 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161586.P17861199773777285848

`ogf(11x/(1-120x+120x^2-x^3))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161586

/-- `ogf(11x/(1-120x+120x^2-x^3))` -/
def P17861199773777285848.Spec : Prop :=
  ∀ n, P17861199773777285848.a n = A161586 (n + 1)

theorem P17861199773777285848.correct : P17861199773777285848.Spec := by
  intro n
  simp only [A161586, Nat.add_sub_cancel]

end A161586

/-! ## A161586.P17653193894348098082

`round(A092936(2*n+1)/9)`
-/

namespace A161586.P17653193894348098082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A092936 (2 * n + 1) : ℚ) / 9)

end

end A161586.P17653193894348098082

namespace A161586

/-- `round(A092936(2*n+1)/9)` -/
def P17653193894348098082.Spec : Prop :=
  ∀ n, P17653193894348098082.a n = A161586 (n + 1)

end A161586

/-! ## A161586.P9279361563188381186

`∑[A075835(2*n+1)]/3`
-/

namespace A161586.P9279361563188381186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075835 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3

end

end A161586.P9279361563188381186

namespace A161586

/-- `∑[A075835(2*n+1)]/3` -/
def P9279361563188381186.Spec : Prop :=
  ∀ n, P9279361563188381186.a n = (A161586 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9279361563188381186.correct : P9279361563188381186.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161586] [A161586.P9279361563188381186.f1, A161586.P9279361563188381186.a, A161586.P17861199773777285848.a] [A075835, A075835.P12090099342694085290.a]

end A161586

/-! ## A161586.P13416307499618811353

`(A004190(n)-A078922(n+1))*A004190(n)`
-/

namespace A161586.P13416307499618811353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004190 n - A078922 (n + 1)) * A004190 n

end

end A161586.P13416307499618811353

namespace A161586

/-- `(A004190(n)-A078922(n+1))*A004190(n)` -/
def P13416307499618811353.Spec : Prop :=
  ∀ n, P13416307499618811353.a n = A161586 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13416307499618811353.correct : P13416307499618811353.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161586] [A161586.P13416307499618811353.a, A161586.P17861199773777285848.a] [A004190, A004190.P14296811237268969978.a, A078922, A078922.P10780578582202658458.a]

end A161586

/-! ## A161586.P14628215662304998711

`∑[A004190(2*n+1)]-A004190(2*n+1)`
-/

namespace A161586.P14628215662304998711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004190 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A004190 (2 * n + 1)

end

end A161586.P14628215662304998711

namespace A161586

/-- `∑[A004190(2*n+1)]-A004190(2*n+1)` -/
def P14628215662304998711.Spec : Prop :=
  ∀ n, P14628215662304998711.a n = A161586 (n + 1)

end A161586

/-!
# A161587: a(n) = 13*n^2 + 10*n + 1.

The programs for A161587, the canonical program `A161587.P766217848207806068` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161587 has offset 0).

The definition of A161587 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `13*n²+10*n+1` (program `A161587.P766217848207806068`, by `A161587.P766217848207806068.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161587.P12608170513738652636

`ogf((1+21x+4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A161587.P12608170513738652636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 21, 4] [1, -3, 3, -1] n

end

end A161587.P12608170513738652636

namespace A161587

/-- `ogf((1+21x+4x^2)/(1-3x+3x^2-x^3))` -/
def P12608170513738652636.Spec : Prop :=
  ∀ n, P12608170513738652636.a n = A161587 n

/-- Found by the tactic `generating_function`. -/
theorem P12608170513738652636.correct : P12608170513738652636.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161587, Nat.add_sub_cancel, A161587.P12608170513738652636.a, A161587.P766217848207806068.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161587

/-! ## A161587.P766217848207806068

`13*n²+10*n+1`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161587

/-- `13*n²+10*n+1` -/
def P766217848207806068.Spec : Prop :=
  ∀ n, (P766217848207806068.a n : ℤ) = A161587 n

theorem P766217848207806068.correct : P766217848207806068.Spec := by
  intro n
  simp only [A161587]

end A161587

/-! ## A161587.P10269479413589622448

`a(n-1)+26*n-3` with `a(0)=1`
-/

namespace A161587.P10269479413589622448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (26 * n : ℤ) - 3

end

end A161587.P10269479413589622448

namespace A161587

/-- `a(n-1)+26*n-3` -/
def P10269479413589622448.Spec : Prop :=
  ∀ n, P10269479413589622448.a n = A161587 n

/-- Found by the tactic `induction_first_order`. -/
theorem P10269479413589622448.correct : P10269479413589622448.Spec := by
  intro n
  induction n with
  | zero => simp [A161587, A161587.P10269479413589622448.a, A161587.P766217848207806068.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A161587, Nat.add_sub_cancel, A161587.P10269479413589622448.a, A161587.P766217848207806068.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A161587

/-! ## A161587.P12073411580383877144

`∑[a(n-1)+26]` with `a(0)=1, a(1)=23`
-/

namespace A161587.P12073411580383877144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 23] fun n f1 =>
  f1 (n - 1) + 26

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161587.P12073411580383877144

namespace A161587

/-- `∑[a(n-1)+26]` -/
def P12073411580383877144.Spec : Prop :=
  ∀ n, (P12073411580383877144.a n : ℤ) = A161587 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12073411580383877144.correct : P12073411580383877144.Spec := by
  sequence_tactic Tactics.keepers_merged [A161587] [A161587.P12073411580383877144.f1, A161587.P12073411580383877144.a, A161587.P766217848207806068.a] []

end A161587

/-! ## A161587.P5888378759726152079

`∑[ogf((1+21x+4x^2)/(1-2x+x^2))]`
-/

namespace A161587.P5888378759726152079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 21, 4] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161587.P5888378759726152079

namespace A161587

/-- `∑[ogf((1+21x+4x^2)/(1-2x+x^2))]` -/
def P5888378759726152079.Spec : Prop :=
  ∀ n, P5888378759726152079.a n = A161587 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5888378759726152079.correct : P5888378759726152079.Spec := by
  sequence_tactic Tactics.keepers_merged [A161587] [A161587.P5888378759726152079.f1, A161587.P5888378759726152079.a, A161587.P766217848207806068.a] []

end A161587

/-! ## A161587.P16627451062521641661

`abs(xor(1, (13*n+11)*n)-n)`
-/

namespace A161587.P16627451062521641661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.xor 1 ((13 * n + 11) * n) : ℤ) - (n : ℤ)|

end

end A161587.P16627451062521641661

namespace A161587

/-- `abs(xor(1, (13*n+11)*n)-n)` -/
def P16627451062521641661.Spec : Prop :=
  ∀ n, P16627451062521641661.a n = A161587 n

end A161587

/-! ## A161587.P14294287325187092413

`xor(2, A387659(n))`
-/

namespace A161587.P14294287325187092413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A387659 n)

end

end A161587.P14294287325187092413

namespace A161587

/-- `xor(2, A387659(n))` -/
def P14294287325187092413.Spec : Prop :=
  ∀ n, P14294287325187092413.a n = A161587 n

end A161587

/-! ## A161587.P6546903070259404363

`abs(n*(n-3)-A195026(n)-1)`
-/

namespace A161587.P6546903070259404363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) * ((n : ℤ) - 3) - A195026 n - 1|

end

end A161587.P6546903070259404363

namespace A161587

/-- `abs(n*(n-3)-A195026(n)-1)` -/
def P6546903070259404363.Spec : Prop :=
  ∀ n, P6546903070259404363.a n = A161587 n

end A161587

/-! ## A161587.P11409225808404786073

`A017474(n)%A016958(n)`
-/

namespace A161587.P11409225808404786073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017474 n) (A016958 n)

end

end A161587.P11409225808404786073

namespace A161587

/-- `A017474(n)%A016958(n)` -/
def P11409225808404786073.Spec : Prop :=
  ∀ n, P11409225808404786073.a n = A161587 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11409225808404786073.correct : P11409225808404786073.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161587] [A161587.P11409225808404786073.a, A161587.P766217848207806068.a] [A016958, A016958.P743767780414774553.a, A017474, A017474.P13447193533429871447.a]

end A161587

/-! ## A161587.P16546131924185086194

`record[n²-A266087(n+1)]`
-/

namespace A161587.P16546131924185086194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A266087 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161587.P16546131924185086194

namespace A161587

/-- `record[n²-A266087(n+1)]` -/
def P16546131924185086194.Spec : Prop :=
  ∀ n, P16546131924185086194.a n = A161587 n

end A161587

/-! ## A161587.P15959813174693318815

`∑[abs(3-2*A312938(3*n))]`
-/

namespace A161587.P15959813174693318815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 - 2 * A312938 (3 * n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161587.P15959813174693318815

namespace A161587

/-- `∑[abs(3-2*A312938(3*n))]` -/
def P15959813174693318815.Spec : Prop :=
  ∀ n, P15959813174693318815.a n = A161587 n

end A161587

/-! ## A161587.P358822919234689154

`∑[A023443(abs(abs(2*(n+1)-29*n)-n))]`
-/

namespace A161587.P358822919234689154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 |(|(2 * (n + 1) : ℤ) - (29 * n : ℤ)| - (n : ℤ))|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161587.P358822919234689154

namespace A161587

/-- `∑[A023443(abs(abs(2*(n+1)-29*n)-n))]` -/
def P358822919234689154.Spec : Prop :=
  ∀ n, P358822919234689154.a n = A161587 n

end A161587

/-!
# A161588: The list of the k values in the common solutions to the 2 equations 11*k+1 = A^2, 15*k+1 = B^2.

The programs for A161588, the canonical program `A161588.P1755004522765788922` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161588 has offset 1).

The definition of A161588 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161588.P1755004522765788922

`ogf(13x/(1-168x+168x^2-x^3))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161588

/-- `ogf(13x/(1-168x+168x^2-x^3))` -/
def P1755004522765788922.Spec : Prop :=
  ∀ n, P1755004522765788922.a n = A161588 (n + 1)

theorem P1755004522765788922.correct : P1755004522765788922.Spec := by
  intro n
  simp only [A161588, Nat.add_sub_cancel]

end A161588

/-! ## A161588.P13522398396711430399

`floor(A085260(n+1)²/11)`
-/

namespace A161588.P13522398396711430399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A085260 (n + 1) ^ 2 : ℚ) / 11⌋

end

end A161588.P13522398396711430399

namespace A161588

/-- `floor(A085260(n+1)²/11)` -/
def P13522398396711430399.Spec : Prop :=
  ∀ n, P13522398396711430399.a n = A161588 (n + 1)

end A161588

/-! ## A161588.P18236823826647564354

`(A078362(n)-A085260(n+1))*A078362(n)`
-/

namespace A161588.P18236823826647564354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A078362 n - A085260 (n + 1)) * A078362 n

end

end A161588.P18236823826647564354

namespace A161588

/-- `(A078362(n)-A085260(n+1))*A078362(n)` -/
def P18236823826647564354.Spec : Prop :=
  ∀ n, P18236823826647564354.a n = A161588 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18236823826647564354.correct : P18236823826647564354.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161588] [A161588.P18236823826647564354.a, A161588.P1755004522765788922.a] [A078362, A078362.P2036950443164086940.a, A085260, A085260.P16635190550543137938.a]

end A161588

/-!
# A161591: The list of the B values in the common solutions to the 2 equations 13*k + 1 = A^2, 17*k + 1 = B^2.

The programs for A161591, the canonical program `A161591.P6909622671025786595` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161591 has offset 1).

The definition of A161591 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161591.P6909622671025786595

`ogf((1+x)/(1-15x+x^2))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161591

/-- `ogf((1+x)/(1-15x+x^2))` -/
def P6909622671025786595.Spec : Prop :=
  ∀ n, P6909622671025786595.a n = A161591 (n + 1)

theorem P6909622671025786595.correct : P6909622671025786595.Spec := by
  intro n
  simp only [A161591, Nat.add_sub_cancel]

end A161591

/-! ## A161591.P9484179401241401857

`15*a(n-1)-a(n-2)` with `a(0)=1, a(1)=16`
-/

namespace A161591.P9484179401241401857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  15 * a (n - 1) - a (n - 2)

end

end A161591.P9484179401241401857

namespace A161591

/-- `15*a(n-1)-a(n-2)` -/
def P9484179401241401857.Spec : Prop :=
  ∀ n, P9484179401241401857.a n = A161591 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9484179401241401857.correct : P9484179401241401857.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161591, Nat.add_sub_cancel, A161591.P9484179401241401857.a, A161591.P6909622671025786595.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161591

/-! ## A161591.P17061709884123553287

`Δ[A098302(n)]`
-/

namespace A161591.P17061709884123553287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098302 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161591.P17061709884123553287

namespace A161591

/-- `Δ[A098302(n)]` -/
def P17061709884123553287.Spec : Prop :=
  ∀ n, P17061709884123553287.a n = A161591 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17061709884123553287.correct : P17061709884123553287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161591] [A161591.P17061709884123553287.f1, A161591.P17061709884123553287.a, A161591.P6909622671025786595.a] [A098302, A098302.P18306264538160436542.a]

end A161591

/-! ## A161591.P11670417138287281078

`∑[A078365(n)]-1`
-/

namespace A161591.P11670417138287281078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078365 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A161591.P11670417138287281078

namespace A161591

/-- `∑[A078365(n)]-1` -/
def P11670417138287281078.Spec : Prop :=
  ∀ n, P11670417138287281078.a n = A161591 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11670417138287281078.correct : P11670417138287281078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161591] [A161591.P11670417138287281078.f1, A161591.P11670417138287281078.a, A161591.P6909622671025786595.a] [A078365, A078365.P6772546135818025039.a]

end A161591

/-! ## A161591.P17161931586630062430

`A098302(n+1)-A098302(n)`
-/

namespace A161591.P17161931586630062430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098302 (n + 1) - A098302 n

end

end A161591.P17161931586630062430

namespace A161591

/-- `A098302(n+1)-A098302(n)` -/
def P17161931586630062430.Spec : Prop :=
  ∀ n, P17161931586630062430.a n = A161591 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17161931586630062430.correct : P17161931586630062430.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161591] [A161591.P17161931586630062430.a, A161591.P6909622671025786595.a] [A098302, A098302.P18306264538160436542.a]

end A161591

/-! ## A161591.P661878719173604736

`∑[2*A160682(n+1)]-A160682(n+1)`
-/

namespace A161591.P661878719173604736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A160682 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A160682 (n + 1)

end

end A161591.P661878719173604736

namespace A161591

/-- `∑[2*A160682(n+1)]-A160682(n+1)` -/
def P661878719173604736.Spec : Prop :=
  ∀ n, P661878719173604736.a n = A161591 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P661878719173604736.correct : P661878719173604736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161591] [A161591.P661878719173604736.f1, A161591.P661878719173604736.a, A161591.P6909622671025786595.a] [A160682, A160682.P1251188409456780589.a]

end A161591

/-! ## A161591.P1881751747570574415

`A030452(2*(n+1))-A030452(2*n+1)`
-/

namespace A161591.P1881751747570574415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030452 (2 * (n + 1)) - A030452 (2 * n + 1)

end

end A161591.P1881751747570574415

namespace A161591

/-- `A030452(2*(n+1))-A030452(2*n+1)` -/
def P1881751747570574415.Spec : Prop :=
  ∀ n, P1881751747570574415.a n = A161591 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1881751747570574415.correct : P1881751747570574415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161591] [A161591.P1881751747570574415.a, A161591.P6909622671025786595.a] [A030452, A030452.P8396025091167087183.a]

end A161591

/-!
# A161594: a(n) = R(f(n)), where R = A004086 = reverse (decimal) digits, f = A071786 = reverse digits of prime factors.

The programs for A161594, there is no canonical definition to state claims against.
-/

/-! ## A161594.P8277352944720355200

`A004086(A071786(n+1))`
-/

namespace A161594.P8277352944720355200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (A071786 (n + 1)).toNat

end

end A161594.P8277352944720355200

/-! ## A161594.P14821530992017198986

`A056964(A071786(n+1))-A071786(A000027(n+1))`
-/

namespace A161594.P14821530992017198986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056964 (A071786 (n + 1)).toNat - A071786 (A000027 (n + 1)).toNat

end

end A161594.P14821530992017198986

/-! ## A161594.P8707931765888913358

`A135020(A071786(2*(n+1)))`
-/

namespace A161594.P8707931765888913358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135020 (A071786 (2 * (n + 1))).toNat

end

end A161594.P8707931765888913358

/-! ## A161594.P16388764764205782072

`A004093(A071786(5*(n+1)))`
-/

namespace A161594.P16388764764205782072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004093 (A071786 (5 * (n + 1))).toNat

end

end A161594.P16388764764205782072

/-! ## A161594.P11030840771736381865

`A068636(A071786(10*(n+1)))`
-/

namespace A161594.P11030840771736381865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068636 (A071786 (10 * (n + 1))).toNat

end

end A161594.P11030840771736381865

/-!
# A161595: The list of the A values in the common solutions to the 2 equations 15*k+1=A^2, 19*k+1=B^2.

The programs for A161595, the canonical program `A161595.P12284245329557157698` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161595 has offset 1).

The definition of A161595 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161595.P2719660475070042267

`ogf((1-x)/(1-17x+x^2))`
-/

namespace A161595.P2719660475070042267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -17, 1] n

end

end A161595.P2719660475070042267

namespace A161595

/-- `ogf((1-x)/(1-17x+x^2))` -/
def P2719660475070042267.Spec : Prop :=
  ∀ n, P2719660475070042267.a n = A161595 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2719660475070042267.correct : P2719660475070042267.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161595, Nat.add_sub_cancel, A161595.P2719660475070042267.a, A161595.P12284245329557157698.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161595

/-! ## A161595.P12284245329557157698

`17*a(n-1)-a(n-2)` with `a(0)=1, a(1)=16`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161595

/-- `17*a(n-1)-a(n-2)` -/
def P12284245329557157698.Spec : Prop :=
  ∀ n, P12284245329557157698.a n = A161595 (n + 1)

theorem P12284245329557157698.correct : P12284245329557157698.Spec := by
  intro n
  simp only [A161595, Nat.add_sub_cancel]

end A161595

/-! ## A161595.P12887094790440768893

`A078367(n)-a(n-1)` with `a(0)=1`
-/

namespace A161595.P12887094790440768893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A078367 n - a (n - 1)

end

end A161595.P12887094790440768893

namespace A161595

/-- `A078367(n)-a(n-1)` -/
def P12887094790440768893.Spec : Prop :=
  ∀ n, P12887094790440768893.a n = A161595 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12887094790440768893.correct : P12887094790440768893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161595] [A161595.P12887094790440768893.a, A161595.P12284245329557157698.a] [A078367, A078367.P13868056440944435490.a]

end A161595

/-! ## A161595.P4862082227114941703

`A099273(n+1)+A099273(n)`
-/

namespace A161595.P4862082227114941703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099273 (n + 1) + A099273 n

end

end A161595.P4862082227114941703

namespace A161595

/-- `A099273(n+1)+A099273(n)` -/
def P4862082227114941703.Spec : Prop :=
  ∀ n, P4862082227114941703.a n = A161595 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4862082227114941703.correct : P4862082227114941703.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161595] [A161595.P4862082227114941703.a, A161595.P12284245329557157698.a] [A099273, A099273.P12931323563485274699.a]

end A161595

/-! ## A161595.P6318313690199087026

`abs(Δ[A033999(n)*A099273(n)])`
-/

namespace A161595.P6318313690199087026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A099273 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A161595.P6318313690199087026

namespace A161595

/-- `abs(Δ[A033999(n)*A099273(n)])` -/
def P6318313690199087026.Spec : Prop :=
  ∀ n, P6318313690199087026.a n = A161595 (n + 1)

end A161595

/-! ## A161595.P14889419000557447317

`2*A078366(n)-A161599(n+1)`
-/

namespace A161595.P14889419000557447317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A078366 n - A161599 (n + 1)

end

end A161595.P14889419000557447317

namespace A161595

/-- `2*A078366(n)-A161599(n+1)` -/
def P14889419000557447317.Spec : Prop :=
  ∀ n, P14889419000557447317.a n = A161595 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14889419000557447317.correct : P14889419000557447317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161595] [A161595.P14889419000557447317.a, A161595.P12284245329557157698.a] [A078366, A078366.P135284017620035086.a, A161599, A161599.P14859172815607287984.a]

end A161595

/-! ## A161595.P15290001696312084326

`Δ[A161599(n+1)-A078366(n)]`
-/

namespace A161595.P15290001696312084326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161599 (n + 1) - A078366 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161595.P15290001696312084326

namespace A161595

/-- `Δ[A161599(n+1)-A078366(n)]` -/
def P15290001696312084326.Spec : Prop :=
  ∀ n, P15290001696312084326.a n = A161595 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15290001696312084326.correct : P15290001696312084326.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161595] [A161595.P15290001696312084326.f1, A161595.P15290001696312084326.a, A161595.P12284245329557157698.a] [A078366, A078366.P135284017620035086.a, A161599, A161599.P14859172815607287984.a]

end A161595

/-!
# A161597: Numbers such that TITO(n) = n, where TITO(n) = A161594(n).

The programs for A161597, there is no canonical definition to state claims against.
-/

/-! ## A161597.P5949749975166319367

`∪[A000040(1+n), A161600(n+1)]`
-/

namespace A161597.P5949749975166319367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161600 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161597.P5949749975166319367

/-! ## A161597.P18316849976805166678

`∪[A008578(n+1), A161600(n+1)]`
-/

namespace A161597.P18316849976805166678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161600 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161597.P18316849976805166678

/-! ## A161597.P9243755399894206304

`∪[A033946(n+1), A161600(n+1)]`
-/

namespace A161597.P9243755399894206304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161600 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161597.P9243755399894206304

/-! ## A161597.P1616207276893519062

`∪[A046022(n+1), A161600(n+1)]`
-/

namespace A161597.P1616207276893519062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161600 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161597.P1616207276893519062

/-! ## A161597.P10234943538537785240

`∪[A051948(n+1), A161600(n+1)]`
-/

namespace A161597.P10234943538537785240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161600 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161597.P10234943538537785240

/-! ## A161597.P11088924045710255769

`∪[A067126(n+1), A161600(n+1)]`
-/

namespace A161597.P11088924045710255769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161600 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161597.P11088924045710255769

/-! ## A161597.P8175735383252975799

`eq[1+n, A161594(n+1)]+1`
-/

namespace A161597.P8175735383252975799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161594 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A161597.P8175735383252975799

/-! ## A161597.P8182023099727301394

`eq[n, A161594(A028310(n))]`
-/

namespace A161597.P8182023099727301394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161594 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161597.P8182023099727301394

/-! ## A161597.P11106474050321560201

`A072227(A133137(n+1))`
-/

namespace A161597.P11106474050321560201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072227 (A133137 (n + 1)).toNat

end

end A161597.P11106474050321560201

/-!
# A161598: Numbers such that TITO(n) is not equal to n, where TITO(n) = A161594(n).

The programs for A161598, there is no canonical definition to state claims against.
-/

/-! ## A161598.P17605741576132568318

`eq[char[A161597(n+1)], A000007(n)]`
-/

namespace A161598.P17605741576132568318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161597 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A161598.P17605741576132568318

/-! ## A161598.P16399853917471510823

`eq[char[A161597(n+1)], A000038(n)]`
-/

namespace A161598.P16399853917471510823
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161597 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A161598.P16399853917471510823

/-! ## A161598.P2025873347929301039

`eq[char[A161597(n+1)], A020761(n)]`
-/

namespace A161598.P2025873347929301039
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161597 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020761 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A161598.P2025873347929301039

/-! ## A161598.P4141105036867690794

`eq[char[A161597(n+1)], A130706(n)]`
-/

namespace A161598.P4141105036867690794
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161597 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A161598.P4141105036867690794

/-! ## A161598.P15826246117917401139

`eq[char[A161597(n+1)], A154955(n+1)]`
-/

namespace A161598.P15826246117917401139
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161597 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154955 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A161598.P15826246117917401139

/-! ## A161598.P1955941978909736851

`eq[0, A019590(n+1)+char[A161597(n+1)]]`
-/

namespace A161598.P1955941978909736851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161597 (n + 1)

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (n + 1) + ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161598.P1955941978909736851

/-!
# A161599: The list of the B values in the common solutions to the 2 equations 15*k + 1 = A^2, 19*k + 1 = B^2.

The programs for A161599, the canonical program `A161599.P14859172815607287984` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161599 has offset 1).

The definition of A161599 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161599.P14859172815607287984

`ogf((1+x)/(1-17x+x^2))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161599

/-- `ogf((1+x)/(1-17x+x^2))` -/
def P14859172815607287984.Spec : Prop :=
  ∀ n, P14859172815607287984.a n = A161599 (n + 1)

theorem P14859172815607287984.correct : P14859172815607287984.Spec := by
  intro n
  simp only [A161599, Nat.add_sub_cancel]

end A161599

/-! ## A161599.P4034928658672430710

`17*a(n-1)-a(n-2)` with `a(0)=1, a(1)=18`
-/

namespace A161599.P4034928658672430710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  17 * a (n - 1) - a (n - 2)

end

end A161599.P4034928658672430710

namespace A161599

/-- `17*a(n-1)-a(n-2)` -/
def P4034928658672430710.Spec : Prop :=
  ∀ n, P4034928658672430710.a n = A161599 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4034928658672430710.correct : P4034928658672430710.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161599, Nat.add_sub_cancel, A161599.P4034928658672430710.a, A161599.P14859172815607287984.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161599

/-! ## A161599.P4574155245445290046

`Δ[A098304(n)]`
-/

namespace A161599.P4574155245445290046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098304 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161599.P4574155245445290046

namespace A161599

/-- `Δ[A098304(n)]` -/
def P4574155245445290046.Spec : Prop :=
  ∀ n, P4574155245445290046.a n = A161599 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4574155245445290046.correct : P4574155245445290046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161599] [A161599.P4574155245445290046.f1, A161599.P4574155245445290046.a, A161599.P14859172815607287984.a] [A098304, A098304.P12981750334638002667.a]

end A161599

/-! ## A161599.P135636001129994128

`∑[A078367(n)]-1`
-/

namespace A161599.P135636001129994128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078367 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A161599.P135636001129994128

namespace A161599

/-- `∑[A078367(n)]-1` -/
def P135636001129994128.Spec : Prop :=
  ∀ n, P135636001129994128.a n = A161599 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P135636001129994128.correct : P135636001129994128.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161599] [A161599.P135636001129994128.f1, A161599.P135636001129994128.a, A161599.P14859172815607287984.a] [A078367, A078367.P13868056440944435490.a]

end A161599

/-! ## A161599.P1390224771168621178

`A098304(n+1)-A098304(n)`
-/

namespace A161599.P1390224771168621178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098304 (n + 1) - A098304 n

end

end A161599.P1390224771168621178

namespace A161599

/-- `A098304(n+1)-A098304(n)` -/
def P1390224771168621178.Spec : Prop :=
  ∀ n, P1390224771168621178.a n = A161599 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1390224771168621178.correct : P1390224771168621178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161599] [A161599.P1390224771168621178.a, A161599.P14859172815607287984.a] [A098304, A098304.P12981750334638002667.a]

end A161599

/-! ## A161599.P9222965420087612956

`∑[2*A161595(n+1)]-A161595(n+1)`
-/

namespace A161599.P9222965420087612956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A161595 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A161595 (n + 1)

end

end A161599.P9222965420087612956

namespace A161599

/-- `∑[2*A161595(n+1)]-A161595(n+1)` -/
def P9222965420087612956.Spec : Prop :=
  ∀ n, P9222965420087612956.a n = A161599 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9222965420087612956.correct : P9222965420087612956.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161599] [A161599.P9222965420087612956.f1, A161599.P9222965420087612956.a, A161599.P14859172815607287984.a] [A161595, A161595.P12284245329557157698.a]

end A161599

