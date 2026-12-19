import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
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
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B008.C001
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A397700: Numbers p*q*r where p, q and r are distinct primes with p^2 + r^2 = 2*q^2.

The programs for A397700, there is no canonical definition to state claims against.
-/

/-! ## A397700.P4898258774625555413

`∩[A255356(n+1), A284876(n+1)]`
-/

namespace A397700.P4898258774625555413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255356 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284876 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397700.P4898258774625555413

/-! ## A397700.P15838960596116968742

`∩[A134604(n+1), A284876(n+1)]`
-/

namespace A397700.P15838960596116968742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134604 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284876 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397700.P15838960596116968742

/-! ## A397700.P6550818892459227512

`∩[A134601(n+1), A284876(n+1)]`
-/

namespace A397700.P6550818892459227512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134601 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284876 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397700.P6550818892459227512

/-!
# A397701: Numbers k such that sigma(k) = psi(k) + tau(k)^3 + omega(k)^3.

The programs for A397701, there is no canonical definition to state claims against.
-/

/-! ## A397701.P599598586074558010

`A000040(n+1)²*A153424(A287378(n+4))`
-/

namespace A397701.P599598586074558010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2 * A153424 (A287378 (n + 4)).toNat

end

end A397701.P599598586074558010

/-!
# A397704: a(0) = 0; for n > 0, a(n) = 1 + Sum_{k} a(e_k) where n = Sum_{k} 2^(e_k) is the binary expansion of n.

The programs for A397704, there is no canonical definition to state claims against.
-/

/-! ## A397704.P11472667493242571999

`A116549(n)-A033922(n)`
-/

namespace A397704.P11472667493242571999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116549 n - A033922 n

end

end A397704.P11472667493242571999

/-! ## A397704.P8253664698191710876

`A116549(n)-∑[A206774(A168101(n))]`
-/

namespace A397704.P8253664698191710876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206774 (A168101 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116549 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397704.P8253664698191710876

/-! ## A397704.P2595415535898688406

`A003434(A019565(n))`
-/

namespace A397704.P2595415535898688406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003434 (A019565 n).toNat

end

end A397704.P2595415535898688406

/-! ## A397704.P10892441268461082502

`A361838(ceil(2^(n-1)))%(n+1)`
-/

namespace A397704.P10892441268461082502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A361838 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat) (n + 1 : ℤ)

end

end A397704.P10892441268461082502

/-!
# A397705: Odd numbers m > 5, with no representation m = p + 2q with p, q prime and p <= q.

The programs for A397705, there is no canonical definition to state claims against.
-/

/-! ## A397705.P17072933655619010046

`1+2*A092873(n+1)`
-/

namespace A397705.P17072933655619010046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A092873 (n + 1)

end

end A397705.P17072933655619010046

/-!
# A397706: Number of ways to tile an equilateral triangle of side n in the triangular grid with n congruent polyiamonds, up to rotation and reflection of the triangle.

The programs for A397706, there is no canonical definition to state claims against.
-/

/-! ## A397706.P13903763201229009685

`A289522(A253413(n+1))`
-/

namespace A397706.P13903763201229009685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289522 (A253413 (n + 1)).toNat

end

end A397706.P13903763201229009685

/-! ## A397706.P13171864395504360359

`A259895(A240576(3*n+2))^A289439(n+3)`
-/

namespace A397706.P13171864395504360359
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259895 (A240576 (3 * n + 2)).toNat : ℚ) ^ (A289439 (n + 3) : ℤ)

end

end A397706.P13171864395504360359

/-! ## A397706.P4458696620877086357

`A259895(A240576(3*n+2))^A007953(3*n+1)`
-/

namespace A397706.P4458696620877086357
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259895 (A240576 (3 * n + 2)).toNat : ℚ) ^ (A007953 (3 * n + 1) : ℤ)

end

end A397706.P4458696620877086357

/-!
# A397707: Number of face-connected components of n polyhedral cells in the bisymmetric hendecahedral honeycomb, up to translation.

The programs for A397707, there is no canonical definition to state claims against.
-/

/-! ## A397707.P2050695091942251263

`A289509(A132739(n+1)+A053041(n+1))`
-/

namespace A397707.P2050695091942251263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289509 (A132739 (n + 1) + A053041 (n + 1)).toNat

end

end A397707.P2050695091942251263

/-!
# A397708: Number of face-connected components of n polyhedral cells in the sphenoid hendecahedral honeycomb, up to translation, rotation, and reflection of the honeycomb.

The programs for A397708, there is no canonical definition to state claims against.
-/

/-! ## A397708.P11941962714254562990

`A076594(a(n-1)+2)` with `a(0)=1, a(1)=1`
-/

namespace A397708.P11941962714254562990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A076594 (a (n - 1) + 2).toNat

end

end A397708.P11941962714254562990

/-!
# A397710: Composite numbers k such that k = rad(k) * lpf(k), where rad = A007947 and lpf is the least prime factor of k.

The programs for A397710, the canonical program `A397710.P1647549694478266187` is in `Seq.B008.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397710 has offset 1).

The definition of A397710 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397710.P1647549694478266187

`∪[A001248(n+1), A366825(n+1)]`

The canonical program, it is in `Seq.B008.C001`.
-/

namespace A397710

/-- `∪[A001248(n+1), A366825(n+1)]` -/
def P1647549694478266187.Spec : Prop :=
  ∀ n, (P1647549694478266187.a n : ℤ) = A397710 (n + 1)

theorem P1647549694478266187.correct : P1647549694478266187.Spec := by
  intro n
  simp only [A397710, Nat.add_sub_cancel]

end A397710

/-! ## A397710.P16829304776891405333

`filter[A398264(n+1), A359466(#)]`
-/

namespace A397710.P16829304776891405333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398264 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A397710.P16829304776891405333

namespace A397710

/-- `filter[A398264(n+1), A359466(#)]` -/
def P16829304776891405333.Spec : Prop :=
  ∀ n, P16829304776891405333.a n = A397710 (n + 1)

end A397710

/-! ## A397710.P5997212769702006858

`filter[A398264(n+1), A359471(#)]`
-/

namespace A397710.P5997212769702006858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398264 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359471 (f1 j).toNat = 1) n)

end

end A397710.P5997212769702006858

namespace A397710

/-- `filter[A398264(n+1), A359471(#)]` -/
def P5997212769702006858.Spec : Prop :=
  ∀ n, P5997212769702006858.a n = A397710 (n + 1)

end A397710

/-! ## A397710.P16937883952332007534

`filter[A398264(n+1), A359474(#)]`
-/

namespace A397710.P16937883952332007534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398264 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A397710.P16937883952332007534

namespace A397710

/-- `filter[A398264(n+1), A359474(#)]` -/
def P16937883952332007534.Spec : Prop :=
  ∀ n, P16937883952332007534.a n = A397710 (n + 1)

end A397710

/-! ## A397710.P11109433275379799630

`filter[A060687(n+1), A319710(#)]`
-/

namespace A397710.P11109433275379799630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319710 (f1 j).toNat = 1) n)

end

end A397710.P11109433275379799630

namespace A397710

/-- `filter[A060687(n+1), A319710(#)]` -/
def P11109433275379799630.Spec : Prop :=
  ∀ n, P11109433275379799630.a n = A397710 (n + 1)

end A397710

/-! ## A397710.P2305503982297440829

`∩[A060687(n+1), A398264(n+1)]`
-/

namespace A397710.P2305503982297440829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397710.P2305503982297440829

namespace A397710

/-- `∩[A060687(n+1), A398264(n+1)]` -/
def P2305503982297440829.Spec : Prop :=
  ∀ n, (P2305503982297440829.a n : ℤ) = A397710 (n + 1)

end A397710

/-! ## A397710.P9260827658123599430

`filter[A365869(n+1), A359471(#)]`
-/

namespace A397710.P9260827658123599430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365869 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359471 (f1 j).toNat = 1) n)

end

end A397710.P9260827658123599430

namespace A397710

/-- `filter[A365869(n+1), A359471(#)]` -/
def P9260827658123599430.Spec : Prop :=
  ∀ n, P9260827658123599430.a n = A397710 (n + 1)

end A397710

/-! ## A397710.P11641252561103182974

`filter[A365869(n+1), A359474(#)]`
-/

namespace A397710.P11641252561103182974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365869 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A397710.P11641252561103182974

namespace A397710

/-- `filter[A365869(n+1), A359474(#)]` -/
def P11641252561103182974.Spec : Prop :=
  ∀ n, P11641252561103182974.a n = A397710 (n + 1)

end A397710

/-! ## A397710.P3706902204169464973

`∩[A060687(n+1), A365869(n+1)]`
-/

namespace A397710.P3706902204169464973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397710.P3706902204169464973

namespace A397710

/-- `∩[A060687(n+1), A365869(n+1)]` -/
def P3706902204169464973.Spec : Prop :=
  ∀ n, (P3706902204169464973.a n : ℤ) = A397710 (n + 1)

end A397710

/-! ## A397710.P948922913249545134

`∩[A381311(n+1), A398264(n+1)]`
-/

namespace A397710.P948922913249545134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381311 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397710.P948922913249545134

namespace A397710

/-- `∩[A381311(n+1), A398264(n+1)]` -/
def P948922913249545134.Spec : Prop :=
  ∀ n, (P948922913249545134.a n : ℤ) = A397710 (n + 1)

end A397710

/-! ## A397710.P11248030943144771147

`∩[A082293(n+1), A365869(n+1)]`
-/

namespace A397710.P11248030943144771147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082293 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397710.P11248030943144771147

namespace A397710

/-- `∩[A082293(n+1), A365869(n+1)]` -/
def P11248030943144771147.Spec : Prop :=
  ∀ n, (P11248030943144771147.a n : ℤ) = A397710 (n + 1)

end A397710

/-! ## A397710.P3110757545383306149

`∩[A082293(n+1), A398264(n+1)]`
-/

namespace A397710.P3110757545383306149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082293 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397710.P3110757545383306149

namespace A397710

/-- `∩[A082293(n+1), A398264(n+1)]` -/
def P3110757545383306149.Spec : Prop :=
  ∀ n, (P3110757545383306149.a n : ℤ) = A397710 (n + 1)

end A397710

/-! ## A397710.P5467769936379683863

`filter[A400433(n+1), A212793(#)]`
-/

namespace A397710.P5467769936379683863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A397710.P5467769936379683863

namespace A397710

/-- `filter[A400433(n+1), A212793(#)]` -/
def P5467769936379683863.Spec : Prop :=
  ∀ n, P5467769936379683863.a n = A397710 (n + 1)

end A397710

/-! ## A397710.P15087262474655769497

`filter[A400433(n+1), A359429(#)]`
-/

namespace A397710.P15087262474655769497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A397710.P15087262474655769497

namespace A397710

/-- `filter[A400433(n+1), A359429(#)]` -/
def P15087262474655769497.Spec : Prop :=
  ∀ n, P15087262474655769497.a n = A397710 (n + 1)

end A397710

/-! ## A397710.P17613035440550246707

`∩[A038109(n+1), A400433(n+1)]`
-/

namespace A397710.P17613035440550246707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038109 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400433 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397710.P17613035440550246707

namespace A397710

/-- `∩[A038109(n+1), A400433(n+1)]` -/
def P17613035440550246707.Spec : Prop :=
  ∀ n, (P17613035440550246707.a n : ℤ) = A397710 (n + 1)

end A397710

/-! ## A397710.P1248968581973467087

`∩[A060687(n+1), A400433(n+1)]`
-/

namespace A397710.P1248968581973467087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400433 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397710.P1248968581973467087

namespace A397710

/-- `∩[A060687(n+1), A400433(n+1)]` -/
def P1248968581973467087.Spec : Prop :=
  ∀ n, (P1248968581973467087.a n : ℤ) = A397710 (n + 1)

end A397710

/-! ## A397710.P1875432462445117058

`∩[A067259(n+1), A400433(n+1)]`
-/

namespace A397710.P1875432462445117058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400433 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397710.P1875432462445117058

namespace A397710

/-- `∩[A067259(n+1), A400433(n+1)]` -/
def P1875432462445117058.Spec : Prop :=
  ∀ n, (P1875432462445117058.a n : ℤ) = A397710 (n + 1)

end A397710

/-! ## A397710.P16271301199127555917

`∩[A342393(n+1), A400433(n+1)]`
-/

namespace A397710.P16271301199127555917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342393 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400433 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397710.P16271301199127555917

namespace A397710

/-- `∩[A342393(n+1), A400433(n+1)]` -/
def P16271301199127555917.Spec : Prop :=
  ∀ n, (P16271301199127555917.a n : ℤ) = A397710 (n + 1)

end A397710

/-! ## A397710.P14252221467181688811

`∩[A375031(n+1), A400433(n+1)]`
-/

namespace A397710.P14252221467181688811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375031 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400433 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397710.P14252221467181688811

namespace A397710

/-- `∩[A375031(n+1), A400433(n+1)]` -/
def P14252221467181688811.Spec : Prop :=
  ∀ n, (P14252221467181688811.a n : ℤ) = A397710 (n + 1)

end A397710

/-! ## A397710.P16304342007590332068

`∩[A365869(n+1), A370076(n+1)]`
-/

namespace A397710.P16304342007590332068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365869 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370076 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397710.P16304342007590332068

namespace A397710

/-- `∩[A365869(n+1), A370076(n+1)]` -/
def P16304342007590332068.Spec : Prop :=
  ∀ n, (P16304342007590332068.a n : ℤ) = A397710 (n + 1)

end A397710

/-!
# A397711: Number of acyclic digraphs (or DAGs) on n labeled nodes in which every node has in-degree at most 2.

The programs for A397711, there is no canonical definition to state claims against.
-/

/-! ## A397711.P1442832148510990887

`A109598(A041737(n))`
-/

namespace A397711.P1442832148510990887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109598 (A041737 n).toNat

end

end A397711.P1442832148510990887

/-!
# A397713: Triangle read by rows: T(n,k) is the number of binary digits in binomial(n,k).

The programs for A397713, the canonical program `A397713.P732737537006810765` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397713 has offset 0).

The definition of A397713 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397713.P732737537006810765

`A070939(A007318(n))`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A397713

/-- `A070939(A007318(n))` -/
def P732737537006810765.Spec : Prop :=
  ∀ n, P732737537006810765.a n = A397713 n

theorem P732737537006810765.correct : P732737537006810765.Spec := by
  intro n
  simp only [A397713]

end A397713

/-! ## A397713.P3064584432461958766

`floor(log2(A028326(n)))`
-/

namespace A397713.P3064584432461958766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A028326 n).toNat

end

end A397713.P3064584432461958766

namespace A397713

/-- `floor(log2(A028326(n)))` -/
def P3064584432461958766.Spec : Prop :=
  ∀ n, (P3064584432461958766.a n : ℤ) = A397713 n

end A397713

/-! ## A397713.P15499217139215477972

`1+floor(log2(A007318(n)))`
-/

namespace A397713.P15499217139215477972
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.log 2 (A007318 n).toNat

end

end A397713.P15499217139215477972

namespace A397713

/-- `1+floor(log2(A007318(n)))` -/
def P15499217139215477972.Spec : Prop :=
  ∀ n, (P15499217139215477972.a n : ℤ) = A397713 n

end A397713

/-! ## A397713.P16103544128678888952

`floor(log2(A124927(n)+1))`
-/

namespace A397713.P16103544128678888952
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A124927 n + 1).toNat

end

end A397713.P16103544128678888952

namespace A397713

/-- `floor(log2(A124927(n)+1))` -/
def P16103544128678888952.Spec : Prop :=
  ∀ n, (P16103544128678888952.a n : ℤ) = A397713 n

end A397713

/-! ## A397713.P6512036247913924082

`floor(log2(A132046(n)+1))`
-/

namespace A397713.P6512036247913924082
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A132046 n + 1).toNat

end

end A397713.P6512036247913924082

namespace A397713

/-- `floor(log2(A132046(n)+1))` -/
def P6512036247913924082.Spec : Prop :=
  ∀ n, (P6512036247913924082.a n : ℤ) = A397713 n

end A397713

/-! ## A397713.P3808276583467712207

`ceil(log2(A014473(n)+2))`
-/

namespace A397713.P3808276583467712207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A014473 n + 2 : ℝ)⌉

end

end A397713.P3808276583467712207

namespace A397713

/-- `ceil(log2(A014473(n)+2))` -/
def P3808276583467712207.Spec : Prop :=
  ∀ n, P3808276583467712207.a n = A397713 n

end A397713

/-! ## A397713.P10755263043901714252

`ceil(log2(abs(A130595(n))+1))`
-/

namespace A397713.P10755263043901714252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (|A130595 n| + 1 : ℝ)⌉

end

end A397713.P10755263043901714252

namespace A397713

/-- `ceil(log2(abs(A130595(n))+1))` -/
def P10755263043901714252.Spec : Prop :=
  ∀ n, P10755263043901714252.a n = A397713 n

end A397713

/-! ## A397713.P6318732568528215216

`ceil(log2(abs(A154926(n+1))+1))`
-/

namespace A397713.P6318732568528215216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (|A154926 (n + 1)| + 1 : ℝ)⌉

end

end A397713.P6318732568528215216

namespace A397713

/-- `ceil(log2(abs(A154926(n+1))+1))` -/
def P6318732568528215216.Spec : Prop :=
  ∀ n, P6318732568528215216.a n = A397713 n

end A397713

/-! ## A397713.P3072436648691327201

`ceil(log2(abs(2-A173740(n))+1))`
-/

namespace A397713.P3072436648691327201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (|2 - A173740 n| + 1 : ℝ)⌉

end

end A397713.P3072436648691327201

namespace A397713

/-- `ceil(log2(abs(2-A173740(n))+1))` -/
def P3072436648691327201.Spec : Prop :=
  ∀ n, P3072436648691327201.a n = A397713 n

end A397713

/-! ## A397713.P12792884375549472999

`floor(log2(ceil(A131108(n)/2)))+1`
-/

namespace A397713.P12792884375549472999
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 ⌈(A131108 n : ℚ) / 2⌉.toNat + 1

end

end A397713.P12792884375549472999

namespace A397713

/-- `floor(log2(ceil(A131108(n)/2)))+1` -/
def P12792884375549472999.Spec : Prop :=
  ∀ n, (P12792884375549472999.a n : ℤ) = A397713 n

end A397713

/-! ## A397713.P17882367904374836264

`A070939(C(row(n), col(n)))`
-/

namespace A397713.P17882367904374836264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n))

end

end A397713.P17882367904374836264

namespace A397713

/-- `A070939(C(row(n), col(n)))` -/
def P17882367904374836264.Spec : Prop :=
  ∀ n, P17882367904374836264.a n = A397713 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17882367904374836264.correct : P17882367904374836264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397713] [A397713.P17882367904374836264.a, A397713.P732737537006810765.a] [A007318, A007318.P11755526479805562006.a, A070939, A070939.P14677302147902843740.a]

end A397713

/-! ## A397713.P9048823079855812821

`A029837(C(row(n), col(n))+1)`
-/

namespace A397713.P9048823079855812821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) + 1)

end

end A397713.P9048823079855812821

namespace A397713

/-- `A029837(C(row(n), col(n))+1)` -/
def P9048823079855812821.Spec : Prop :=
  ∀ n, P9048823079855812821.a n = A397713 n

end A397713

/-! ## A397713.P7086301021738352035

`A000523(A028326(n))`
-/

namespace A397713.P7086301021738352035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A028326 n).toNat

end

end A397713.P7086301021738352035

namespace A397713

/-- `A000523(A028326(n))` -/
def P7086301021738352035.Spec : Prop :=
  ∀ n, P7086301021738352035.a n = A397713 n

end A397713

/-! ## A397713.P9959297305166146306

`A238845(A124927(n))`
-/

namespace A397713.P9959297305166146306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238845 (A124927 n).toNat

end

end A397713.P9959297305166146306

namespace A397713

/-- `A238845(A124927(n))` -/
def P9959297305166146306.Spec : Prop :=
  ∀ n, P9959297305166146306.a n = A397713 n

end A397713

/-! ## A397713.P9122501266487873452

`A119387(2*A007318(n))`
-/

namespace A397713.P9122501266487873452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119387 (2 * A007318 n).toNat

end

end A397713.P9122501266487873452

namespace A397713

/-- `A119387(2*A007318(n))` -/
def P9122501266487873452.Spec : Prop :=
  ∀ n, P9122501266487873452.a n = A397713 n

end A397713

/-! ## A397713.P3568510554056630634

`A340251(A131112(n))`
-/

namespace A397713.P3568510554056630634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340251 (A131112 n).toNat

end

end A397713.P3568510554056630634

namespace A397713

/-- `A340251(A131112(n))` -/
def P3568510554056630634.Spec : Prop :=
  ∀ n, P3568510554056630634.a n = A397713 n

end A397713

/-!
# A397715: Self-convolution of hyperfactorials (A002109).

The programs for A397715, the canonical program `A397715.P8063238104841521262` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397715 has offset 0).

The definition of A397715 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397715.P8063238104841521262

`∑{#}[n, A002109(#)*A002109(n-#)]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A397715

/-- `∑{#}[n, A002109(#)*A002109(n-#)]` -/
def P8063238104841521262.Spec : Prop :=
  ∀ n, P8063238104841521262.a n = A397715 n

theorem P8063238104841521262.correct : P8063238104841521262.Spec := by
  intro n
  simp only [A397715]

end A397715

/-! ## A397715.P5975815092129806823

`A002109(n)+A397716(n)+A002109(n)`
-/

namespace A397715.P5975815092129806823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002109 n + (A397716 n + A002109 n)

end

end A397715.P5975815092129806823

namespace A397715

/-- `A002109(n)+A397716(n)+A002109(n)` -/
def P5975815092129806823.Spec : Prop :=
  ∀ n, P5975815092129806823.a n = A397715 n

/-- Found by the tactic `unfold_references`. -/
theorem P5975815092129806823.correct : P5975815092129806823.Spec := by
  intro n
  simp only [A397715, Nat.add_sub_cancel, A397715.P5975815092129806823.a, A397715.P8063238104841521262.f1, A397715.P8063238104841521262.a, A002109, A002109.P17544473173197383261.a, A397716, A397716.P910235112666114565.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A397715

/-!
# A397716: a(n) = A397715(n) - 2*A002109(n).

The programs for A397716, the canonical program `A397716.P910235112666114565` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397716 has offset 0).

The definition of A397716 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397716.P910235112666114565

`A397715(n)-2*A002109(n)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A397716

/-- `A397715(n)-2*A002109(n)` -/
def P910235112666114565.Spec : Prop :=
  ∀ n, P910235112666114565.a n = A397716 n

theorem P910235112666114565.correct : P910235112666114565.Spec := by
  intro n
  simp only [A397716]

end A397716

/-!
# A397717: Convolution of hyperfactorials and superfactorials.

The programs for A397717, the canonical program `A397717.P3044417372378662278` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397717 has offset 0).

The definition of A397717 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397717.P3044417372378662278

`∑{#}[n, A002109(#)*A000178(n-#)]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A397717

/-- `∑{#}[n, A002109(#)*A000178(n-#)]` -/
def P3044417372378662278.Spec : Prop :=
  ∀ n, P3044417372378662278.a n = A397717 n

theorem P3044417372378662278.correct : P3044417372378662278.Spec := by
  intro n
  simp only [A397717]

end A397717

/-!
# A397718: Self-convolution of superfactorials (A000178).

The programs for A397718, the canonical program `A397718.P14206182388537485238` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397718 has offset 0).

The definition of A397718 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397718.P14206182388537485238

`∑{#}[n, A000178(#)*A000178(n-#)]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A397718

/-- `∑{#}[n, A000178(#)*A000178(n-#)]` -/
def P14206182388537485238.Spec : Prop :=
  ∀ n, P14206182388537485238.a n = A397718 n

theorem P14206182388537485238.correct : P14206182388537485238.Spec := by
  intro n
  simp only [A397718]

end A397718

/-!
# A397726: a(0) = 0; for k = 0, 1, ..., append a(k) + r^2 and a(k) + s^2 with 0 < r < s as small as possible so as to avoid duplicates.

The programs for A397726, there is no canonical definition to state claims against.
-/

/-! ## A397726.P15088870921223943565

`fo[A397727(n)]`
-/

namespace A397726.P15088870921223943565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397727 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A397726.P15088870921223943565

/-!
# A397727: Inverse permutation to A397726.

The programs for A397727, there is no canonical definition to state claims against.
-/

/-! ## A397727.P14835066770982910807

`fo[A397726(n)]`
-/

namespace A397727.P14835066770982910807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397726 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A397727.P14835066770982910807

/-!
# A397728: a(0) = 0, a(1) = 1; for k = 0, 1, ..., append a(k) + p and a(k) + q with 0 < p < q two prime numbers as small as possible so as to avoid duplicates.

The programs for A397728, there is no canonical definition to state claims against.
-/

/-! ## A397728.P12251987877515915448

`fo[A397729(n)]`
-/

namespace A397728.P12251987877515915448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397729 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A397728.P12251987877515915448

/-!
# A397729: Inverse permutation to A397728.

The programs for A397729, there is no canonical definition to state claims against.
-/

/-! ## A397729.P3654004653466958803

`fo[A397728(n)]`
-/

namespace A397729.P3654004653466958803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397728 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A397729.P3654004653466958803

/-! ## A397729.P17187851817978727060

`A062537(A333931(n+1))`
-/

namespace A397729.P17187851817978727060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062537 (A333931 (n + 1)).toNat

end

end A397729.P17187851817978727060

/-!
# A397730: a(n) is the number of distinct triples of triangles chosen from n^2 unit triangles of a triangular grid up to rotation such that no two triangles share common side.

The programs for A397730, there is no canonical definition to state claims against.
-/

/-! ## A397730.P16551912509218588728

`A026741(A002275(n)+A001951(n))`
-/

namespace A397730.P16551912509218588728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A002275 n + A001951 n).toNat

end

end A397730.P16551912509218588728

/-!
# A397731: a(n) is the number of distinct triples of triangles chosen from n^2 unit triangles of a triangular grid up to rotation and reflection such that no two triangles share a common side.

The programs for A397731, the canonical program `A397731.P7457786100204349227` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397731 has offset 1).

The definition of A397731 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397731.P7457786100204349227

`ogf((x+6x^2+32x^3+75x^4+78x^5+49x^6+4x^7-3x^8-3x^9+x^10)/(1-4x+4x^2+3x^3-6x^4+6x^7-3x^8-4x^9+4x^10-x^11))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397731

/-- `ogf((x+6x^2+32x^3+75x^4+78x^5+49x^6+4x^7-3x^8-3x^9+x^10)/(1-4x+4x^2+3x^3-6x^4+6x^7-3x^8-4x^9+4x^10-x^11))` -/
def P7457786100204349227.Spec : Prop :=
  ∀ n, P7457786100204349227.a n = A397731 (n + 1)

theorem P7457786100204349227.correct : P7457786100204349227.Spec := by
  intro n
  simp only [A397731, Nat.add_sub_cancel]

end A397731

/-!
# A397732: a(n) is the number of distinct triples of triangles chosen from n^2 unit triangles of a triangular grid up to rotation such that no two triangles share a common point.

The programs for A397732, there is no canonical definition to state claims against.
-/

/-! ## A397732.P15832910783593622349

`ogf((2x^2+18x^3+78x^4+56x^5+6x^6-42x^7-10x^8+12x^9)/(1-6x+15x^2-21x^3+21x^4-21x^5+21x^6-15x^7+6x^8-x^9))`
-/

namespace A397732.P15832910783593622349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 18, 78, 56, 6, -42, -10, 12] [1, -6, 15, -21, 21, -21, 21, -15, 6, -1] n

end

end A397732.P15832910783593622349

/-!
# A397733: a(n) = Sum_{k=1..n} gcd(k^5,n).

The programs for A397733, the canonical program `A397733.P809762997915975337` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397733 has offset 1).

The definition of A397733 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd((#+1)^5, n+1)]` (program `A397733.P809762997915975337`, by `A397733.P809762997915975337.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A397733.P809762997915975337

`∑{#}[n, gcd((#+1)^5, n+1)]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397733

/-- `∑{#}[n, gcd((#+1)^5, n+1)]` -/
def P809762997915975337.Spec : Prop :=
  ∀ n, (P809762997915975337.a n : ℤ) = A397733 (n + 1)

theorem P809762997915975337.correct : P809762997915975337.Spec := by
  intro n
  simp only [A397733, Nat.add_sub_cancel]

end A397733

/-!
# A397736: a(n) is the number of Motzkin paths of length n in which level steps on even levels come in 2 colors.

The programs for A397736, the canonical program `A397736.P9033363532700325613` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397736 has offset 0).

The definition of A397736 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 187 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397736.P9033363532700325613

`∑{#}[n, C(n, #)*A090344(#)]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A397736

/-- `∑{#}[n, C(n, #)*A090344(#)]` -/
def P9033363532700325613.Spec : Prop :=
  ∀ n, P9033363532700325613.a n = A397736 n

theorem P9033363532700325613.correct : P9033363532700325613.Spec := by
  intro n
  simp only [A397736]

end A397736

/-! ## A397736.P7968041851908845028

`A059027(A037442(n+1))`
-/

namespace A397736.P7968041851908845028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059027 (A037442 (n + 1)).toNat

end

end A397736.P7968041851908845028

namespace A397736

/-- `A059027(A037442(n+1))` -/
def P7968041851908845028.Spec : Prop :=
  ∀ n, P7968041851908845028.a n = A397736 n

end A397736

/-! ## A397736.P9194793548803996680

`A100196(A301578(n+1))`
-/

namespace A397736.P9194793548803996680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A301578 (n + 1)).toNat

end

end A397736.P9194793548803996680

namespace A397736

/-- `A100196(A301578(n+1))` -/
def P9194793548803996680.Spec : Prop :=
  ∀ n, P9194793548803996680.a n = A397736 n

end A397736

/-!
# A397739: Squarefree composite numbers k whose second smallest distinct prime factor is smaller than the square of the least prime factor.

The programs for A397739, the canonical program `A397739.P2938001874219434296` is in `Seq.B008.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397739 has offset 1).

The definition of A397739 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5395 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397739.P2938001874219434296

`record[A007947(A397805(n+1))]`

The canonical program, it is in `Seq.B008.C001`.
-/

namespace A397739

/-- `record[A007947(A397805(n+1))]` -/
def P2938001874219434296.Spec : Prop :=
  ∀ n, P2938001874219434296.a n = A397739 (n + 1)

theorem P2938001874219434296.correct : P2938001874219434296.Spec := by
  intro n
  simp only [A397739, Nat.add_sub_cancel]

end A397739

/-! ## A397739.P5302892751474235243

`filter[A397805(1+n), A008966(#)]`
-/

namespace A397739.P5302892751474235243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A397739.P5302892751474235243

namespace A397739

/-- `filter[A397805(1+n), A008966(#)]` -/
def P5302892751474235243.Spec : Prop :=
  ∀ n, P5302892751474235243.a n = A397739 (n + 1)

end A397739

/-! ## A397739.P2398835405822777170

`filter[A397805(1+n), A354819(#)]`
-/

namespace A397739.P2398835405822777170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A397739.P2398835405822777170

namespace A397739

/-- `filter[A397805(1+n), A354819(#)]` -/
def P2398835405822777170.Spec : Prop :=
  ∀ n, P2398835405822777170.a n = A397739 (n + 1)

end A397739

/-! ## A397739.P15970046237824455644

`∩[A005117(n+1), A397805(n+1)]`
-/

namespace A397739.P15970046237824455644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397739.P15970046237824455644

namespace A397739

/-- `∩[A005117(n+1), A397805(n+1)]` -/
def P15970046237824455644.Spec : Prop :=
  ∀ n, (P15970046237824455644.a n : ℤ) = A397739 (n + 1)

end A397739

/-! ## A397739.P16440614788756501098

`∩[A000469(n+1), A397805(n+1)]`
-/

namespace A397739.P16440614788756501098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000469 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397739.P16440614788756501098

namespace A397739

/-- `∩[A000469(n+1), A397805(n+1)]` -/
def P16440614788756501098.Spec : Prop :=
  ∀ n, (P16440614788756501098.a n : ℤ) = A397739 (n + 1)

end A397739

/-! ## A397739.P5082387178916597535

`∩[A120944(n+1), A397805(n+1)]`
-/

namespace A397739.P5082387178916597535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120944 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397739.P5082387178916597535

namespace A397739

/-- `∩[A120944(n+1), A397805(n+1)]` -/
def P5082387178916597535.Spec : Prop :=
  ∀ n, (P5082387178916597535.a n : ℤ) = A397739 (n + 1)

end A397739

/-! ## A397739.P1714358994688333883

`∩[A388427(n+1), A397805(n+1)]`
-/

namespace A397739.P1714358994688333883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397739.P1714358994688333883

namespace A397739

/-- `∩[A388427(n+1), A397805(n+1)]` -/
def P1714358994688333883.Spec : Prop :=
  ∀ n, (P1714358994688333883.a n : ℤ) = A397739 (n + 1)

end A397739

/-! ## A397739.P10091329970717204506

`∩[A087249(n+1), A397805(n+1)]`
-/

namespace A397739.P10091329970717204506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087249 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397739.P10091329970717204506

namespace A397739

/-- `∩[A087249(n+1), A397805(n+1)]` -/
def P10091329970717204506.Spec : Prop :=
  ∀ n, (P10091329970717204506.a n : ℤ) = A397739 (n + 1)

end A397739

/-! ## A397739.P12022343661280590902

`∩[A144338(n+1), A397805(n+1)]`
-/

namespace A397739.P12022343661280590902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397739.P12022343661280590902

namespace A397739

/-- `∩[A144338(n+1), A397805(n+1)]` -/
def P12022343661280590902.Spec : Prop :=
  ∀ n, (P12022343661280590902.a n : ℤ) = A397739 (n + 1)

end A397739

/-! ## A397739.P4948762461395059579

`∩[A167207(n+1), A397805(n+1)]`
-/

namespace A397739.P4948762461395059579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167207 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397739.P4948762461395059579

namespace A397739

/-- `∩[A167207(n+1), A397805(n+1)]` -/
def P4948762461395059579.Spec : Prop :=
  ∀ n, (P4948762461395059579.a n : ℤ) = A397739 (n + 1)

end A397739

/-! ## A397739.P13088466072350785866

`∩[A303554(n+1), A397805(n+1)]`
-/

namespace A397739.P13088466072350785866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303554 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397739.P13088466072350785866

namespace A397739

/-- `∩[A303554(n+1), A397805(n+1)]` -/
def P13088466072350785866.Spec : Prop :=
  ∀ n, (P13088466072350785866.a n : ℤ) = A397739 (n + 1)

end A397739

/-! ## A397739.P13551189683959989012

`∩[A285100(n+1), A397805(n+1)]`
-/

namespace A397739.P13551189683959989012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397739.P13551189683959989012

namespace A397739

/-- `∩[A285100(n+1), A397805(n+1)]` -/
def P13551189683959989012.Spec : Prop :=
  ∀ n, (P13551189683959989012.a n : ℤ) = A397739 (n + 1)

end A397739

/-! ## A397739.P15338940478708400889

`filter[A397805(n+1), A008479(#)]`
-/

namespace A397739.P15338940478708400889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397805 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008479 (f1 j).toNat = 1) n)

end

end A397739.P15338940478708400889

namespace A397739

/-- `filter[A397805(n+1), A008479(#)]` -/
def P15338940478708400889.Spec : Prop :=
  ∀ n, P15338940478708400889.a n = A397739 (n + 1)

end A397739

/-! ## A397739.P4744788381748550771

`A395978(∑[n]+1)`
-/

namespace A397739.P4744788381748550771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395978 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A397739.P4744788381748550771

namespace A397739

/-- `A395978(∑[n]+1)` -/
def P4744788381748550771.Spec : Prop :=
  ∀ n, P4744788381748550771.a n = A397739 (n + 1)

end A397739

/-!
# A397740: Partial sums of A400000.

The programs for A397740, there is no canonical definition to state claims against.
-/

/-! ## A397740.P1288145361327387161

`∑[A400000(1+n)]`
-/

namespace A397740.P1288145361327387161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400000 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397740.P1288145361327387161

/-! ## A397740.P1478893524354230288

`∑[n-A400110(1+n)]`
-/

namespace A397740.P1478893524354230288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A400110 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397740.P1478893524354230288

/-! ## A397740.P1556145801717442442

`A400000(n+1)+a(n-1)` with `a(0)=0`
-/

namespace A397740.P1556145801717442442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A400000 (n + 1) + a (n - 1)

end

end A397740.P1556145801717442442

/-! ## A397740.P7425298903356592412

`∑[A401750(∑[n+1])]`
-/

namespace A397740.P7425298903356592412
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401750 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397740.P7425298903356592412

/-!
# A397741: a(n) is the number of distinct values in the addition triangle with base (a(0), ..., a(n-1)).

The programs for A397741, there is no canonical definition to state claims against.
-/

/-! ## A397741.P4562253240593989323

`A124754(A394632(n))+A000982(n)`
-/

namespace A397741.P4562253240593989323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124754 (A394632 n).toNat + A000982 n

end

end A397741.P4562253240593989323

/-! ## A397741.P18011590591584292783

`∑[A000120(Δ[A181315(n)])]`
-/

namespace A397741.P18011590591584292783
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181315 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397741.P18011590591584292783

/-! ## A397741.P1019974785250356864

`∑[A000120(Δ[A181734(n)])]`
-/

namespace A397741.P1019974785250356864
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181734 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397741.P1019974785250356864

/-! ## A397741.P12824446966679642790

`∑[n]-A044933(A000984(n))`
-/

namespace A397741.P12824446966679642790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A044933 (A000984 n).toNat

end

end A397741.P12824446966679642790

/-! ## A397741.P6672863218593360886

`floor(A325362(A003022(n+2))/3)`
-/

namespace A397741.P6672863218593360886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A325362 (A003022 (n + 2)).toNat : ℚ) / 3⌋

end

end A397741.P6672863218593360886

/-!
# A397742: Numbers k such that A008479(k) = 3.

The programs for A397742, there is no canonical definition to state claims against.
-/

/-! ## A397742.P1605270930515673999

`∪[A399125(n+1), A399127(n+1)]`
-/

namespace A397742.P1605270930515673999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399125 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399127 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A397742.P1605270930515673999

/-! ## A397742.P8705641973610831677

`eq[3, A355432(n+1)+A005361(n+1)]+1`
-/

namespace A397742.P8705641973610831677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355432 (n + 1) + A005361 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A397742.P8705641973610831677

/-! ## A397742.P10006597387590457691

`eq[3, A008479(n+1)]+1`
-/

namespace A397742.P10006597387590457691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008479 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A397742.P10006597387590457691

/-! ## A397742.P5402312277406231027

`eq[3, A008479(A028310(n))]`
-/

namespace A397742.P5402312277406231027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008479 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A397742.P5402312277406231027

/-! ## A397742.P9632363642157420104

`eq[3, A008479(A000038(n)+n)]`
-/

namespace A397742.P9632363642157420104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008479 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A397742.P9632363642157420104

/-! ## A397742.P11911237943303445647

`eq[3, A005361(n+1)+A183093(n+1)-A372720(n+1)]+1`
-/

namespace A397742.P11911237943303445647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (n + 1) + (A183093 (n + 1) - A372720 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A397742.P11911237943303445647

/-! ## A397742.P15115592318634856411

`eq[3, A008479(A233583(n+1))]`
-/

namespace A397742.P15115592318634856411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008479 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A397742.P15115592318634856411

/-!
# A397743: Number of assembly trees for the n-sunlet graph.

The programs for A397743, there is no canonical definition to state claims against.
-/

/-! ## A397743.P10714355813084104723

`A062980(n)/gcd(A121356(n+1), 2)*(n+1)`
-/

namespace A397743.P10714355813084104723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062980 n : ℚ) / (Int.gcd (A121356 (n + 1)) 2 : ℚ) * (n + 1 : ℚ)

end

end A397743.P10714355813084104723

/-!
# A397745: Number of assembly trees for the n-ladder graph.

The programs for A397745, there is no canonical definition to state claims against.
-/

/-! ## A397745.P562689917043526962

`A397746(∑[n+2])`
-/

namespace A397745.P562689917043526962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397746 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A397745.P562689917043526962

/-!
# A397749: Number of minimum independent dominating sets in the n X n grid graph.

The programs for A397749, there is no canonical definition to state claims against.
-/

/-! ## A397749.P16742505986599425781

`A397748((n+1)²+n²)`
-/

namespace A397749.P16742505986599425781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397748 ((n + 1) ^ 2 + n ^ 2)

end

end A397749.P16742505986599425781

/-!
# A397750: Number of minimum independent dominating sets in the n-path graph.

The programs for A397750, the canonical program `A397750.P11650886659018461077` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397750 has offset 0).

The definition of A397750 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397750.P2549723199384017353

`ogf((1+x+2x^2-2x^3-3x^5+x^6+x^8)/(1-3x^3+3x^6-x^9))`
-/

namespace A397750.P2549723199384017353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, -2, 0, -3, 1, 0, 1] [1, 0, 0, -3, 0, 0, 3, 0, 0, -1] n

end

end A397750.P2549723199384017353

namespace A397750

/-- `ogf((1+x+2x^2-2x^3-3x^5+x^6+x^8)/(1-3x^3+3x^6-x^9))` -/
def P2549723199384017353.Spec : Prop :=
  ∀ n, P2549723199384017353.a n = A397750 n

/-- Found by the tactic `generating_function`. -/
theorem P2549723199384017353.correct : P2549723199384017353.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397750, Nat.add_sub_cancel, A397750.P2549723199384017353.a, A397750.P11650886659018461077.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397750

/-! ## A397750.P11650886659018461077

`3*a(n-3)-3*a(n-6)+a(n-9)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1, a(4)=3, a(5)=3, a(6)=1, a(7)=6, a(8)=4`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397750

/-- `3*a(n-3)-3*a(n-6)+a(n-9)` -/
def P11650886659018461077.Spec : Prop :=
  ∀ n, P11650886659018461077.a n = A397750 n

theorem P11650886659018461077.correct : P11650886659018461077.Spec := by
  intro n
  simp only [A397750]

end A397750

/-! ## A397750.P9047555679046043435

`C(A086161(n+1), A010872(2*n+3))`
-/

namespace A397750.P9047555679046043435
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A086161 (n + 1)).toNat (A010872 (2 * n + 3)).toNat

end

end A397750.P9047555679046043435

namespace A397750

/-- `C(A086161(n+1), A010872(2*n+3))` -/
def P9047555679046043435.Spec : Prop :=
  ∀ n, (P9047555679046043435.a n : ℤ) = A397750 n

end A397750

/-! ## A397750.P7078347621781483133

`A007318(eq[1, A068914(n+1)])`
-/

namespace A397750.P7078347621781483133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068914 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A397750.P7078347621781483133

namespace A397750

/-- `A007318(eq[1, A068914(n+1)])` -/
def P7078347621781483133.Spec : Prop :=
  ∀ n, P7078347621781483133.a n = A397750 n

end A397750

/-! ## A397750.P11073953417775318333

`A109449(lt[A109449(n), A109449(n+3)])`
-/

namespace A397750.P11073953417775318333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109449 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109449 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109449 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A397750.P11073953417775318333

namespace A397750

/-- `A109449(lt[A109449(n), A109449(n+3)])` -/
def P11073953417775318333.Spec : Prop :=
  ∀ n, P11073953417775318333.a n = A397750 n

end A397750

/-! ## A397750.P4222685367712326363

`A030528(A251599(n+2))`
-/

namespace A397750.P4222685367712326363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030528 (A251599 (n + 2)).toNat

end

end A397750.P4222685367712326363

namespace A397750

/-- `A030528(A251599(n+2))` -/
def P4222685367712326363.Spec : Prop :=
  ∀ n, P4222685367712326363.a n = A397750 n

end A397750

/-!
# A397751: Number of minimum independent dominating sets in the n-cycle graph.

The programs for A397751, the canonical program `A397751.P13062730902191877539` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397751 has offset 0).

The definition of A397751 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397751.P4722217998708174924

`ogf((3+2x^2-6x^3+2x^4-x^5+3x^6+x^7-x^8)/(1-3x^3+3x^6-x^9))`
-/

namespace A397751.P4722217998708174924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, 2, -6, 2, -1, 3, 1, -1] [1, 0, 0, -3, 0, 0, 3, 0, 0, -1] n

end

end A397751.P4722217998708174924

namespace A397751

/-- `ogf((3+2x^2-6x^3+2x^4-x^5+3x^6+x^7-x^8)/(1-3x^3+3x^6-x^9))` -/
def P4722217998708174924.Spec : Prop :=
  ∀ n, P4722217998708174924.a n = A397751 n

/-- Found by the tactic `generating_function`. -/
theorem P4722217998708174924.correct : P4722217998708174924.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397751, Nat.add_sub_cancel, A397751.P4722217998708174924.a, A397751.P13062730902191877539.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397751

/-! ## A397751.P13062730902191877539

`3*a(n-3)-3*a(n-6)+a(n-9)` with `a(0)=3, a(1)=0, a(2)=2, a(3)=3, a(4)=2, a(5)=5, a(6)=3, a(7)=7, a(8)=8`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397751

/-- `3*a(n-3)-3*a(n-6)+a(n-9)` -/
def P13062730902191877539.Spec : Prop :=
  ∀ n, P13062730902191877539.a n = A397751 n

theorem P13062730902191877539.correct : P13062730902191877539.Spec := by
  intro n
  simp only [A397751]

end A397751

/-!
# A397752: Number of unlabeled bridgeless polygonal snake graphs with n vertices.

The programs for A397752, the canonical program `A397752.P6709378289792760726` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397752 has offset 1).

The definition of A397752 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397752.P6709378289792760726

`ogf((x^2-2x^4-2x^5-2x^6+x^7+2x^8+2x^9+2x^10-x^12)/(1-x-3x^2+x^3+x^4+2x^5+3x^6-x^8-x^9-2x^10+x^12))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397752

/-- `ogf((x^2-2x^4-2x^5-2x^6+x^7+2x^8+2x^9+2x^10-x^12)/(1-x-3x^2+x^3+x^4+2x^5+3x^6-x^8-x^9-2x^10+x^12))` -/
def P6709378289792760726.Spec : Prop :=
  ∀ n, P6709378289792760726.a n = A397752 (n + 1)

theorem P6709378289792760726.correct : P6709378289792760726.Spec := by
  intro n
  simp only [A397752, Nat.add_sub_cancel]

end A397752

/-! ## A397752.P10531709509179427418

`A084359(A148029(n))`
-/

namespace A397752.P10531709509179427418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084359 (A148029 n).toNat

end

end A397752.P10531709509179427418

namespace A397752

/-- `A084359(A148029(n))` -/
def P10531709509179427418.Spec : Prop :=
  ∀ n, P10531709509179427418.a n = A397752 (n + 1)

end A397752

/-! ## A397752.P17807925675073020809

`A002265(A320797(n)+A005117(n+1))`
-/

namespace A397752.P17807925675073020809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A320797 n + A005117 (n + 1)).toNat

end

end A397752.P17807925675073020809

namespace A397752

/-- `A002265(A320797(n)+A005117(n+1))` -/
def P17807925675073020809.Spec : Prop :=
  ∀ n, P17807925675073020809.a n = A397752 (n + 1)

end A397752

/-!
# A397753: Number of decimal places which are known after using n terms of A391217 and treating them as the coefficients of a continued fraction.

The programs for A397753, there is no canonical definition to state claims against.
-/

/-! ## A397753.P2251495759909419811

`∑[A060953(A320655(2*(n+2))+A028896(n))]`
-/

namespace A397753.P2251495759909419811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060953 (A320655 (2 * (n + 2)) + A028896 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397753.P2251495759909419811

/-! ## A397753.P2034650218488896477

`floor(A005117(comp[A351831(3*n+1)])/3)`
-/

namespace A397753.P2034650218488896477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351831 (3 * n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005117 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) : ℚ) / 3⌋

end

end A397753.P2034650218488896477

/-!
# A397754: Numbers that don't contain digit 0 but have a divisor that does.

The programs for A397754, the canonical program `A397754.P18151342160138794166` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397754 has offset 1).

The definition of A397754 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3190 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397754.P18151342160138794166

`∩[A209932(n+1), A259315(n+1)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A397754

/-- `∩[A209932(n+1), A259315(n+1)]` -/
def P18151342160138794166.Spec : Prop :=
  ∀ n, (P18151342160138794166.a n : ℤ) = A397754 (n + 1)

theorem P18151342160138794166.correct : P18151342160138794166.Spec := by
  intro n
  simp only [A397754, Nat.add_sub_cancel]

end A397754

/-! ## A397754.P13527867497568515655

`filter[A209932(1+n), A168046(#)]`
-/

namespace A397754.P13527867497568515655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209932 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A397754.P13527867497568515655

namespace A397754

/-- `filter[A209932(1+n), A168046(#)]` -/
def P13527867497568515655.Spec : Prop :=
  ∀ n, P13527867497568515655.a n = A397754 (n + 1)

end A397754

/-!
# A397756: Numbers i and j both with m digits such that i*j = 10^m*R(i) + j, where R(x) is the digit reversal of x; j may end in 0.

The programs for A397756, there is no canonical definition to state claims against.
-/

/-! ## A397756.P18167527800724007802

`A104393(A008932(n)-A107500(n))`
-/

namespace A397756.P18167527800724007802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104393 (A008932 n - A107500 n).toNat

end

end A397756.P18167527800724007802

/-!
# A397757: Maximum length of a snake polyomino in a 6 X n rectangle.

The programs for A397757, the canonical program `A397757.P7073493250673476325` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397757 has offset 1).

The definition of A397757 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397757.P7073493250673476325

`a(n-4)+15` with `a(0)=6, a(1)=9, a(2)=14, a(3)=17, a(4)=21, a(5)=24, a(6)=29, a(7)=32, a(8)=36, a(9)=40`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397757

/-- `a(n-4)+15` -/
def P7073493250673476325.Spec : Prop :=
  ∀ n, (P7073493250673476325.a n : ℤ) = A397757 (n + 1)

theorem P7073493250673476325.correct : P7073493250673476325.Spec := by
  intro n
  simp only [A397757, Nat.add_sub_cancel]

end A397757

/-! ## A397757.P7379891921052895330

`ogf((6+3x+5x^2+3x^3-2x^4+x^9-x^10)/(1-x-x^4+x^5))`
-/

namespace A397757.P7379891921052895330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 3, 5, 3, -2, 0, 0, 0, 0, 1, -1] [1, -1, 0, 0, -1, 1] n

end

end A397757.P7379891921052895330

namespace A397757

/-- `ogf((6+3x+5x^2+3x^3-2x^4+x^9-x^10)/(1-x-x^4+x^5))` -/
def P7379891921052895330.Spec : Prop :=
  ∀ n, P7379891921052895330.a n = A397757 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7379891921052895330.correct : P7379891921052895330.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397757, Nat.add_sub_cancel, A397757.P7379891921052895330.a, A397757.P7073493250673476325.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 11 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 11) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 11 - 4 = m + 7 by omega, show m + 7 < m + 11 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 11) _ _ (by simp)]
        simp only [show m + 11 - 4 = m + 7 by omega, show m + 7 < m + 11 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397757

/-! ## A397757.P7021181561595515120

`A360917(eq[6, col(n)+1]+1)`
-/

namespace A397757.P7021181561595515120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360917 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A397757.P7021181561595515120

namespace A397757

/-- `A360917(eq[6, col(n)+1]+1)` -/
def P7021181561595515120.Spec : Prop :=
  ∀ n, P7021181561595515120.a n = A397757 (n + 1)

end A397757

/-! ## A397757.P13530422384046527772

`A112318(A246299(n+2))`
-/

namespace A397757.P13530422384046527772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112318 (A246299 (n + 2)).toNat

end

end A397757.P13530422384046527772

namespace A397757

/-- `A112318(A246299(n+2))` -/
def P13530422384046527772.Spec : Prop :=
  ∀ n, P13530422384046527772.a n = A397757 (n + 1)

end A397757

/-! ## A397757.P13146021160317645828

`A029903(A047408(n+2))`
-/

namespace A397757.P13146021160317645828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029903 (A047408 (n + 2)).toNat

end

end A397757.P13146021160317645828

namespace A397757

/-- `A029903(A047408(n+2))` -/
def P13146021160317645828.Spec : Prop :=
  ∀ n, P13146021160317645828.a n = A397757 (n + 1)

end A397757

/-!
# A397768: a(n) = sum of powers of 2 where the exponents are the digits of n.

The programs for A397768, the canonical program `A397768.P10342280064419444199` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397768 has offset 0).

The definition of A397768 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397768.P10342280064419444199

`∑{digits}[n, 2^#]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397768

/-- `∑{digits}[n, 2^#]` -/
def P10342280064419444199.Spec : Prop :=
  ∀ n, (P10342280064419444199.a n : ℤ) = A397768 n

theorem P10342280064419444199.correct : P10342280064419444199.Spec := by
  intro n
  simp only [A397768]

end A397768

/-! ## A397768.P5125438563859784646

`∑{digits}[n, A011782(#+2)]/2`
-/

namespace A397768.P5125438563859784646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A011782 (x + 2)).sum : ℤ) : ℚ) / 2

end

end A397768.P5125438563859784646

namespace A397768

/-- `∑{digits}[n, A011782(#+2)]/2` -/
def P5125438563859784646.Spec : Prop :=
  ∀ n, P5125438563859784646.a n = (A397768 n : ℚ)

end A397768

/-! ## A397768.P3276979016091620160

`A048675(A359802(n))`
-/

namespace A397768.P3276979016091620160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048675 (A359802 n).toNat

end

end A397768.P3276979016091620160

namespace A397768

/-- `A048675(A359802(n))` -/
def P3276979016091620160.Spec : Prop :=
  ∀ n, P3276979016091620160.a n = A397768 n

end A397768

/-! ## A397768.P5048737248392550108

`A086066(n)%A217116(n)*A054055(A139337(n))`
-/

namespace A397768.P5048737248392550108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086066 n) (A217116 n) * A054055 (A139337 n).toNat

end

end A397768.P5048737248392550108

namespace A397768

/-- `A086066(n)%A217116(n)*A054055(A139337(n))` -/
def P5048737248392550108.Spec : Prop :=
  ∀ n, P5048737248392550108.a n = A397768 n

end A397768

/-! ## A397768.P10840430973581174508

`A162439(A101440(n))`
-/

namespace A397768.P10840430973581174508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162439 (A101440 n).toNat

end

end A397768.P10840430973581174508

namespace A397768

/-- `A162439(A101440(n))` -/
def P10840430973581174508.Spec : Prop :=
  ∀ n, P10840430973581174508.a n = A397768 n

end A397768

/-!
# A397770: Number of n-digit Zuckerman numbers.

The programs for A397770, there is no canonical definition to state claims against.
-/

/-! ## A397770.P7703348825235211442

`Δ[eq[1, A360075(n+1)]]`
-/

namespace A397770.P7703348825235211442
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360075 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A397770.P7703348825235211442

/-! ## A397770.P10890961370134193636

`Δ[eq[A007602(n+1), A288069(n+1)]]`
-/

namespace A397770.P10890961370134193636
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007602 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288069 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A397770.P10890961370134193636

/-!
# A397771: Number of homeomorphism classes of stable curves in the closure of the hyperelliptic locus of the moduli space of stable curves of genus g.

The programs for A397771, there is no canonical definition to state claims against.
-/

/-! ## A397771.P4674788019103405914

`A007827(2*(n+1))%∑[A002884(n)]`
-/

namespace A397771.P4674788019103405914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002884 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007827 (2 * (n + 1))) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A397771.P4674788019103405914

/-! ## A397771.P2771073106827741830

`A007827(A020725(2*n+1))%A060468(n)`
-/

namespace A397771.P2771073106827741830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007827 (A020725 (2 * n + 1)).toNat) (A060468 n)

end

end A397771.P2771073106827741830

/-! ## A397771.P1214811071812461165

`A007827(2*(n+1))*A210098(A105518(n+4))`
-/

namespace A397771.P1214811071812461165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007827 (2 * (n + 1)) * A210098 (A105518 (n + 4)).toNat

end

end A397771.P1214811071812461165

/-! ## A397771.P3587061619748837753

`A007827(2*(n+1))-A126988(A001216(n+1))`
-/

namespace A397771.P3587061619748837753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007827 (2 * (n + 1)) - A126988 (A001216 (n + 1)).toNat

end

end A397771.P3587061619748837753

/-!
# A397772: Inverse Möbius transform of A351830.

The programs for A397772, the canonical program `A397772.P11304897747839409447` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397772 has offset 1).

The definition of A397772 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397772.P11304897747839409447

`∑{d}[n+1, A351830(#)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A397772

/-- `∑{d}[n+1, A351830(#)]` -/
def P11304897747839409447.Spec : Prop :=
  ∀ n, P11304897747839409447.a n = A397772 (n + 1)

theorem P11304897747839409447.correct : P11304897747839409447.Spec := by
  intro n
  simp only [A397772, Nat.add_sub_cancel]

end A397772

/-!
# A397773: a(n) is the number of distinct values of Sum_{x=0..n-1} exp(2*Pi*i*c*x^n/n^2) as c runs over the residues s^(2*(n-1)) mod n^2 with gcd(s,n) = 1.

The programs for A397773, there is no canonical definition to state claims against.
-/

/-! ## A397773.P2497051534690485319

`A336319(2^(n+1))`
-/

namespace A397773.P2497051534690485319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336319 (2 ^ (n + 1))

end

end A397773.P2497051534690485319

/-! ## A397773.P5963361151968840818

`A007913(Δ[n*2^(n-1)])`
-/

namespace A397773.P5963361151968840818
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)).toNat

end

end A397773.P5963361151968840818

/-! ## A397773.P12755562226398265729

`A364900(A077168(n))`
-/

namespace A397773.P12755562226398265729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364900 (A077168 n).toNat

end

end A397773.P12755562226398265729

/-! ## A397773.P11255125242247988900

`A055231(A322965(2^n))`
-/

namespace A397773.P11255125242247988900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055231 (A322965 (2 ^ n)).toNat

end

end A397773.P11255125242247988900

/-! ## A397773.P14137652924450731817

`A055231((n+1)²*∑[n+1])`
-/

namespace A397773.P14137652924450731817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055231 ((n + 1) ^ 2 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A397773.P14137652924450731817

/-!
# A397775: Array read by ascending antidiagonals: A(0, k) = 1 and A(n, k) = n*A(n-1, k) + k, with k >= 0.

The programs for A397775, there is no canonical definition to state claims against.
-/

/-! ## A397775.P5490120537723143301

`A134558(n)-A373954(A397647(n))`
-/

namespace A397775.P5490120537723143301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134558 n - A373954 (A397647 n).toNat

end

end A397775.P5490120537723143301

/-! ## A397775.P14307964614430023558

`A113007(A125278(n))`
-/

namespace A397775.P14307964614430023558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113007 (A125278 n).toNat

end

end A397775.P14307964614430023558

/-! ## A397775.P816532807705608918

`A265519(A134558(n))`
-/

namespace A397775.P816532807705608918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265519 (A134558 n).toNat

end

end A397775.P816532807705608918

/-!
# A397776: Main diagonal of the array A397775.

The programs for A397776, there is no canonical definition to state claims against.
-/

/-! ## A397776.P7710253930265896666

`A397775(C(n+n+1, 2)+n)`
-/

namespace A397776.P7710253930265896666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397775 (Nat.choose (n + n + 1) 2 + n)

end

end A397776.P7710253930265896666

/-! ## A397776.P13641530702057783206

`n!+∑{#}[n-1, #!*C(n, #)*n]`
-/

namespace A397776.P13641530702057783206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n + ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.factorial k * Nat.choose n k * n

end

end A397776.P13641530702057783206

/-! ## A397776.P9785937651965985190

`n!+n*A002627(n)`
-/

namespace A397776.P9785937651965985190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) + (n : ℤ) * A002627 n

end

end A397776.P9785937651965985190

/-! ## A397776.P2042920728848010114

`A038156(n)+n*(1-floor(-a(n-1)))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A397776.P2042920728848010114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038156 n + (n : ℤ) * (1 - (-a (n - 1)))

end

end A397776.P2042920728848010114

/-! ## A397776.P6262986480437639176

`(a(n-1)+1)/n^(-1)-A166554(n)` with `a(0)=1`
-/

namespace A397776.P6262986480437639176
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + 1) / (n : ℚ) ^ (-1 : ℤ) - (A166554 n : ℚ)

end

end A397776.P6262986480437639176

/-! ## A397776.P3155921483325004603

`A007808(n)+∑[A001563(n)]`
-/

namespace A397776.P3155921483325004603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001563 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007808 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397776.P3155921483325004603

/-! ## A397776.P11555360757868988840

`A033312(n)+Δ[A002627(n)]`
-/

namespace A397776.P11555360757868988840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002627 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033312 n + (f1 (n + 1) - f1 n)

end

end A397776.P11555360757868988840

/-!
# A397777: Antidiagonal sums of the array A397775.

The programs for A397777, there is no canonical definition to state claims against.
-/

/-! ## A397777.P13850190860704413585

`A324689(A017920(n))`
-/

namespace A397777.P13850190860704413585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324689 (A017920 n).toNat

end

end A397777.P13850190860704413585

/-! ## A397777.P2036945007143584262

`row(∑[A005838(A289539(n))])`
-/

namespace A397777.P2036945007143584262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005838 (A289539 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A397777.P2036945007143584262

/-!
# A397778: Lengths of longest legs of Pythagorean triangles corresponding to a record number of such triangles.

The programs for A397778, there is no canonical definition to state claims against.
-/

/-! ## A397778.P15759225415392300405

`A061799(A353935(3*(n+1))-A159081(n+1))`
-/

namespace A397778.P15759225415392300405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061799 (A353935 (3 * (n + 1)) - A159081 (n + 1)).toNat

end

end A397778.P15759225415392300405

/-! ## A397778.P754515214245580535

`filter[A356573(n+3), A164056(#)]`
-/

namespace A397778.P754515214245580535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356573 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A164056 (f1 j).toNat = 1) n)

end

end A397778.P754515214245580535

/-! ## A397778.P4094705592661560810

`A189686(lt[A359360(n+2), A344768(n+1)+1])`
-/

namespace A397778.P4094705592661560810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359360 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344768 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189686 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A397778.P4094705592661560810

/-! ## A397778.P15923069636759130585

`A075617(A332037(n+1))`
-/

namespace A397778.P15923069636759130585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075617 (A332037 (n + 1)).toNat

end

end A397778.P15923069636759130585

/-!
# A397779: 2-adic valuation of the triple factorial of n.

The programs for A397779, the canonical program `A397779.P3478401780238339042` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397779 has offset 0).

The definition of A397779 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397779.P3478401780238339042

`a(n-3)+A007814(n)` with `a(0)=0, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A397779

/-- `a(n-3)+A007814(n)` -/
def P3478401780238339042.Spec : Prop :=
  ∀ n, P3478401780238339042.a n = A397779 n

theorem P3478401780238339042.correct : P3478401780238339042.Spec := by
  intro n
  simp only [A397779]

end A397779

/-! ## A397779.P15824108019620319070

`A007814(A007661(n))`
-/

namespace A397779.P15824108019620319070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A007661 n).toNat

end

end A397779.P15824108019620319070

namespace A397779

/-- `A007814(A007661(n))` -/
def P15824108019620319070.Spec : Prop :=
  ∀ n, P15824108019620319070.a n = A397779 n

end A397779

/-! ## A397779.P10102845919210873101

`val(n, 2)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A397779.P10102845919210873101
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  SequenceMachineLib.valuation n 2 + a (n - 3)

end

end A397779.P10102845919210873101

namespace A397779

/-- `val(n, 2)+a(n-3)` -/
def P10102845919210873101.Spec : Prop :=
  ∀ n, (P10102845919210873101.a n : ℤ) = A397779 n

end A397779

/-! ## A397779.P16305179384621959739

`val(A007661(n), 2)`
-/

namespace A397779.P16305179384621959739
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A007661 n).toNat 2

end

end A397779.P16305179384621959739

namespace A397779

/-- `val(A007661(n), 2)` -/
def P16305179384621959739.Spec : Prop :=
  ∀ n, (P16305179384621959739.a n : ℤ) = A397779 n

end A397779

/-! ## A397779.P6860116375130169992

`log2(gcd(A000079(n), A007661(n)))`
-/

namespace A397779.P6860116375130169992
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd (A000079 n) (A007661 n) : ℝ)

end

end A397779.P6860116375130169992

namespace A397779

/-- `log2(gcd(A000079(n), A007661(n)))` -/
def P6860116375130169992.Spec : Prop :=
  ∀ n, P6860116375130169992.a n = (A397779 n : ℝ)

end A397779

/-!
# A397782: Number of nonisomorphic rectangular doppelsemigroups of order n.

The programs for A397782, there is no canonical definition to state claims against.
-/

/-! ## A397782.P15986776198315760542

`A229791(A289501(n))`
-/

namespace A397782.P15986776198315760542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229791 (A289501 n).toNat

end

end A397782.P15986776198315760542

/-! ## A397782.P18592662742266621

`A056239(A005840(n))+A000085(n)`
-/

namespace A397782.P18592662742266621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A005840 n).toNat + A000085 n

end

end A397782.P18592662742266621

/-! ## A397782.P4654971192057734210

`A024417(A024417(n+1)*A148770(n))`
-/

namespace A397782.P4654971192057734210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A024417 (n + 1) * A148770 n).toNat

end

end A397782.P4654971192057734210

/-!
# A397783: Sum of squares of differences of consecutive terms of n/gcd(n,k), k = 1..n-1.

The programs for A397783, there is no canonical definition to state claims against.
-/

/-! ## A397783.P8376445882486062038

`A204388(n+1)*A281116(A399999(n+1))`
-/

namespace A397783.P8376445882486062038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204388 (n + 1) * A281116 (A399999 (n + 1)).toNat

end

end A397783.P8376445882486062038

/-! ## A397783.P2206689974516682919

`and(A261776(2*n+1), A326452(A261776(2*n+1)))`
-/

namespace A397783.P2206689974516682919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A261776 (2 * n + 1)) (A326452 (A261776 (2 * n + 1)).toNat)

end

end A397783.P2206689974516682919

/-! ## A397783.P14098559472154031867

`lcm(A108503(3*n+5), A337682(A319539(3*(n+1))))`
-/

namespace A397783.P14098559472154031867
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A108503 (3 * n + 5)) (A337682 (A319539 (3 * (n + 1))).toNat)

end

end A397783.P14098559472154031867

/-!
# A397787: Number of even primitive Dirichlet characters modulo n.

The programs for A397787, the canonical program `A397787.P9925276150095344826` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397787 has offset 1).

The definition of A397787 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397787.P10323880181198959696

`A397788(1+n)+A359591(n+1)`
-/

namespace A397787.P10323880181198959696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397788 (1 + n) + A359591 (n + 1)

end

end A397787.P10323880181198959696

namespace A397787

/-- `A397788(1+n)+A359591(n+1)` -/
def P10323880181198959696.Spec : Prop :=
  ∀ n, P10323880181198959696.a n = A397787 (n + 1)

end A397787

/-! ## A397787.P4035270642768219742

`A007431(1+n)-A397788(n+1)`
-/

namespace A397787.P4035270642768219742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007431 (1 + n) - A397788 (n + 1)

end

end A397787.P4035270642768219742

namespace A397787

/-- `A007431(1+n)-A397788(n+1)` -/
def P4035270642768219742.Spec : Prop :=
  ∀ n, P4035270642768219742.a n = A397787 (n + 1)

end A397787

/-! ## A397787.P6784399360976448081

`∑{d}[n+1, A007428(#)*A069734((n+1)/#)]`
-/

namespace A397787.P6784399360976448081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007428 d * A069734 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A397787.P6784399360976448081

namespace A397787

/-- `∑{d}[n+1, A007428(#)*A069734((n+1)/#)]` -/
def P6784399360976448081.Spec : Prop :=
  ∀ n, P6784399360976448081.a n = A397787 (n + 1)

end A397787

/-! ## A397787.P9925276150095344826

`∑{d}[n+1, A007427(#)*A080513((n+1)/#-1)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A397787

/-- `∑{d}[n+1, A007427(#)*A080513((n+1)/#-1)]` -/
def P9925276150095344826.Spec : Prop :=
  ∀ n, P9925276150095344826.a n = A397787 (n + 1)

theorem P9925276150095344826.correct : P9925276150095344826.Spec := by
  intro n
  simp only [A397787, Nat.add_sub_cancel]

end A397787

/-! ## A397787.P8043866841049355004

`∑{d}[n+1, A106466(#-1)*A327276((n+1)/#)]`
-/

namespace A397787.P8043866841049355004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A106466 (d - 1) * A327276 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A397787.P8043866841049355004

namespace A397787

/-- `∑{d}[n+1, A106466(#-1)*A327276((n+1)/#)]` -/
def P8043866841049355004.Spec : Prop :=
  ∀ n, P8043866841049355004.a n = A397787 (n + 1)

end A397787

/-!
# A397788: Number of odd primitive Dirichlet characters modulo n.

The programs for A397788, the canonical program `A397788.P10557389323205216915` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397788 has offset 1).

The definition of A397788 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397788.P16097364991089534150

`A007431(1+n)-A397787(n+1)`
-/

namespace A397788.P16097364991089534150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007431 (1 + n) - A397787 (n + 1)

end

end A397788.P16097364991089534150

namespace A397788

/-- `A007431(1+n)-A397787(n+1)` -/
def P16097364991089534150.Spec : Prop :=
  ∀ n, P16097364991089534150.a n = A397788 (n + 1)

end A397788

/-! ## A397788.P14285154207842862097

`A397787(1+n)-A359591(n+1)`
-/

namespace A397788.P14285154207842862097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397787 (1 + n) - A359591 (n + 1)

end

end A397788.P14285154207842862097

namespace A397788

/-- `A397787(1+n)-A359591(n+1)` -/
def P14285154207842862097.Spec : Prop :=
  ∀ n, P14285154207842862097.a n = A397788 (n + 1)

end A397788

/-! ## A397788.P15815620302229492738

`∑{d}[n+1, A304183(#)*A326415((n+1)/#)]`
-/

namespace A397788.P15815620302229492738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A304183 d * A326415 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A397788.P15815620302229492738

namespace A397788

/-- `∑{d}[n+1, A304183(#)*A326415((n+1)/#)]` -/
def P15815620302229492738.Spec : Prop :=
  ∀ n, P15815620302229492738.a n = A397788 (n + 1)

end A397788

/-! ## A397788.P10557389323205216915

`∑{d}[n+1, A004526(#-1)*A007427((n+1)/#)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A397788

/-- `∑{d}[n+1, A004526(#-1)*A007427((n+1)/#)]` -/
def P10557389323205216915.Spec : Prop :=
  ∀ n, P10557389323205216915.a n = A397788 (n + 1)

theorem P10557389323205216915.correct : P10557389323205216915.Spec := by
  intro n
  simp only [A397788, Nat.add_sub_cancel]

end A397788

/-!
# A397789: a(n) = nearest prime to prime(n)^(3/2).

The programs for A397789, there is no canonical definition to state claims against.
-/

/-! ## A397789.P6860270678827160219

`sqrt(A397790(1+n))`
-/

namespace A397789.P6860270678827160219
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A397790 (1 + n) : ℝ)

end

end A397789.P6860270678827160219

/-! ## A397789.P6251544132445688399

`A397790(n+1)^(1/2)`
-/

namespace A397789.P6251544132445688399
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A397790 (n + 1) : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A397789.P6251544132445688399

/-! ## A397789.P17319327197971379162

`record[sqrt(A397790(A126759(n)))]`
-/

namespace A397789.P17319327197971379162
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A397790 (A126759 n).toNat : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A397789.P17319327197971379162

/-! ## A397789.P987110698586359379

`∑{p}[A397790(n+1), #]`
-/

namespace A397789.P987110698586359379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397790 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A397789.P987110698586359379

/-! ## A397789.P8265245912907408425

`A006530(A397790(n+1))`
-/

namespace A397789.P8265245912907408425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A397790 (n + 1)).toNat

end

end A397789.P8265245912907408425

/-!
# A397790: a(n) = prime^2 closest to prime(n)^3.

The programs for A397790, there is no canonical definition to state claims against.
-/

/-! ## A397790.P11883728269990970925

`A397789(n+1)²`
-/

namespace A397790.P11883728269990970925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397789 (n + 1) ^ 2

end

end A397790.P11883728269990970925

/-! ## A397790.P15831260253682023213

`A397789(1+n)*A397789(n+1)`
-/

namespace A397790.P15831260253682023213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397789 (1 + n) * A397789 (n + 1)

end

end A397790.P15831260253682023213

/-!
# A397791: Numbers k with the property that for every two Dirichlet characters chi and chi' modulo k with ker(chi) = ker(chi'), we have chi = chi' or chi^(-1) = chi'.

The programs for A397791, there is no canonical definition to state claims against.
-/

/-! ## A397791.P17155232556250426910

`lt[A327790(n+1), 3]+1`
-/

namespace A397791.P17155232556250426910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327790 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A397791.P17155232556250426910

/-! ## A397791.P12709397108215582947

`lt[A046073(n+1), 4]+1`
-/

namespace A397791.P12709397108215582947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046073 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A397791.P12709397108215582947

/-! ## A397791.P11421495527442218681

`lt[A327472(n), A184641(n)]`
-/

namespace A397791.P11421495527442218681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327472 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184641 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A397791.P11421495527442218681

/-! ## A397791.P3255317130300475039

`A063938(lt[A107701(n+1), A000243(n+2)])`
-/

namespace A397791.P3255317130300475039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107701 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000243 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063938 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A397791.P3255317130300475039

/-! ## A397791.P16246675941754937159

`lt[A394306(3*n+2), A000005(n+1)]+1`
-/

namespace A397791.P16246675941754937159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394306 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A397791.P16246675941754937159

/-!
# A397792: Number of ways to tile a 2 X n strip with alternate corners missing, using squares, dominoes, and Z-shaped tetrominoes.

The programs for A397792, the canonical program `A397792.P18121253684873005119` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397792 has offset 2).

The definition of A397792 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397792.P2765707412277532913

`ogf((1+4x-2x^2-3x^3+x^5)/(1-2x-6x^2+2x^3+4x^4-x^6))`
-/

namespace A397792.P2765707412277532913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -2, -3, 0, 1] [1, -2, -6, 2, 4, 0, -1] n

end

end A397792.P2765707412277532913

namespace A397792

/-- `ogf((1+4x-2x^2-3x^3+x^5)/(1-2x-6x^2+2x^3+4x^4-x^6))` -/
def P2765707412277532913.Spec : Prop :=
  ∀ n, P2765707412277532913.a n = A397792 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P2765707412277532913.correct : P2765707412277532913.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397792, Nat.add_sub_cancel, A397792.P2765707412277532913.a, A397792.P18121253684873005119.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397792

/-! ## A397792.P18121253684873005119

`2*a(n-1)+6*a(n-2)-2*a(n-3)-4*a(n-4)+a(n-6)` with `a(0)=1, a(1)=6, a(2)=16, a(3)=63, a(4)=206, a(5)=735`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397792

/-- `2*a(n-1)+6*a(n-2)-2*a(n-3)-4*a(n-4)+a(n-6)` -/
def P18121253684873005119.Spec : Prop :=
  ∀ n, P18121253684873005119.a n = A397792 (n + 2)

theorem P18121253684873005119.correct : P18121253684873005119.Spec := by
  intro n
  simp only [A397792, Nat.add_sub_cancel]

end A397792

/-! ## A397792.P6043046596642953414

`A397582(n+1)+A397583(n+1)-A397793(n+2)`
-/

namespace A397792.P6043046596642953414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397582 (n + 1) + (A397583 (n + 1) - A397793 (n + 2))

end

end A397792.P6043046596642953414

namespace A397792

/-- `A397582(n+1)+A397583(n+1)-A397793(n+2)` -/
def P6043046596642953414.Spec : Prop :=
  ∀ n, P6043046596642953414.a n = A397792 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6043046596642953414.correct : P6043046596642953414.Spec := by
  sequence_tactic Tactics.window7_closers_references [A397792] [A397792.P6043046596642953414.a, A397792.P18121253684873005119.a] [A397582, A397582.P4468427538435157681.a, A397583, A397583.P3242268447449069761.a, A397793, A397793.P2151155837396120395.a]

end A397792

/-!
# A397793: Number of ways to tile a 2 X n strip with both bottom corners missing, using squares, dominoes, and Z-shaped tetrominoes.

The programs for A397793, the canonical program `A397793.P2151155837396120395` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397793 has offset 2).

The definition of A397793 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397793.P14603880046088945573

`ogf((2-x^2)/(1-2x-6x^2+2x^3+4x^4-x^6))`
-/

namespace A397793.P14603880046088945573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -1] [1, -2, -6, 2, 4, 0, -1] n

end

end A397793.P14603880046088945573

namespace A397793

/-- `ogf((2-x^2)/(1-2x-6x^2+2x^3+4x^4-x^6))` -/
def P14603880046088945573.Spec : Prop :=
  ∀ n, P14603880046088945573.a n = A397793 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P14603880046088945573.correct : P14603880046088945573.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397793, Nat.add_sub_cancel, A397793.P14603880046088945573.a, A397793.P2151155837396120395.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397793

/-! ## A397793.P2151155837396120395

`2*a(n-1)+6*a(n-2)-2*a(n-3)-4*a(n-4)+a(n-6)` with `a(0)=2, a(1)=4, a(2)=19, a(3)=58, a(4)=214, a(5)=722`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397793

/-- `2*a(n-1)+6*a(n-2)-2*a(n-3)-4*a(n-4)+a(n-6)` -/
def P2151155837396120395.Spec : Prop :=
  ∀ n, P2151155837396120395.a n = A397793 (n + 2)

theorem P2151155837396120395.correct : P2151155837396120395.Spec := by
  intro n
  simp only [A397793, Nat.add_sub_cancel]

end A397793

/-! ## A397793.P15546778771765710076

`A397582(n+1)+A397583(n+1)-A397792(n+2)`
-/

namespace A397793.P15546778771765710076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397582 (n + 1) + (A397583 (n + 1) - A397792 (n + 2))

end

end A397793.P15546778771765710076

namespace A397793

/-- `A397582(n+1)+A397583(n+1)-A397792(n+2)` -/
def P15546778771765710076.Spec : Prop :=
  ∀ n, P15546778771765710076.a n = A397793 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15546778771765710076.correct : P15546778771765710076.Spec := by
  sequence_tactic Tactics.window7_closers_references [A397793] [A397793.P15546778771765710076.a, A397793.P2151155837396120395.a] [A397582, A397582.P4468427538435157681.a, A397583, A397583.P3242268447449069761.a, A397792, A397792.P18121253684873005119.a]

end A397793

/-!
# A397794: a(n) is the decimal encoding of the unique snowball numeral <d_k...d_1> having value n.

The programs for A397794, there is no canonical definition to state claims against.
-/

/-! ## A397794.P7808329362672444185

`A007623(A397851(n))`
-/

namespace A397794.P7808329362672444185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007623 (A397851 n).toNat

end

end A397794.P7808329362672444185

/-! ## A397794.P5935985588407894504

`A007088(n)-A277767(A086880(n))`
-/

namespace A397794.P5935985588407894504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n - A277767 (A086880 n).toNat

end

end A397794.P5935985588407894504

/-! ## A397794.P11877279596505146225

`A007088(n)%A107931(A013680(n))`
-/

namespace A397794.P11877279596505146225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007088 n) (A107931 (A013680 n).toNat)

end

end A397794.P11877279596505146225

/-!
# A397797: Number of free ouroboros polyknights with 2*n cells.

The programs for A397797, there is no canonical definition to state claims against.
-/

/-! ## A397797.P11422927829358829027

`A092459(A394732(n))`
-/

namespace A397797.P11422927829358829027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092459 (A394732 n).toNat

end

end A397797.P11422927829358829027

/-!
# A397798: Lexicographically earliest sequence of distinct 5-rough numbers greater than 1 whose sum of reciprocals is 1.

The programs for A397798, there is no canonical definition to state claims against.
-/

/-! ## A397798.P15673531491875623071

`lt[A043570(n+1), lcm(6, n)]`
-/

namespace A397798.P15673531491875623071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043570 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 6 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A397798.P15673531491875623071

/-! ## A397798.P13900017435752593420

`∑[A393507((n+1)²)]-n`
-/

namespace A397798.P13900017435752593420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393507 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A397798.P13900017435752593420

/-! ## A397798.P1847784973636038713

`floor(A145265(3*n+5)/3)`
-/

namespace A397798.P1847784973636038713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A145265 (3 * n + 5) : ℚ) / 3⌋

end

end A397798.P1847784973636038713

/-! ## A397798.P1808435920122376587

`A131919(A117748(n+2))`
-/

namespace A397798.P1808435920122376587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131919 (A117748 (n + 2)).toNat

end

end A397798.P1808435920122376587

