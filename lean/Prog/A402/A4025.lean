import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C012
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C037
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C047
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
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
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.Generated.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A402500: a(n) is the number equal to either (4/3)*prime(n)# + 1 or (8/3)*prime(n)# + 1 that is not divisible by 3, where prime(n)# = A002110(n).

The programs for A402500, there is no canonical definition to state claims against.
-/

/-! ## A402500.P984717422490710784

`A102476(n+3)-A402505(n+2)`
-/

namespace A402500.P984717422490710784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102476 (n + 3) - A402505 (n + 2)

end

end A402500.P984717422490710784

/-!
# A402501: a(n) = 3*prime(n)# + 1, where prime(n)# = A002110(n).

The programs for A402501, there is no canonical definition to state claims against.
-/

/-! ## A402501.P15747452070742948689

`A402506(n)+2`
-/

namespace A402501.P15747452070742948689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402506 n + 2

end

end A402501.P15747452070742948689

/-! ## A402501.P17996489094123715748

`3*A002110(n)+1`
-/

namespace A402501.P17996489094123715748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A002110 n + 1

end

end A402501.P17996489094123715748

/-! ## A402501.P10278268866981173225

`A001041(n)/4+1`
-/

namespace A402501.P10278268866981173225
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001041 n : ℚ) / 4 + 1

end

end A402501.P10278268866981173225

/-! ## A402501.P378784540267203582

`3*A006862(n)-2`
-/

namespace A402501.P378784540267203582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A006862 n - 2

end

end A402501.P378784540267203582

/-! ## A402501.P4547282392364610307

`A402499(n)+A002110(n)`
-/

namespace A402501.P4547282392364610307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402499 n + A002110 n

end

end A402501.P4547282392364610307

/-! ## A402501.P1340114821979005261

`A006862(n)+A002110(n)+A002110(n)`
-/

namespace A402501.P1340114821979005261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006862 n + A002110 n + A002110 n

end

end A402501.P1340114821979005261

/-!
# A402502: a(n) is the number equal to either prime(n)# + 1 (A006862) or 3*prime(n)# + 1 (A402501) that is congruent to 7 modulo 8, where prime(n)# = A002110(n).

The programs for A402502, there is no canonical definition to state claims against.
-/

/-! ## A402502.P9984584179833416925

`filter[A402507(n), A179416(#)]`
-/

namespace A402502.P9984584179833416925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402507 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179416 (f1 j).toNat = 1) n)

end

end A402502.P9984584179833416925

/-!
# A402504: a(n) = 4*prime(n)# + 1, where prime(n)# = A002110(n).

The programs for A402504, there is no canonical definition to state claims against.
-/

/-! ## A402504.P18162432240287022709

`2*A402499(n)-1`
-/

namespace A402504.P18162432240287022709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A402499 n - 1

end

end A402504.P18162432240287022709

/-! ## A402504.P12575037246506042989

`A001041(n)/3+1`
-/

namespace A402504.P12575037246506042989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001041 n : ℚ) / 3 + 1

end

end A402504.P12575037246506042989

/-! ## A402504.P14359131996898933425

`4*A002110(n)+1`
-/

namespace A402504.P14359131996898933425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002110 n + 1

end

end A402504.P14359131996898933425

/-! ## A402504.P12114936515741890387

`2*A282704(n)+3`
-/

namespace A402504.P12114936515741890387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A282704 n + 3

end

end A402504.P12114936515741890387

/-! ## A402504.P343369789412772150

`4*A006862(n)-3`
-/

namespace A402504.P343369789412772150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A006862 n - 3

end

end A402504.P343369789412772150

/-! ## A402504.P7984952875106223212

`A402499(n)+A002110(n)+A002110(n)`
-/

namespace A402504.P7984952875106223212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402499 n + A002110 n + A002110 n

end

end A402504.P7984952875106223212

/-!
# A402505: a(n) is the number equal to either (4/3)*prime(n)# - 1 or (8/3)*prime(n)# - 1 that is not divisible by 3, where prime(n)# = A002110(n).

The programs for A402505, there is no canonical definition to state claims against.
-/

/-! ## A402505.P6845857433773085006

`A102476(n+3)-A402500(n+2)`
-/

namespace A402505.P6845857433773085006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102476 (n + 3) - A402500 (n + 2)

end

end A402505.P6845857433773085006

/-!
# A402506: a(n) = 3*prime(n)# - 1, where prime(n)# = A002110(n).

The programs for A402506, there is no canonical definition to state claims against.
-/

/-! ## A402506.P5618193509275078360

`A402501(n)-2`
-/

namespace A402506.P5618193509275078360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402501 n - 2

end

end A402506.P5618193509275078360

/-! ## A402506.P1083699473565576143

`3*A002110(n)-1`
-/

namespace A402506.P1083699473565576143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A002110 n - 1

end

end A402506.P1083699473565576143

/-! ## A402506.P3876170519656085063

`A001041(n)/4-1`
-/

namespace A402506.P3876170519656085063
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001041 n : ℚ) / 4 - 1

end

end A402506.P3876170519656085063

/-! ## A402506.P16160107522134500932

`3*A006862(n)-4`
-/

namespace A402506.P16160107522134500932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A006862 n - 4

end

end A402506.P16160107522134500932

/-! ## A402506.P6672800464466479378

`A282704(n)+A002110(n)`
-/

namespace A402506.P6672800464466479378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282704 n + A002110 n

end

end A402506.P6672800464466479378

/-!
# A402507: Least number congruent to 7 modulo 8 that is a quadratic residue modulo the first n odd primes.

The programs for A402507, there is no canonical definition to state claims against.
-/

/-! ## A402507.P4863650855350117558

`A273757(A369083(n))`
-/

namespace A402507.P4863650855350117558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273757 (A369083 n).toNat

end

end A402507.P4863650855350117558

/-!
# A402510: First occurrence of n in A398764.

The programs for A402510, there is no canonical definition to state claims against.
-/

/-! ## A402510.P10806959986806859349

`fo[A398764(n)]`
-/

namespace A402510.P10806959986806859349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398764 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A402510.P10806959986806859349

/-!
# A402511: Indices of records in A398764.

The programs for A402511, there is no canonical definition to state claims against.
-/

/-! ## A402511.P11934026891301029995

`A402510(A402512(n+1))`
-/

namespace A402511.P11934026891301029995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402510 (A402512 (n + 1)).toNat

end

end A402511.P11934026891301029995

/-!
# A402512: Record values in A398764.

The programs for A402512, there is no canonical definition to state claims against.
-/

/-! ## A402512.P13707759147579802448

`A398764(A402511(n+1))`
-/

namespace A402512.P13707759147579802448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398764 (A402511 (n + 1)).toNat

end

end A402512.P13707759147579802448

/-! ## A402512.P17312087341432652401

`record[A398764(n)]`
-/

namespace A402512.P17312087341432652401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A402512.P17312087341432652401

/-!
# A402515: Number of inequivalent n X n binary matrices with zero permanent, where equivalence means permutations of rows or columns.

The programs for A402515, there is no canonical definition to state claims against.
-/

/-! ## A402515.P7148282288850192019

`n*A226763(n^n)`
-/

namespace A402515.P7148282288850192019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A226763 (n ^ n)

end

end A402515.P7148282288850192019

/-!
# A402517: Sprague-Grundy value of the position consisting of one heap of k stones for each k such that the k-th binary digit of n from the right is 1, in the game where a move splits a heap into two unequal positive heaps whose sizes are not currently present.

The programs for A402517, there is no canonical definition to state claims against.
-/

/-! ## A402517.P8252485193058164968

`A011705(A056643(n+1))`
-/

namespace A402517.P8252485193058164968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011705 (A056643 (n + 1)).toNat

end

end A402517.P8252485193058164968

/-! ## A402517.P12568899239756277521

`A086483(A288496(n))`
-/

namespace A402517.P12568899239756277521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086483 (A288496 n).toNat

end

end A402517.P12568899239756277521

/-! ## A402517.P578859723341693960

`A308901(A272018(n+1))`
-/

namespace A402517.P578859723341693960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308901 (A272018 (n + 1)).toNat

end

end A402517.P578859723341693960

/-! ## A402517.P12431729488037350542

`A065202(A166675(n+2))`
-/

namespace A402517.P12431729488037350542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065202 (A166675 (n + 2)).toNat

end

end A402517.P12431729488037350542

/-! ## A402517.P14208839138551543000

`A101266(A112285(n+1))`
-/

namespace A402517.P14208839138551543000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101266 (A112285 (n + 1)).toNat

end

end A402517.P14208839138551543000

/-!
# A402518: Sprague-Grundy value of a single heap of size n in the game where a move splits a heap into two unequal positive heaps whose sizes are not currently present.

The programs for A402518, there is no canonical definition to state claims against.
-/

/-! ## A402518.P12201854777002951970

`A131735(A090324(n+1))`
-/

namespace A402518.P12201854777002951970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131735 (A090324 (n + 1)).toNat

end

end A402518.P12201854777002951970

/-! ## A402518.P7056644560999441171

`A088911(A044994(n+2))`
-/

namespace A402518.P7056644560999441171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088911 (A044994 (n + 2)).toNat

end

end A402518.P7056644560999441171

/-! ## A402518.P16049356230670202895

`A000035(A254067(n+2))`
-/

namespace A402518.P16049356230670202895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A254067 (n + 2)).toNat

end

end A402518.P16049356230670202895

/-! ## A402518.P3803662003119949057

`A108357(A145876(n+2))`
-/

namespace A402518.P3803662003119949057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108357 (A145876 (n + 2)).toNat

end

end A402518.P3803662003119949057

/-! ## A402518.P1249373746910372299

`A163538(A309759(n+2))`
-/

namespace A402518.P1249373746910372299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163538 (A309759 (n + 2)).toNat

end

end A402518.P1249373746910372299

/-!
# A402519: a(n) = the smallest number k such that k * n is in A025487.

The programs for A402519, the canonical program `A402519.P5662756144460699818` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402519 has offset 1).

The definition of A402519 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A073039, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A402519.P5662756144460699818

`A073039(n+1)/(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A402519

/-- `A073039(n+1)/(n+1)` -/
def P5662756144460699818.Spec : Prop :=
  ∀ n, P5662756144460699818.a n = (A402519 (n + 1) : ℚ)

end A402519

/-!
# A402520: Array read by antidiagonals: T(m,n) is the number of minimal hull sets in the grid graph P_m X P_n.

The programs for A402520, there is no canonical definition to state claims against.
-/

/-! ## A402520.P809097549204125376

`A271914(A324009(n+1))`
-/

namespace A402520.P809097549204125376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271914 (A324009 (n + 1)).toNat

end

end A402520.P809097549204125376

/-!
# A402521: Number of minimal hull sets in the n X n grid graph.

The programs for A402521, the canonical program `A402521.P2935209957007020419` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402521 has offset 1).

The definition of A402521 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402521.P2935209957007020419

`ogf((1-3x+11x^2-3x^3+16x^4+2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A402521

/-- `ogf((1-3x+11x^2-3x^3+16x^4+2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P2935209957007020419.Spec : Prop :=
  ∀ n, P2935209957007020419.a n = A402521 (n + 1)

theorem P2935209957007020419.correct : P2935209957007020419.Spec := by
  intro n
  simp only [A402521, Nat.add_sub_cancel]

end A402521

/-! ## A402521.P10685108962801325059

`A402520((n+1)²+n²)`
-/

namespace A402521.P10685108962801325059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402520 ((n + 1) ^ 2 + n ^ 2)

end

end A402521.P10685108962801325059

namespace A402521

/-- `A402520((n+1)²+n²)` -/
def P10685108962801325059.Spec : Prop :=
  ∀ n, P10685108962801325059.a n = A402521 (n + 1)

end A402521

/-!
# A402522: Triangle read by rows: T(n,k) is the number of simple connected graphs on n unlabeled vertices with exactly k simplicial vertices.

The programs for A402522, there is no canonical definition to state claims against.
-/

/-! ## A402522.P15728415874363429590

`A326453(n*A274291(A366920(n+1)))`
-/

namespace A402522.P15728415874363429590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326453 ((n : ℤ) * A274291 (A366920 (n + 1)).toNat).toNat

end

end A402522.P15728415874363429590

/-!
# A402523: Number of simple connected graphs on n unlabeled vertices whose hull number is equal to the number of simplicial vertices.

The programs for A402523, there is no canonical definition to state claims against.
-/

/-! ## A402523.P6310623905482076989

`A304707(A294868(n))`
-/

namespace A402523.P6310623905482076989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304707 (A294868 n).toNat

end

end A402523.P6310623905482076989

/-!
# A402524: Number of simple connected graphs on n unlabeled vertices with n eccentric vertices.

The programs for A402524, there is no canonical definition to state claims against.
-/

/-! ## A402524.P11697997288273096335

`A401874(∑[n+1])`
-/

namespace A402524.P11697997288273096335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401874 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A402524.P11697997288273096335

/-!
# A402529: Number of nonisomorphic connected simple cubic graphs with independence number n.

The programs for A402529, there is no canonical definition to state claims against.
-/

/-! ## A402529.P10867644536573370731

`A154318(A052946(n))`
-/

namespace A402529.P10867644536573370731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154318 (A052946 n).toNat

end

end A402529.P10867644536573370731

/-!
# A402531: Perfect powers that have exactly 2 distinct prime factors.

The programs for A402531, there is no canonical definition to state claims against.
-/

/-! ## A402531.P5673793902663727962

`∩[A131605(n+1), A355462(n+1)]`
-/

namespace A402531.P5673793902663727962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131605 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355462 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P5673793902663727962

/-! ## A402531.P14128854607314661126

`∩[A355462(n+1), A377702(n+1)]`
-/

namespace A402531.P14128854607314661126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377702 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P14128854607314661126

/-! ## A402531.P5637991433488608616

`∩[A001597(n+1), A355462(n+1)]`
-/

namespace A402531.P5637991433488608616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355462 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P5637991433488608616

/-! ## A402531.P14623950604963462185

`∩[A072413(n+1), A355462(n+1)]`
-/

namespace A402531.P14623950604963462185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355462 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P14623950604963462185

/-! ## A402531.P2376492288310680002

`∩[A001597(n+1), A338539(n+1)]`
-/

namespace A402531.P2376492288310680002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P2376492288310680002

/-! ## A402531.P302383175210480200

`∩[A131605(n+1), A338539(n+1)]`
-/

namespace A402531.P302383175210480200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131605 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P302383175210480200

/-! ## A402531.P11622979922622319264

`∩[A338539(n+1), A377702(n+1)]`
-/

namespace A402531.P11622979922622319264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377702 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P11622979922622319264

/-! ## A402531.P8478511534328784369

`∩[A338539(n+1), A396856(n+1)]`
-/

namespace A402531.P8478511534328784369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P8478511534328784369

/-! ## A402531.P738640050183873762

`∩[A355462(n+1), A396856(n+1)]`
-/

namespace A402531.P738640050183873762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P738640050183873762

/-! ## A402531.P6236709837414289480

`∩[A001597(n+1), A200511(n+1)]`
-/

namespace A402531.P6236709837414289480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P6236709837414289480

/-! ## A402531.P11430004540708808373

`∩[A072413(n+1), A200511(n+1)]`
-/

namespace A402531.P11430004540708808373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P11430004540708808373

/-! ## A402531.P4268988746638963443

`∩[A131605(n+1), A200511(n+1)]`
-/

namespace A402531.P4268988746638963443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131605 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P4268988746638963443

/-! ## A402531.P14000782576580788432

`∩[A200511(n+1), A377702(n+1)]`
-/

namespace A402531.P14000782576580788432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377702 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P14000782576580788432

/-! ## A402531.P2585764334344666519

`∩[A200511(n+1), A378253(n+1)]`
-/

namespace A402531.P2585764334344666519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P2585764334344666519

/-! ## A402531.P8062963326988587387

`∩[A200511(n+1), A396856(n+1)]`
-/

namespace A402531.P8062963326988587387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200511 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P8062963326988587387

/-! ## A402531.P14004941623584212092

`∩[A001597(n+1), A345382(n+1)]`
-/

namespace A402531.P14004941623584212092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P14004941623584212092

/-! ## A402531.P15100150550826849794

`∩[A072413(n+1), A345382(n+1)]`
-/

namespace A402531.P15100150550826849794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P15100150550826849794

/-! ## A402531.P18180701086412316086

`∩[A131605(n+1), A345382(n+1)]`
-/

namespace A402531.P18180701086412316086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131605 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P18180701086412316086

/-! ## A402531.P11184935244225726928

`∩[A345382(n+1), A377702(n+1)]`
-/

namespace A402531.P11184935244225726928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377702 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P11184935244225726928

/-! ## A402531.P18305559711467849394

`∩[A345382(n+1), A378253(n+1)]`
-/

namespace A402531.P18305559711467849394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402531.P18305559711467849394

/-!
# A402536: Array A(n,k), n >= 2, k >= 2, read by antidiagonals: number of unit (n-1)-cubes in the k^n cubic grid.

The programs for A402536, the canonical program `A402536.P9358893381010800061` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402536 has offset 2).

The definition of A402536 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4437 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402536.P9358893381010800061

`A051128(n+1)*A173395(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A402536

/-- `A051128(n+1)*A173395(n+1)` -/
def P9358893381010800061.Spec : Prop :=
  ∀ n, P9358893381010800061.a n = A402536 (n + 2)

theorem P9358893381010800061.correct : P9358893381010800061.Spec := by
  intro n
  simp only [A402536, Nat.add_sub_cancel]

end A402536

/-!
# A402538: Denominators of coefficients of expansion of (1 - x)^(-1/(1 + log(1 - x))).

The programs for A402538, there is no canonical definition to state claims against.
-/

/-! ## A402538.P12537590091321348326

`A216761(A242529(n+1))`
-/

namespace A402538.P12537590091321348326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216761 (A242529 (n + 1)).toNat

end

end A402538.P12537590091321348326

/-! ## A402538.P13910541900104949470

`A096179(A221235(n))`
-/

namespace A402538.P13910541900104949470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096179 (A221235 n).toNat

end

end A402538.P13910541900104949470

/-! ## A402538.P13375650417570736191

`A130461(A029877(n+1))`
-/

namespace A402538.P13375650417570736191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130461 (A029877 (n + 1)).toNat

end

end A402538.P13375650417570736191

/-!
# A402540: Number of primes p such that p*(p+1) divides A126798(n).

The programs for A402540, there is no canonical definition to state claims against.
-/

/-! ## A402540.P3325577847259826562

`A170823(A216804(n+1))`
-/

namespace A402540.P3325577847259826562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170823 (A216804 (n + 1)).toNat

end

end A402540.P3325577847259826562

/-! ## A402540.P18187397232874666406

`A082477(A298818(n+1))`
-/

namespace A402540.P18187397232874666406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082477 (A298818 (n + 1)).toNat

end

end A402540.P18187397232874666406

/-! ## A402540.P6605029468986053712

`A386261(A056430(n+1))`
-/

namespace A402540.P6605029468986053712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386261 (A056430 (n + 1)).toNat

end

end A402540.P6605029468986053712

/-! ## A402540.P18280636380631921602

`A087283(A308082(n+2))`
-/

namespace A402540.P18280636380631921602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087283 (A308082 (n + 2)).toNat

end

end A402540.P18280636380631921602

/-! ## A402540.P10682877925215785316

`A375766(A095849(n+2))`
-/

namespace A402540.P10682877925215785316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375766 (A095849 (n + 2)).toNat

end

end A402540.P10682877925215785316

/-!
# A402542: Squarefree prime-sum-complete numbers: squarefree integers k > 1 such that every prime <= A001414(k) is a sum of distinct prime factors of k.

The programs for A402542, there is no canonical definition to state claims against.
-/

/-! ## A402542.P5572777797545677054

`∩[A287483(n), A402541(n+1)]`
-/

namespace A402542.P5572777797545677054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287483 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402541 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402542.P5572777797545677054

/-!
# A402547: Least number congruent to 3 modulo 8 that is a quadratic residue modulo the first n odd primes.

The programs for A402547, there is no canonical definition to state claims against.
-/

/-! ## A402547.P11980880406674605348

`A005382(A072056(A005382(A005382(2*n+1))))`
-/

namespace A402547.P11980880406674605348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005382 (A072056 (A005382 (A005382 (2 * n + 1)).toNat).toNat).toNat

end

end A402547.P11980880406674605348

/-!
# A402550: Member of the family of Euler-Bernoulli or Entringer triangles (A008281) with parameter 3.

The programs for A402550, there is no canonical definition to state claims against.
-/

/-! ## A402550.P15990489299863509510

`A402551(∑[n+1]+n)²`
-/

namespace A402550.P15990489299863509510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402551 (∑ j ∈ Finset.range (n + 1), f1 j + n) ^ 2

end

end A402550.P15990489299863509510

/-! ## A402550.P5816429651573347391

`A307319(A087736(n))`
-/

namespace A402550.P5816429651573347391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307319 (A087736 n).toNat

end

end A402550.P5816429651573347391

/-! ## A402550.P5325647341269948770

`A126387(A323099(n))`
-/

namespace A402550.P5325647341269948770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126387 (A323099 n).toNat

end

end A402550.P5325647341269948770

/-! ## A402550.P3393545913074322011

`A348192(A256061(n))`
-/

namespace A402550.P3393545913074322011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348192 (A256061 n).toNat

end

end A402550.P3393545913074322011

/-! ## A402550.P2924356403570305751

`A391788(A309053(n))`
-/

namespace A402550.P2924356403570305751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391788 (A309053 n).toNat

end

end A402550.P2924356403570305751

/-!
# A402551: Array read by ascending antidiagonals. Row m is the m-th member of the family of Euler-Bernoulli (or Entringer) triangles.

The programs for A402551, there is no canonical definition to state claims against.
-/

/-! ## A402551.P10840714000732089962

`A010060(A230435(n))`
-/

namespace A402551.P10840714000732089962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A230435 n).toNat

end

end A402551.P10840714000732089962

/-! ## A402551.P12203669724522323512

`A174208(A140531(n))`
-/

namespace A402551.P12203669724522323512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174208 (A140531 n).toNat

end

end A402551.P12203669724522323512

/-! ## A402551.P10318486675578053369

`A123594(A113759(n+1))`
-/

namespace A402551.P10318486675578053369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123594 (A113759 (n + 1)).toNat

end

end A402551.P10318486675578053369

/-! ## A402551.P650764550777095936

`A161739(A180662(A001711(A180662(A002260(n+1)))))`
-/

namespace A402551.P650764550777095936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161739 (A180662 (A001711 (A180662 (A002260 (n + 1)).toNat).toNat).toNat).toNat

end

end A402551.P650764550777095936

/-! ## A402551.P15342957261589232011

`A228039(A337129(n))`
-/

namespace A402551.P15342957261589232011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228039 (A337129 n).toNat

end

end A402551.P15342957261589232011

/-!
# A402552: a(n) = (Sum_{d|k} omega(d)) / omega(k), where k = A402496(n) and omega = A001221.

The programs for A402552, there is no canonical definition to state claims against.
-/

/-! ## A402552.P6003882208004597862

`A062799(A402496(n+1))/A001221(A402496(n+1))`
-/

namespace A402552.P6003882208004597862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062799 (A402496 (n + 1)).toNat : ℚ) / (A001221 (A402496 (n + 1)).toNat : ℚ)

end

end A402552.P6003882208004597862

/-!
# A402556: Sums a + b of solutions (a, b) to the Freudenthal problem (a.k.a. Sum and Product puzzle) with lower bound 3.

The programs for A402556, there is no canonical definition to state claims against.
-/

/-! ## A402556.P471284426969444288

`A402558(n+1)+A402557(n+1)`
-/

namespace A402556.P471284426969444288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402558 (n + 1) + A402557 (n + 1)

end

end A402556.P471284426969444288

/-!
# A402557: Even parts of the solution pairs to Freudenthal problem with lower bound 3, ordered by sum.

The programs for A402557, there is no canonical definition to state claims against.
-/

/-! ## A402557.P2360530007674351859

`A402556(n+1)-A402558(n+1)`
-/

namespace A402557.P2360530007674351859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402556 (n + 1) - A402558 (n + 1)

end

end A402557.P2360530007674351859

/-! ## A402557.P1269759608748070183

`A365489(A220155(n+1))`
-/

namespace A402557.P1269759608748070183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365489 (A220155 (n + 1)).toNat

end

end A402557.P1269759608748070183

/-! ## A402557.P7641404118454545952

`A117973(A114282(n²))²`
-/

namespace A402557.P7641404118454545952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117973 (A114282 (n ^ 2)).toNat ^ 2

end

end A402557.P7641404118454545952

/-! ## A402557.P4704717877934862919

`A059152(A149559(n))`
-/

namespace A402557.P4704717877934862919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059152 (A149559 n).toNat

end

end A402557.P4704717877934862919

/-!
# A402558: Odd parts of the solution pairs to Freudenthal problem with lower bound 3, ordered by sum.

The programs for A402558, there is no canonical definition to state claims against.
-/

/-! ## A402558.P6273228497613427763

`A402556(n+1)-A402557(n+1)`
-/

namespace A402558.P6273228497613427763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402556 (n + 1) - A402557 (n + 1)

end

end A402558.P6273228497613427763

/-!
# A402565: a(n) = Product_{k=2..n} (prime(k)^2 - 1).

The programs for A402565, the canonical program `A402565.P11698194227538404065` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402565 has offset 1).

The definition of A402565 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402565.P17725335481990950228

`A318766(n+1)/3`
-/

namespace A402565.P17725335481990950228
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A318766 (n + 1) : ℚ) / 3

end

end A402565.P17725335481990950228

namespace A402565

/-- `A318766(n+1)/3` -/
def P17725335481990950228.Spec : Prop :=
  ∀ n, P17725335481990950228.a n = (A402565 (n + 1) : ℚ)

end A402565

/-! ## A402565.P11698194227538404065

`(A000040(n+1)²-1)*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A402565

/-- `(A000040(n+1)²-1)*a(n-1)` -/
def P11698194227538404065.Spec : Prop :=
  ∀ n, P11698194227538404065.a n = A402565 (n + 1)

theorem P11698194227538404065.correct : P11698194227538404065.Spec := by
  intro n
  simp only [A402565, Nat.add_sub_cancel]

end A402565

/-! ## A402565.P10732032157693531352

`A005867(n+1)*A054640(n+1)/3`
-/

namespace A402565.P10732032157693531352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005867 (n + 1) * A054640 (n + 1) : ℚ) / 3

end

end A402565.P10732032157693531352

namespace A402565

/-- `A005867(n+1)*A054640(n+1)/3` -/
def P10732032157693531352.Spec : Prop :=
  ∀ n, P10732032157693531352.a n = (A402565 (n + 1) : ℚ)

end A402565

/-! ## A402565.P7352606299800913832

`∏[record[A340008(n+2)]]`
-/

namespace A402565.P7352606299800913832
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340008 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A402565.P7352606299800913832

namespace A402565

/-- `∏[record[A340008(n+2)]]` -/
def P7352606299800913832.Spec : Prop :=
  ∀ n, P7352606299800913832.a n = A402565 (n + 1)

end A402565

/-! ## A402565.P3619253505860809884

`∏[record[A306933(2*n+1)]]`
-/

namespace A402565.P3619253505860809884
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306933 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A402565.P3619253505860809884

namespace A402565

/-- `∏[record[A306933(2*n+1)]]` -/
def P3619253505860809884.Spec : Prop :=
  ∀ n, P3619253505860809884.a n = A402565 (n + 1)

end A402565

/-!
# A402572: Smallest positive integer m such that exactly n primes p satisfy p*(p+1) divides m.

The programs for A402572, there is no canonical definition to state claims against.
-/

/-! ## A402572.P289484536840236867

`A298211(A010972(n))`
-/

namespace A402572.P289484536840236867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298211 (A010972 (n + 19)).toNat

end

end A402572.P289484536840236867

/-!
# A402576: Number of buildings of the same height as itself that A400000(n) sees.

The programs for A402576, there is no canonical definition to state claims against.
-/

/-! ## A402576.P6297454783327043667

`and(A098701(n+1), A189476(n+1))`
-/

namespace A402576.P6297454783327043667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A098701 (n + 1)) (A189476 (n + 1))

end

end A402576.P6297454783327043667

/-! ## A402576.P759551851711426291

`and(A064990(n), A215330(n))`
-/

namespace A402576.P759551851711426291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A064990 n) (A215330 n)

end

end A402576.P759551851711426291

/-! ## A402576.P10084480768957302356

`A019209(n+3)%A380562(n+1)`
-/

namespace A402576.P10084480768957302356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A019209 (n + 3)) (A380562 (n + 1))

end

end A402576.P10084480768957302356

/-! ## A402576.P7520850381650685213

`and(A147454(n+1), A337821(n+1))`
-/

namespace A402576.P7520850381650685213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A147454 (n + 1)) (A337821 (n + 1))

end

end A402576.P7520850381650685213

/-! ## A402576.P16866023400420809895

`val(A333332(n+2), 5)`
-/

namespace A402576.P16866023400420809895
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A333332 (n + 2)).toNat 5

end

end A402576.P16866023400420809895

/-!
# A402577: a(n) = (prime(n) + 1)!.

The programs for A402577, the canonical program `A402577.P3289191655690376066` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402577 has offset 1).

The definition of A402577 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000040(n+1)+1)!` (program `A402577.P3289191655690376066`, by `A402577.P3289191655690376066.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A402577.P3289191655690376066

`(A000040(n+1)+1)!`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A402577

/-- `(A000040(n+1)+1)!` -/
def P3289191655690376066.Spec : Prop :=
  ∀ n, (P3289191655690376066.a n : ℤ) = A402577 (n + 1)

theorem P3289191655690376066.correct : P3289191655690376066.Spec := by
  intro n
  simp only [A402577, Nat.add_sub_cancel]

end A402577

/-! ## A402577.P3067578335521916187

`A000142(A008864(n+1))`
-/

namespace A402577.P3067578335521916187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (A008864 (n + 1)).toNat

end

end A402577.P3067578335521916187

namespace A402577

/-- `A000142(A008864(n+1))` -/
def P3067578335521916187.Spec : Prop :=
  ∀ n, P3067578335521916187.a n = A402577 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P3067578335521916187.correct : P3067578335521916187.Spec := by
  sequence_tactic Tactics.offset_window_closers [A402577] [A402577.P3067578335521916187.a, A402577.P3289191655690376066.a] []

end A402577

/-! ## A402577.P12104062046429026263

`(eq[1, ∑{e}[n, #]]+1)!`
-/

namespace A402577.P12104062046429026263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A402577.P12104062046429026263

namespace A402577

/-- `(eq[1, ∑{e}[n, #]]+1)!` -/
def P12104062046429026263.Spec : Prop :=
  ∀ n, (P12104062046429026263.a n : ℤ) = A402577 (n + 1)

end A402577

/-! ## A402577.P17474569874341144534

`eq[1, ∑{e}[n-1, #]]!`
-/

namespace A402577.P17474569874341144534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A402577.P17474569874341144534

namespace A402577

/-- `eq[1, ∑{e}[n-1, #]]!` -/
def P17474569874341144534.Spec : Prop :=
  ∀ n, (P17474569874341144534.a n : ℤ) = A402577 (n + 1)

end A402577

/-! ## A402577.P14717239283044479880

`eq[n, ∑{d}[n-1, #]]!`
-/

namespace A402577.P14717239283044479880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n).natAbs, d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A402577.P14717239283044479880

namespace A402577

/-- `eq[n, ∑{d}[n-1, #]]!` -/
def P14717239283044479880.Spec : Prop :=
  ∀ n, (P14717239283044479880.a n : ℤ) = A402577 (n + 1)

end A402577

/-!
# A402578: a(n) = A052128(n) - A345994(n).

The programs for A402578, there is no canonical definition to state claims against.
-/

/-! ## A402578.P14247294538134325243

`A052128(n+1)-A345994(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402578.P14247294538134325243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052128 (n + 1) - A345994 (n + 1)

end

end A402578.P14247294538134325243

/-!
# A402580: Positions of 0's in A402581.

The programs for A402580, there is no canonical definition to state claims against.
-/

/-! ## A402580.P1587048207452822425

`record[A286941(n+1)]`
-/

namespace A402580.P1587048207452822425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286941 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A402580.P1587048207452822425

/-! ## A402580.P13811734778804855508

`filter[A109860(n), A356161(#)]`
-/

namespace A402580.P13811734778804855508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109860 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A356161 (f1 j).toNat = 1) n)

end

end A402580.P13811734778804855508

/-! ## A402580.P8621674164802303525

`filter[A109860(n), A356162(#)]`
-/

namespace A402580.P8621674164802303525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109860 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A356162 (f1 j).toNat = 1) n)

end

end A402580.P8621674164802303525

/-! ## A402580.P2620190757447268468

`∩[A109860(n), A324583(n+1)]`
-/

namespace A402580.P2620190757447268468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109860 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324583 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402580.P2620190757447268468

/-! ## A402580.P9470087122681231474

`∩[A109860(n), A356160(n+1)]`
-/

namespace A402580.P9470087122681231474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109860 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356160 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402580.P9470087122681231474

/-!
# A402581: Primorial base mongrel derivative: Compute otherwise like A327860, but take the exponents e from the prime factorization of n, like A003415 (arithmetic derivative) does.

The programs for A402581, there is no canonical definition to state claims against.
-/

/-! ## A402581.P9703048314886135818

`A379967(A228838(n+1))`
-/

namespace A402581.P9703048314886135818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379967 (A228838 (n + 1)).toNat

end

end A402581.P9703048314886135818

/-!
# A402583: Compute otherwise like A328571, but take the exponents e from the prime factorization of n; denominators of fractions whose numerators are given by A402582.

The programs for A402583, there is no canonical definition to state claims against.
-/

/-! ## A402583.P6470924365625470354

`gcd(A083346(n+1), A178480(n+1))`
-/

namespace A402583.P6470924365625470354
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A083346 (n + 1)) (A178480 (n + 1))

end

end A402583.P6470924365625470354

/-! ## A402583.P2035036725361300983

`gcd(A083346(n+1), A120453(n+1))`
-/

namespace A402583.P2035036725361300983
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A083346 (n + 1)) (A120453 (n + 1))

end

end A402583.P2035036725361300983

/-!
# A402584: a(n) = n - A345998(n), where A345998(n) = A344005(n)/gcd(A344005(n), n), and A344005(n) is the smallest positive integer m such that n divides m*(m+1).

The programs for A402584, there is no canonical definition to state claims against.
-/

/-! ## A402584.P17522942081766369474

`n+1-A345998(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402584.P17522942081766369474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A345998 (n + 1)

end

end A402584.P17522942081766369474

/-!
# A402585: Numbers k such that gcd(k, A344005(k)) > gcd(k, 1+A344005(k)), where A344005(n) is the smallest positive m such that n divides the oblong number m*(m+1).

The programs for A402585, there is no canonical definition to state claims against.
-/

/-! ## A402585.P13986469637267307921

`filter[A344180(n), A354989(#)]`
-/

namespace A402585.P13986469637267307921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P13986469637267307921

/-! ## A402585.P8646511642304028253

`filter[A002808(n+1), A354989(#)]`
-/

namespace A402585.P8646511642304028253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P8646511642304028253

/-! ## A402585.P10760746262651703227

`filter[A275974(n+1), A354989(#)]`
-/

namespace A402585.P10760746262651703227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275974 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P10760746262651703227

/-! ## A402585.P17222253087933844484

`filter[A089088(n), A354989(#)]`
-/

namespace A402585.P17222253087933844484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P17222253087933844484

/-! ## A402585.P6713893931222266494

`filter[A005451(n+1), A354989(#)]`
-/

namespace A402585.P6713893931222266494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005451 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P6713893931222266494

/-! ## A402585.P3252989622944565827

`filter[A006165(n+1), A354989(#)]`
-/

namespace A402585.P3252989622944565827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006165 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P3252989622944565827

/-! ## A402585.P2024157586505246105

`filter[A077157(n), A354989(#)]`
-/

namespace A402585.P2024157586505246105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077157 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P2024157586505246105

/-! ## A402585.P2743272505920123264

`filter[A077156(n), A354989(#)]`
-/

namespace A402585.P2743272505920123264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077156 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P2743272505920123264

/-! ## A402585.P10900440248188437915

`filter[A019303(n), A354989(#)]`
-/

namespace A402585.P10900440248188437915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P10900440248188437915

/-! ## A402585.P3073284185196259300

`filter[A282738(n), A354989(#)]`
-/

namespace A402585.P3073284185196259300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P3073284185196259300

/-! ## A402585.P12982476878936852727

`filter[A152271(n), A354989(#)]`
-/

namespace A402585.P12982476878936852727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P12982476878936852727

/-! ## A402585.P5557658223286468129

`filter[A158416(n), A354989(#)]`
-/

namespace A402585.P5557658223286468129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P5557658223286468129

/-! ## A402585.P698275361246770464

`filter[A174571(n+1), A354989(#)]`
-/

namespace A402585.P698275361246770464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P698275361246770464

/-! ## A402585.P14442978144983967811

`filter[A381962(n+1), A354989(#)]`
-/

namespace A402585.P14442978144983967811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381962 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P14442978144983967811

/-! ## A402585.P6796738580276502576

`filter[A100727(n), A354989(#)]`
-/

namespace A402585.P6796738580276502576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P6796738580276502576

/-! ## A402585.P18233632342382657951

`filter[A006085(2*n+1), A354989(#)]`
-/

namespace A402585.P18233632342382657951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006085 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P18233632342382657951

/-! ## A402585.P6595062792476575205

`filter[A338623(n+3), A354989(#)]`
-/

namespace A402585.P6595062792476575205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338623 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P6595062792476575205

/-! ## A402585.P592005499975338491

`filter[A026234(n+1), A354989(#)]`
-/

namespace A402585.P592005499975338491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026234 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P592005499975338491

/-! ## A402585.P12732607909970208020

`filter[A026239(n+1), A354989(#)]`
-/

namespace A402585.P12732607909970208020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026239 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P12732607909970208020

/-! ## A402585.P5629990180143510711

`filter[A236675(n+1), A354989(#)]`
-/

namespace A402585.P5629990180143510711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236675 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354989 (f1 j).toNat = 1) n)

end

end A402585.P5629990180143510711

/-!
# A402586: a(n) = A341526(A003961(2*n)), where A341526(n) is the numerator of ratio n*sigma(A003961(n)) / sigma(n)*A003961(n), where sigma is the sum of divisors of n, and A003961 shifts the prime factorization of n one step towards larger primes.

The programs for A402586, the canonical program `A402586.P6877875654712656001` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402586 has offset 1).

The definition of A402586 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402586.P17686344752850543786

`A341526(A249734(n+1))`
-/

namespace A402586.P17686344752850543786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341526 (A249734 (n + 1)).toNat

end

end A402586.P17686344752850543786

namespace A402586

/-- `A341526(A249734(n+1))` -/
def P17686344752850543786.Spec : Prop :=
  ∀ n, P17686344752850543786.a n = A402586 (n + 1)

end A402586

/-! ## A402586.P6877875654712656001

`A341526(A003961(2*(n+1)))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A402586

/-- `A341526(A003961(2*(n+1)))` -/
def P6877875654712656001.Spec : Prop :=
  ∀ n, P6877875654712656001.a n = A402586 (n + 1)

theorem P6877875654712656001.correct : P6877875654712656001.Spec := by
  intro n
  simp only [A402586, Nat.add_sub_cancel]

end A402586

/-! ## A402586.P6508983047492454145

`A341626(∑[n+1]+2)`
-/

namespace A402586.P6508983047492454145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341626 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A402586.P6508983047492454145

namespace A402586

/-- `A341626(∑[n+1]+2)` -/
def P6508983047492454145.Spec : Prop :=
  ∀ n, P6508983047492454145.a n = A402586 (n + 1)

end A402586

/-! ## A402586.P7136665679815976016

`A342664(A249827(n+1))`
-/

namespace A402586.P7136665679815976016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342664 (A249827 (n + 1)).toNat

end

end A402586.P7136665679815976016

namespace A402586

/-- `A342664(A249827(n+1))` -/
def P7136665679815976016.Spec : Prop :=
  ∀ n, P7136665679815976016.a n = A402586 (n + 1)

end A402586

/-!
# A402587: a(n) = A341527(A003961(2*n)), where A341527(n) is the denominator of ratio n*sigma(A003961(n)) / sigma(n)*A003961(n), where sigma is the sum of divisors of n, and A003961 shifts the prime factorization of n one step towards larger primes.

The programs for A402587, the canonical program `A402587.P1443662691509151853` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402587 has offset 1).

The definition of A402587 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402587.P13099884384991904082

`A341527(A249734(n+1))`
-/

namespace A402587.P13099884384991904082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341527 (A249734 (n + 1)).toNat

end

end A402587.P13099884384991904082

namespace A402587

/-- `A341527(A249734(n+1))` -/
def P13099884384991904082.Spec : Prop :=
  ∀ n, P13099884384991904082.a n = A402587 (n + 1)

end A402587

/-! ## A402587.P1443662691509151853

`A341527(A003961(2*(n+1)))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A402587

/-- `A341527(A003961(2*(n+1)))` -/
def P1443662691509151853.Spec : Prop :=
  ∀ n, P1443662691509151853.a n = A402587 (n + 1)

theorem P1443662691509151853.correct : P1443662691509151853.Spec := by
  intro n
  simp only [A402587, Nat.add_sub_cancel]

end A402587

/-! ## A402587.P1686013377436269967

`A341627(∑[n+1]+2)`
-/

namespace A402587.P1686013377436269967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341627 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A402587.P1686013377436269967

namespace A402587

/-- `A341627(∑[n+1]+2)` -/
def P1686013377436269967.Spec : Prop :=
  ∀ n, P1686013377436269967.a n = A402587 (n + 1)

end A402587

/-! ## A402587.P15775510440507938382

`A342663(A249827(n+1))`
-/

namespace A402587.P15775510440507938382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342663 (A249827 (n + 1)).toNat

end

end A402587.P15775510440507938382

namespace A402587

/-- `A342663(A249827(n+1))` -/
def P15775510440507938382.Spec : Prop :=
  ∀ n, P15775510440507938382.a n = A402587 (n + 1)

end A402587

/-!
# A402588: a(n) = gcd(n+1, A344005(n)) - gcd(n, A344005(n)), where A344005(n) is the smallest positive m such that n divides the oblong number m*(m+1).

The programs for A402588, there is no canonical definition to state claims against.
-/

/-! ## A402588.P11955530853524360255

`gcd(n+2, A344005(n+1))-A345992(n+1)`
-/

namespace A402588.P11955530853524360255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (n + 2 : ℤ) (A344005 (n + 1)) : ℤ) - A345992 (n + 1)

end

end A402588.P11955530853524360255

/-! ## A402588.P14365675192629177450

`gcd(n+2, A344005(n+1))-gcd(n+1, A344005(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402588.P14365675192629177450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (n + 2 : ℤ) (A344005 (n + 1)) : ℤ) - (Int.gcd (n + 1 : ℤ) (A344005 (n + 1)) : ℤ)

end

end A402588.P14365675192629177450

/-!
# A402589: a(n) = 1 if gcd(n, A344005(n)) > gcd(n + 1, A344005(n)), otherwise 0, where A344005(n) is the smallest positive m such that n divides the oblong number m*(m+1).

The programs for A402589, there is no canonical definition to state claims against.
-/

/-! ## A402589.P12359065739660604995

`Δ[fp[A345995(n+1)]]`
-/

namespace A402589.P12359065739660604995
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345995 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A402589.P12359065739660604995

/-! ## A402589.P13711993804949598769

`A209156(n+1)%A064372(n+1)`
-/

namespace A402589.P13711993804949598769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A209156 (n + 1)) (A064372 (n + 1))

end

end A402589.P13711993804949598769

/-! ## A402589.P15454127545721543436

`and(A079275(n+1), A209156(n+1))`
-/

namespace A402589.P15454127545721543436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A079275 (n + 1)) (A209156 (n + 1))

end

end A402589.P15454127545721543436

/-! ## A402589.P10732651502075405003

`and(A143731(n+1), A209156(n+1))`
-/

namespace A402589.P10732651502075405003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A143731 (n + 1)) (A209156 (n + 1))

end

end A402589.P10732651502075405003

/-! ## A402589.P2317038408523545145

`A171560(n+1)%A384231(n+1)`
-/

namespace A402589.P2317038408523545145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A171560 (n + 1)) (A384231 (n + 1))

end

end A402589.P2317038408523545145

/-!
# A402590: a(n) = 1 if no subset of its nontrivial divisors {1 < d < n : d | n} can sum to n, otherwise 0.

The programs for A402590, there is no canonical definition to state claims against.
-/

/-! ## A402590.P9353869045829644491

`C(2, A331979(n+1))`
-/

namespace A402590.P9353869045829644491
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A331979 (n + 1)).toNat

end

end A402590.P9353869045829644491

/-! ## A402590.P5913657433843154622

`Δ[fp[A392650(n+1)]]`
-/

namespace A402590.P5913657433843154622
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392650 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A402590.P5913657433843154622

/-! ## A402590.P6733555498049334595

`A331979(n)^A331979(n+1)`
-/

namespace A402590.P6733555498049334595
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331979 n : ℚ) ^ (A331979 (n + 1) : ℤ)

end

end A402590.P6733555498049334595

/-! ## A402590.P15393551554497104008

`A000007(A293814(n+1))`
-/

namespace A402590.P15393551554497104008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A293814 (n + 1)).toNat

end

end A402590.P15393551554497104008

/-! ## A402590.P10972605978295253946

`A331928(n*A210442(A211111(n+1)))`
-/

namespace A402590.P10972605978295253946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331928 ((n : ℤ) * A210442 (A211111 (n + 1)).toNat).toNat

end

end A402590.P10972605978295253946

/-! ## A402590.P16856000760560299411

`A211111(A211111(A100346(A211111(n+1))))`
-/

namespace A402590.P16856000760560299411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211111 (A211111 (A100346 (A211111 (n + 1)).toNat).toNat).toNat

end

end A402590.P16856000760560299411

/-! ## A402590.P14562592691069554001

`A014093(A091234(n+1))`
-/

namespace A402590.P14562592691069554001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014093 (A091234 (n + 1)).toNat

end

end A402590.P14562592691069554001

/-! ## A402590.P3189775034469352856

`A293814((A293814(n+1)^3)²)`
-/

namespace A402590.P3189775034469352856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293814 ((A293814 (n + 1) ^ 3) ^ 2).toNat

end

end A402590.P3189775034469352856

/-! ## A402590.P1924621710315939968

`A378448(A083209(A033630(n+1)²))`
-/

namespace A402590.P1924621710315939968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378448 (A083209 (A033630 (n + 1) ^ 2).toNat).toNat

end

end A402590.P1924621710315939968

/-! ## A402590.P14527711273810042123

`A210442(A211111(A100346(A065205(n+1))))`
-/

namespace A402590.P14527711273810042123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210442 (A211111 (A100346 (A065205 (n + 1)).toNat).toNat).toNat

end

end A402590.P14527711273810042123

/-!
# A402591: a(n) = 1 if n is squarefree or twice a squarefree number (A005117), otherwise 0.

The programs for A402591, the canonical program `A402591.P2624221818836589076` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402591 has offset 1).

The definition of A402591 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A402591.P2624221818836589076

`A008966((n+1)/(2-(n+1)%2))`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A402591

/-- `A008966((n+1)/(2-(n+1)%2))` -/
def P2624221818836589076.Spec : Prop :=
  ∀ n, P2624221818836589076.a n = A402591 (n + 1)

theorem P2624221818836589076.correct : P2624221818836589076.Spec := by
  intro n
  simp only [A402591, Nat.add_sub_cancel]

end A402591

/-! ## A402591.P6699262056965088717

`round(∏{p}[n+1, #]/(n+1))`
-/

namespace A402591.P6699262056965088717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) / (n + 1 : ℚ))

end

end A402591.P6699262056965088717

namespace A402591

/-- `round(∏{p}[n+1, #]/(n+1))` -/
def P6699262056965088717.Spec : Prop :=
  ∀ n, P6699262056965088717.a n = A402591 (n + 1)

end A402591

/-! ## A402591.P8439688709645455355

`abs(A092152(n+1))`
-/

namespace A402591.P8439688709645455355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A092152 (n + 1)|

end

end A402591.P8439688709645455355

namespace A402591

/-- `abs(A092152(n+1))` -/
def P8439688709645455355.Spec : Prop :=
  ∀ n, P8439688709645455355.a n = A402591 (n + 1)

end A402591

/-! ## A402591.P9922520867171568077

`A359471(lcm(4, n+1))`
-/

namespace A402591.P9922520867171568077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359471 (Nat.lcm 4 (n + 1))

end

end A402591.P9922520867171568077

namespace A402591

/-- `A359471(lcm(4, n+1))` -/
def P9922520867171568077.Spec : Prop :=
  ∀ n, P9922520867171568077.a n = A402591 (n + 1)

end A402591

/-! ## A402591.P16879021942647054394

`C(2, A144776(n+1))`
-/

namespace A402591.P16879021942647054394
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A144776 (n + 1)).toNat

end

end A402591.P16879021942647054394

namespace A402591

/-- `C(2, A144776(n+1))` -/
def P16879021942647054394.Spec : Prop :=
  ∀ n, (P16879021942647054394.a n : ℤ) = A402591 (n + 1)

end A402591

/-! ## A402591.P5665851592949104967

`C(2, A280292(n+1))`
-/

namespace A402591.P5665851592949104967
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A280292 (n + 1)).toNat

end

end A402591.P5665851592949104967

namespace A402591

/-- `C(2, A280292(n+1))` -/
def P5665851592949104967.Spec : Prop :=
  ∀ n, (P5665851592949104967.a n : ℤ) = A402591 (n + 1)

end A402591

/-! ## A402591.P1573812880663501523

`C(2, A336644(n+1))`
-/

namespace A402591.P1573812880663501523
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A336644 (n + 1)).toNat

end

end A402591.P1573812880663501523

namespace A402591

/-- `C(2, A336644(n+1))` -/
def P1573812880663501523.Spec : Prop :=
  ∀ n, (P1573812880663501523.a n : ℤ) = A402591 (n + 1)

end A402591

/-! ## A402591.P8555094067438217949

`C(4, A183099(n+1))`
-/

namespace A402591.P8555094067438217949
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 4 (A183099 (n + 1)).toNat

end

end A402591.P8555094067438217949

namespace A402591

/-- `C(4, A183099(n+1))` -/
def P8555094067438217949.Spec : Prop :=
  ∀ n, (P8555094067438217949.a n : ℤ) = A402591 (n + 1)

end A402591

/-! ## A402591.P9093174670116036793

`C(4, A284117(n+1))`
-/

namespace A402591.P9093174670116036793
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 4 (A284117 (n + 1)).toNat

end

end A402591.P9093174670116036793

namespace A402591

/-- `C(4, A284117(n+1))` -/
def P9093174670116036793.Spec : Prop :=
  ∀ n, (P9093174670116036793.a n : ℤ) = A402591 (n + 1)

end A402591

/-! ## A402591.P16749988871760349926

`C(4, A286875(n+1))`
-/

namespace A402591.P16749988871760349926
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 4 (A286875 (n + 1)).toNat

end

end A402591.P16749988871760349926

namespace A402591

/-- `C(4, A286875(n+1))` -/
def P16749988871760349926.Spec : Prop :=
  ∀ n, (P16749988871760349926.a n : ℤ) = A402591 (n + 1)

end A402591

/-! ## A402591.P10157583272254976603

`∏{d}[n+1, A359834(#)]`
-/

namespace A402591.P10157583272254976603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A359834 d

end

end A402591.P10157583272254976603

namespace A402591

/-- `∏{d}[n+1, A359834(#)]` -/
def P10157583272254976603.Spec : Prop :=
  ∀ n, P10157583272254976603.a n = A402591 (n + 1)

end A402591

/-! ## A402591.P16916318020579813904

`∏{d}[n+1, A401714(#)]`
-/

namespace A402591.P16916318020579813904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A401714 d

end

end A402591.P16916318020579813904

namespace A402591

/-- `∏{d}[n+1, A401714(#)]` -/
def P16916318020579813904.Spec : Prop :=
  ∀ n, P16916318020579813904.a n = A402591 (n + 1)

end A402591

/-! ## A402591.P16558142964456516595

`∏{d}[n+1, A401715(#)]`
-/

namespace A402591.P16558142964456516595
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A401715 d

end

end A402591.P16558142964456516595

namespace A402591

/-- `∏{d}[n+1, A401715(#)]` -/
def P16558142964456516595.Spec : Prop :=
  ∀ n, P16558142964456516595.a n = A402591 (n + 1)

end A402591

/-! ## A402591.P941439268594951657

`Δ[fp[A078779(n+1)]]`
-/

namespace A402591.P941439268594951657
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078779 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A402591.P941439268594951657

namespace A402591

/-- `Δ[fp[A078779(n+1)]]` -/
def P941439268594951657.Spec : Prop :=
  ∀ n, P941439268594951657.a n = A402591 (n + 1)

end A402591

/-! ## A402591.P10039597788551233442

`C(A000026(n+1), n+1)`
-/

namespace A402591.P10039597788551233442
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000026 (n + 1)).toNat (n + 1)

end

end A402591.P10039597788551233442

namespace A402591

/-- `C(A000026(n+1), n+1)` -/
def P10039597788551233442.Spec : Prop :=
  ∀ n, (P10039597788551233442.a n : ℤ) = A402591 (n + 1)

end A402591

/-! ## A402591.P12747432469353368654

`C(A038387(n+1), n+1)`
-/

namespace A402591.P12747432469353368654
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A038387 (n + 1)).toNat (n + 1)

end

end A402591.P12747432469353368654

namespace A402591

/-- `C(A038387(n+1), n+1)` -/
def P12747432469353368654.Spec : Prop :=
  ∀ n, (P12747432469353368654.a n : ℤ) = A402591 (n + 1)

end A402591

/-! ## A402591.P4769169592806426229

`C(A038388(n+1), n+1)`
-/

namespace A402591.P4769169592806426229
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A038388 (n + 1)).toNat (n + 1)

end

end A402591.P4769169592806426229

namespace A402591

/-- `C(A038388(n+1), n+1)` -/
def P4769169592806426229.Spec : Prop :=
  ∀ n, (P4769169592806426229.a n : ℤ) = A402591 (n + 1)

end A402591

/-! ## A402591.P4461139634444960963

`C(A038389(n+1), n+1)`
-/

namespace A402591.P4461139634444960963
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A038389 (n + 1)).toNat (n + 1)

end

end A402591.P4461139634444960963

namespace A402591

/-- `C(A038389(n+1), n+1)` -/
def P4461139634444960963.Spec : Prop :=
  ∀ n, (P4461139634444960963.a n : ℤ) = A402591 (n + 1)

end A402591

/-! ## A402591.P14214964470514415755

`C(A279513(n+1), n+1)`
-/

namespace A402591.P14214964470514415755
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A279513 (n + 1)).toNat (n + 1)

end

end A402591.P14214964470514415755

namespace A402591

/-- `C(A279513(n+1), n+1)` -/
def P14214964470514415755.Spec : Prop :=
  ∀ n, (P14214964470514415755.a n : ℤ) = A402591 (n + 1)

end A402591

/-! ## A402591.P12171422056740332823

`C(A332713(n+1), n+1)`
-/

namespace A402591.P12171422056740332823
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A332713 (n + 1)).toNat (n + 1)

end

end A402591.P12171422056740332823

namespace A402591

/-- `C(A332713(n+1), n+1)` -/
def P12171422056740332823.Spec : Prop :=
  ∀ n, (P12171422056740332823.a n : ℤ) = A402591 (n + 1)

end A402591

/-!
# A402593: Record values in A394694, where A394694 is the number of occurrences of n in triangle A081493.

The programs for A402593, there is no canonical definition to state claims against.
-/

/-! ## A402593.P16025244145814517386

`A394694(A402592(n+1))`
-/

namespace A402593.P16025244145814517386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394694 (A402592 (n + 1)).toNat

end

end A402593.P16025244145814517386

/-!
# A402594: a(n) = 1 if n is a composite number whose least prime factor appears with multiplicity 1, otherwise 0.

The programs for A402594, the canonical program `A402594.P104152759653922967` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402594 has offset 1).

The definition of A402594 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A066247, A319710, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A402594.P104152759653922967

`A066247(n+1)-A319710(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A402594

/-- `A066247(n+1)-A319710(n+1)` -/
def P104152759653922967.Spec : Prop :=
  ∀ n, P104152759653922967.a n = A402594 (n + 1)

theorem P104152759653922967.correct : P104152759653922967.Spec := by
  intro n
  simp only [A402594, Nat.add_sub_cancel]

end A402594

/-! ## A402594.P11968236383201627279

`Δ[fp[A080364(n+1)]]`
-/

namespace A402594.P11968236383201627279
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080364 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A402594.P11968236383201627279

namespace A402594

/-- `Δ[fp[A080364(n+1)]]` -/
def P11968236383201627279.Spec : Prop :=
  ∀ n, P11968236383201627279.a n = A402594 (n + 1)

end A402594

/-! ## A402594.P17255069409711865968

`A014963(n+1)%A126773(n+1)`
-/

namespace A402594.P17255069409711865968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014963 (n + 1)) (A126773 (n + 1))

end

end A402594.P17255069409711865968

namespace A402594

/-- `A014963(n+1)%A126773(n+1)` -/
def P17255069409711865968.Spec : Prop :=
  ∀ n, P17255069409711865968.a n = A402594 (n + 1)

end A402594

/-! ## A402594.P16813595007091956787

`A014973(n+1)%A126773(n+1)`
-/

namespace A402594.P16813595007091956787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014973 (n + 1)) (A126773 (n + 1))

end

end A402594.P16813595007091956787

namespace A402594

/-- `A014973(n+1)%A126773(n+1)` -/
def P16813595007091956787.Spec : Prop :=
  ∀ n, P16813595007091956787.a n = A402594 (n + 1)

end A402594

/-! ## A402594.P402790548260551777

`A020500(n+1)%A126773(n+1)`
-/

namespace A402594.P402790548260551777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020500 (n + 1)) (A126773 (n + 1))

end

end A402594.P402790548260551777

namespace A402594

/-- `A020500(n+1)%A126773(n+1)` -/
def P402790548260551777.Spec : Prop :=
  ∀ n, P402790548260551777.a n = A402594 (n + 1)

end A402594

/-! ## A402594.P16970998891138725703

`A010051(A028233(n+1))-A010051(n+1)`
-/

namespace A402594.P16970998891138725703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A028233 (n + 1)).toNat - A010051 (n + 1)

end

end A402594.P16970998891138725703

namespace A402594

/-- `A010051(A028233(n+1))-A010051(n+1)` -/
def P16970998891138725703.Spec : Prop :=
  ∀ n, P16970998891138725703.a n = A402594 (n + 1)

end A402594

/-! ## A402594.P8097064243059833322

`A084114((n+1)/A032742(A032742(n+1)))`
-/

namespace A402594.P8097064243059833322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084114 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A032742 (A032742 (n + 1)).toNat : ℚ))).toNat

end

end A402594.P8097064243059833322

namespace A402594

/-- `A084114((n+1)/A032742(A032742(n+1)))` -/
def P8097064243059833322.Spec : Prop :=
  ∀ n, P8097064243059833322.a n = A402594 (n + 1)

end A402594

/-! ## A402594.P8716742781130678499

`A143731((n+1)/A032742(A032742(n+1)))`
-/

namespace A402594.P8716742781130678499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143731 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A032742 (A032742 (n + 1)).toNat : ℚ))).toNat

end

end A402594.P8716742781130678499

namespace A402594

/-- `A143731((n+1)/A032742(A032742(n+1)))` -/
def P8716742781130678499.Spec : Prop :=
  ∀ n, P8716742781130678499.a n = A402594 (n + 1)

end A402594

/-! ## A402594.P9203465818396247685

`A001221(n+1)-A001221(A130064(n+1))`
-/

namespace A402594.P9203465818396247685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) - A001221 (A130064 (n + 1)).toNat

end

end A402594.P9203465818396247685

namespace A402594

/-- `A001221(n+1)-A001221(A130064(n+1))` -/
def P9203465818396247685.Spec : Prop :=
  ∀ n, P9203465818396247685.a n = A402594 (n + 1)

end A402594

/-! ## A402594.P4547250637334531857

`A353493(A246277(A048671((n+1)²)))`
-/

namespace A402594.P4547250637334531857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353493 (A246277 (A048671 ((n + 1) ^ 2)).toNat).toNat

end

end A402594.P4547250637334531857

namespace A402594

/-- `A353493(A246277(A048671((n+1)²)))` -/
def P4547250637334531857.Spec : Prop :=
  ∀ n, P4547250637334531857.a n = A402594 (n + 1)

end A402594

/-!
# A402596: a(n) = 1 if n has no p^p-factors and its least prime factor appears with multiplicity 1, otherwise 0.

The programs for A402596, the canonical program `A402596.P12708198343144270654` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402596 has offset 1).

The definition of A402596 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402596.P12708198343144270654

`Δ[fp[A402597(n+1)]]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A402596

/-- `Δ[fp[A402597(n+1)]]` -/
def P12708198343144270654.Spec : Prop :=
  ∀ n, P12708198343144270654.a n = A402596 (n + 1)

theorem P12708198343144270654.correct : P12708198343144270654.Spec := by
  intro n
  simp only [A402596, Nat.add_sub_cancel]

end A402596

/-! ## A402596.P6225443281140427820

`A037912(A334027(n+1))`
-/

namespace A402596.P6225443281140427820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037912 (A334027 (n + 1)).toNat

end

end A402596.P6225443281140427820

namespace A402596

/-- `A037912(A334027(n+1))` -/
def P6225443281140427820.Spec : Prop :=
  ∀ n, P6225443281140427820.a n = A402596 (n + 1)

end A402596

/-! ## A402596.P2953300420685174417

`A086511(n+1)%A126773(n+1)`
-/

namespace A402596.P2953300420685174417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086511 (n + 1)) (A126773 (n + 1))

end

end A402596.P2953300420685174417

namespace A402596

/-- `A086511(n+1)%A126773(n+1)` -/
def P2953300420685174417.Spec : Prop :=
  ∀ n, P2953300420685174417.a n = A402596 (n + 1)

end A402596

/-! ## A402596.P6832777031037640394

`and(A023394(n+1), A246277(n+1))`
-/

namespace A402596.P6832777031037640394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A023394 (n + 1)) (A246277 (n + 1))

end

end A402596.P6832777031037640394

namespace A402596

/-- `and(A023394(n+1), A246277(n+1))` -/
def P6832777031037640394.Spec : Prop :=
  ∀ n, P6832777031037640394.a n = A402596 (n + 1)

end A402596

/-! ## A402596.P9040529153494283148

`and(A023394(n+1), A334033(n+1))`
-/

namespace A402596.P9040529153494283148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A023394 (n + 1)) (A334033 (n + 1))

end

end A402596.P9040529153494283148

namespace A402596

/-- `and(A023394(n+1), A334033(n+1))` -/
def P9040529153494283148.Spec : Prop :=
  ∀ n, P9040529153494283148.a n = A402596 (n + 1)

end A402596

/-!
# A402597: Numbers that have no p^p-factors and whose least prime factor appears with multiplicity 1.

The programs for A402597, the canonical program `A402597.P9879571306612895307` is in `Seq.B008.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402597 has offset 1).

The definition of A402597 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9143 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402597.P3468661113429955109

`filter[A344180(n), A402596(#)]`
-/

namespace A402597.P3468661113429955109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P3468661113429955109

namespace A402597

/-- `filter[A344180(n), A402596(#)]` -/
def P3468661113429955109.Spec : Prop :=
  ∀ n, P3468661113429955109.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P1028541522746486924

`filter[A048103(n+1), A402596(#)]`
-/

namespace A402597.P1028541522746486924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P1028541522746486924

namespace A402597

/-- `filter[A048103(n+1), A402596(#)]` -/
def P1028541522746486924.Spec : Prop :=
  ∀ n, P1028541522746486924.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P9879571306612895307

`∩[A048103(n+1), A247180(n+1)]`

The canonical program, it is in `Seq.B008.C001`.
-/

namespace A402597

/-- `∩[A048103(n+1), A247180(n+1)]` -/
def P9879571306612895307.Spec : Prop :=
  ∀ n, (P9879571306612895307.a n : ℤ) = A402597 (n + 1)

theorem P9879571306612895307.correct : P9879571306612895307.Spec := by
  intro n
  simp only [A402597, Nat.add_sub_cancel]

end A402597

/-! ## A402597.P8623003834334193778

`filter[A042968(n+1), A402596(#)]`
-/

namespace A402597.P8623003834334193778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042968 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P8623003834334193778

namespace A402597

/-- `filter[A042968(n+1), A402596(#)]` -/
def P8623003834334193778.Spec : Prop :=
  ∀ n, P8623003834334193778.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P4724860402984480549

`filter[A047592(n+1), A402596(#)]`
-/

namespace A402597.P4724860402984480549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047592 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P4724860402984480549

namespace A402597

/-- `filter[A047592(n+1), A402596(#)]` -/
def P4724860402984480549.Spec : Prop :=
  ∀ n, P4724860402984480549.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P10524358509089626420

`filter[A007916(n+1), A402596(#)]`
-/

namespace A402597.P10524358509089626420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007916 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P10524358509089626420

namespace A402597

/-- `filter[A007916(n+1), A402596(#)]` -/
def P10524358509089626420.Spec : Prop :=
  ∀ n, P10524358509089626420.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P10971241718557811052

`filter[A000037(n+1), A402596(#)]`
-/

namespace A402597.P10971241718557811052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P10971241718557811052

namespace A402597

/-- `filter[A000037(n+1), A402596(#)]` -/
def P10971241718557811052.Spec : Prop :=
  ∀ n, P10971241718557811052.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P15563964103996583456

`filter[A007412(n+1), A402596(#)]`
-/

namespace A402597.P15563964103996583456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007412 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P15563964103996583456

namespace A402597

/-- `filter[A007412(n+1), A402596(#)]` -/
def P15563964103996583456.Spec : Prop :=
  ∀ n, P15563964103996583456.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P7561447344861951195

`filter[A026185(n+1), A402596(#)]`
-/

namespace A402597.P7561447344861951195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P7561447344861951195

namespace A402597

/-- `filter[A026185(n+1), A402596(#)]` -/
def P7561447344861951195.Spec : Prop :=
  ∀ n, P7561447344861951195.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P18054520080908451340

`filter[A108922(n), A402596(#)]`
-/

namespace A402597.P18054520080908451340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108922 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P18054520080908451340

namespace A402597

/-- `filter[A108922(n), A402596(#)]` -/
def P18054520080908451340.Spec : Prop :=
  ∀ n, P18054520080908451340.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P18372805152999640051

`filter[A152271(n), A402596(#)]`
-/

namespace A402597.P18372805152999640051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P18372805152999640051

namespace A402597

/-- `filter[A152271(n), A402596(#)]` -/
def P18372805152999640051.Spec : Prop :=
  ∀ n, P18372805152999640051.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P10958502113192519332

`filter[A158416(n), A402596(#)]`
-/

namespace A402597.P10958502113192519332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P10958502113192519332

namespace A402597

/-- `filter[A158416(n), A402596(#)]` -/
def P10958502113192519332.Spec : Prop :=
  ∀ n, P10958502113192519332.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P14825894028248584232

`filter[A038459(n+1), A402596(#)]`
-/

namespace A402597.P14825894028248584232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P14825894028248584232

namespace A402597

/-- `filter[A038459(n+1), A402596(#)]` -/
def P14825894028248584232.Spec : Prop :=
  ∀ n, P14825894028248584232.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P8231586526274375173

`filter[A000463(n+1), A402596(#)]`
-/

namespace A402597.P8231586526274375173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P8231586526274375173

namespace A402597

/-- `filter[A000463(n+1), A402596(#)]` -/
def P8231586526274375173.Spec : Prop :=
  ∀ n, P8231586526274375173.a n = A402597 (n + 1)

end A402597

/-! ## A402597.P4902888040908002723

`filter[A056926(n+1), A402596(#)]`
-/

namespace A402597.P4902888040908002723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402597.P4902888040908002723

namespace A402597

/-- `filter[A056926(n+1), A402596(#)]` -/
def P4902888040908002723.Spec : Prop :=
  ∀ n, P4902888040908002723.a n = A402597 (n + 1)

end A402597

/-!
# A402598: a(n) = 1 if n is a multiple of A351568(n), otherwise 0, where A351568(n) is sum of the divisors of the largest unitary divisor of n that is a square.

The programs for A402598, there is no canonical definition to state claims against.
-/

/-! ## A402598.P15178388424929664909

`Δ[fp[A401070(n+1)]]`
-/

namespace A402598.P15178388424929664909
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401070 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A402598.P15178388424929664909

/-! ## A402598.P1241197059803124528

`A187074(A294105(n+1))`
-/

namespace A402598.P1241197059803124528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187074 (A294105 (n + 1)).toNat

end

end A402598.P1241197059803124528

/-! ## A402598.P13708768570843432856

`A072770(A294105(n+1))`
-/

namespace A402598.P13708768570843432856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072770 (A294105 (n + 1)).toNat

end

end A402598.P13708768570843432856

/-! ## A402598.P4690694492868298737

`A189206(A178649(n+1))`
-/

namespace A402598.P4690694492868298737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189206 (A178649 (n + 1)).toNat

end

end A402598.P4690694492868298737

/-! ## A402598.P15879739788522161453

`A275661(A364906(n+1))`
-/

namespace A402598.P15879739788522161453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275661 (A364906 (n + 1)).toNat

end

end A402598.P15879739788522161453

/-!
# A402599: Nonsquarefree numbers that have no p^p-factors and whose least prime factor appears with multiplicity 1.

The programs for A402599, the canonical program `A402599.P17757688943650933583` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A402599 has offset 1).

The definition of A402599 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4616 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A402599.P17757688943650933583

`∩[A371083(n+1), A400801(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A402599

/-- `∩[A371083(n+1), A400801(n+1)]` -/
def P17757688943650933583.Spec : Prop :=
  ∀ n, (P17757688943650933583.a n : ℤ) = A402599 (n + 1)

theorem P17757688943650933583.correct : P17757688943650933583.Spec := by
  intro n
  simp only [A402599, Nat.add_sub_cancel]

end A402599

/-! ## A402599.P5911169282685471384

`filter[A013929(n+1), A402596(#)]`
-/

namespace A402599.P5911169282685471384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P5911169282685471384

namespace A402599

/-- `filter[A013929(n+1), A402596(#)]` -/
def P5911169282685471384.Spec : Prop :=
  ∀ n, P5911169282685471384.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P6507807311273919650

`filter[A071365(n+1), A402596(#)]`
-/

namespace A402599.P6507807311273919650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071365 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P6507807311273919650

namespace A402599

/-- `filter[A071365(n+1), A402596(#)]` -/
def P6507807311273919650.Spec : Prop :=
  ∀ n, P6507807311273919650.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P4384757562988214851

`filter[A038838(n+1), A402596(#)]`
-/

namespace A402599.P4384757562988214851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P4384757562988214851

namespace A402599

/-- `filter[A038838(n+1), A402596(#)]` -/
def P4384757562988214851.Spec : Prop :=
  ∀ n, P4384757562988214851.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P6433224494936097150

`filter[A072904(n+1), A402596(#)]`
-/

namespace A402599.P6433224494936097150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P6433224494936097150

namespace A402599

/-- `filter[A072904(n+1), A402596(#)]` -/
def P6433224494936097150.Spec : Prop :=
  ∀ n, P6433224494936097150.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P14103601796512370715

`filter[A046790(n+1), A402596(#)]`
-/

namespace A402599.P14103601796512370715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046790 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P14103601796512370715

namespace A402599

/-- `filter[A046790(n+1), A402596(#)]` -/
def P14103601796512370715.Spec : Prop :=
  ∀ n, P14103601796512370715.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P8063232310982231994

`filter[A072903(n+1), A402596(#)]`
-/

namespace A402599.P8063232310982231994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P8063232310982231994

namespace A402599

/-- `filter[A072903(n+1), A402596(#)]` -/
def P8063232310982231994.Spec : Prop :=
  ∀ n, P8063232310982231994.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P6259362825291141509

`filter[A143720(n+1), A402596(#)]`
-/

namespace A402599.P6259362825291141509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143720 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P6259362825291141509

namespace A402599

/-- `filter[A143720(n+1), A402596(#)]` -/
def P6259362825291141509.Spec : Prop :=
  ∀ n, P6259362825291141509.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P11727088112621444092

`filter[A051144(n+1), A402596(#)]`
-/

namespace A402599.P11727088112621444092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051144 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P11727088112621444092

namespace A402599

/-- `filter[A051144(n+1), A402596(#)]` -/
def P11727088112621444092.Spec : Prop :=
  ∀ n, P11727088112621444092.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P6007453341950813361

`filter[A059404(n+1), A402596(#)]`
-/

namespace A402599.P6007453341950813361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059404 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P6007453341950813361

namespace A402599

/-- `filter[A059404(n+1), A402596(#)]` -/
def P6007453341950813361.Spec : Prop :=
  ∀ n, P6007453341950813361.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P16328259617772381739

`filter[A126706(n+1), A402596(#)]`
-/

namespace A402599.P16328259617772381739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P16328259617772381739

namespace A402599

/-- `filter[A126706(n+1), A402596(#)]` -/
def P16328259617772381739.Spec : Prop :=
  ∀ n, P16328259617772381739.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P18052365111945619504

`filter[A080756(n+1), A402596(#)]`
-/

namespace A402599.P18052365111945619504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080756 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P18052365111945619504

namespace A402599

/-- `filter[A080756(n+1), A402596(#)]` -/
def P18052365111945619504.Spec : Prop :=
  ∀ n, P18052365111945619504.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P2055081360626727051

`filter[A162966(n+1), A402596(#)]`
-/

namespace A402599.P2055081360626727051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P2055081360626727051

namespace A402599

/-- `filter[A162966(n+1), A402596(#)]` -/
def P2055081360626727051.Spec : Prop :=
  ∀ n, P2055081360626727051.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P10787518766590009687

`filter[A230542(n+1), A402596(#)]`
-/

namespace A402599.P10787518766590009687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230542 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P10787518766590009687

namespace A402599

/-- `filter[A230542(n+1), A402596(#)]` -/
def P10787518766590009687.Spec : Prop :=
  ∀ n, P10787518766590009687.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P3474872339377567091

`filter[A159836(n+1), A402596(#)]`
-/

namespace A402599.P3474872339377567091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159836 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A402599.P3474872339377567091

namespace A402599

/-- `filter[A159836(n+1), A402596(#)]` -/
def P3474872339377567091.Spec : Prop :=
  ∀ n, P3474872339377567091.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P4534530708848348109

`filter[A080364(n+1), A371084(#)]`
-/

namespace A402599.P4534530708848348109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080364 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A371084 (f1 j).toNat = 1) n)

end

end A402599.P4534530708848348109

namespace A402599

/-- `filter[A080364(n+1), A371084(#)]` -/
def P4534530708848348109.Spec : Prop :=
  ∀ n, P4534530708848348109.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P10048379601135540315

`∩[A080364(n+1), A371083(n+1)]`
-/

namespace A402599.P10048379601135540315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080364 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371083 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A402599.P10048379601135540315

namespace A402599

/-- `∩[A080364(n+1), A371083(n+1)]` -/
def P10048379601135540315.Spec : Prop :=
  ∀ n, (P10048379601135540315.a n : ℤ) = A402599 (n + 1)

end A402599

/-! ## A402599.P8127128567872268990

`filter[A402597(n+1), A087049(#)]`
-/

namespace A402599.P8127128567872268990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402597 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A402599.P8127128567872268990

namespace A402599

/-- `filter[A402597(n+1), A087049(#)]` -/
def P8127128567872268990.Spec : Prop :=
  ∀ n, P8127128567872268990.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P12657048173120398685

`filter[A402597(n+1), A353626(#)]`
-/

namespace A402599.P12657048173120398685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402597 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353626 (f1 j).toNat = 1) n)

end

end A402599.P12657048173120398685

namespace A402599

/-- `filter[A402597(n+1), A353626(#)]` -/
def P12657048173120398685.Spec : Prop :=
  ∀ n, P12657048173120398685.a n = A402599 (n + 1)

end A402599

/-! ## A402599.P4750054285928573154

`filter[A402597(n+1), A355447(#)]`
-/

namespace A402599.P4750054285928573154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402597 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A402599.P4750054285928573154

namespace A402599

/-- `filter[A402597(n+1), A355447(#)]` -/
def P4750054285928573154.Spec : Prop :=
  ∀ n, P4750054285928573154.a n = A402599 (n + 1)

end A402599

