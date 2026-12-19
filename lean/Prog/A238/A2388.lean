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
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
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
import Seq.B002.C006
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
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A238800: Unreduced numerators in triangle that leads to the Euler numbers A198631(n)/A006519(n+1).

The programs for A238800, there is no canonical definition to state claims against.
-/

/-! ## A238800.P2251770713516800948

`A113381(A184955(n))*A132460(n)`
-/

namespace A238800.P2251770713516800948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113381 (A184955 n).toNat * A132460 n

end

end A238800.P2251770713516800948

/-!
# A238801: Triangle T(n,k), read by rows, given by T(n,k) = C(n+1, k+1)*(1-(k mod 2)).

The programs for A238801, the canonical program `A238801.P1344822745636537481` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238801 has offset 0).

The definition of A238801 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n)+1, col(n)+1)*(1-col(n)%2)` (program `A238801.P1344822745636537481`, by `A238801.P1344822745636537481.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A238801.P1344822745636537481

`C(row(n)+1, col(n)+1)*(1-col(n)%2)`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238801

/-- `C(row(n)+1, col(n)+1)*(1-col(n)%2)` -/
def P1344822745636537481.Spec : Prop :=
  ∀ n, P1344822745636537481.a n = A238801 n

theorem P1344822745636537481.correct : P1344822745636537481.Spec := by
  intro n
  simp only [A238801]

end A238801

/-! ## A238801.P14329770075344643164

`2*T(n-1,k)+T(row(n)-2, col(n)-2)-T(n-2,k)` with `a(0)=1`
-/

namespace A238801.P14329770075344643164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUp a n + SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2) - SequenceMachineLib.triUp2 a n

end

end A238801.P14329770075344643164

namespace A238801

/-- `2*T(n-1,k)+T(row(n)-2, col(n)-2)-T(n-2,k)` -/
def P14329770075344643164.Spec : Prop :=
  ∀ n, P14329770075344643164.a n = A238801 n

end A238801

/-! ## A238801.P3112953586235287040

`C(row(n), col(n))+T(n-1,k)-T(n-1,k-1)` with `a(0)=1`
-/

namespace A238801.P3112953586235287040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) + (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A238801.P3112953586235287040

namespace A238801

/-- `C(row(n), col(n))+T(n-1,k)-T(n-1,k-1)` -/
def P3112953586235287040.Spec : Prop :=
  ∀ n, P3112953586235287040.a n = A238801 n

end A238801

/-! ## A238801.P12966190126825540112

`C(row(n), col(n))-(T(n-1,k-1)-T(n-1,k))` with `a(0)=1`
-/

namespace A238801.P12966190126825540112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A238801.P12966190126825540112

namespace A238801

/-- `C(row(n), col(n))-(T(n-1,k-1)-T(n-1,k))` -/
def P12966190126825540112.Spec : Prop :=
  ∀ n, P12966190126825540112.a n = A238801 n

end A238801

/-! ## A238801.P18116440014040195897

`C(row(n)+1, col(n)+1)*(1-(-1)^(col(n)+1))/2`
-/

namespace A238801.P18116440014040195897
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (SequenceMachineLib.triRow n + 1) (SequenceMachineLib.triCol n + 1) : ℤ) * (1 - (-1) ^ (SequenceMachineLib.triCol n + 1)) : ℚ) / 2

end

end A238801.P18116440014040195897

namespace A238801

/-- `C(row(n)+1, col(n)+1)*(1-(-1)^(col(n)+1))/2` -/
def P18116440014040195897.Spec : Prop :=
  ∀ n, P18116440014040195897.a n = (A238801 n : ℚ)

end A238801

/-! ## A238801.P9168742769461867770

`abs(A095704(n+1))`
-/

namespace A238801.P9168742769461867770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A095704 (n + 1)|

end

end A238801.P9168742769461867770

namespace A238801

/-- `abs(A095704(n+1))` -/
def P9168742769461867770.Spec : Prop :=
  ∀ n, P9168742769461867770.a n = A238801 n

end A238801

/-! ## A238801.P8398998599003051416

`A007318(n)+T(n-1,k)-T(n-1,k-1)` with `a(0)=1`
-/

namespace A238801.P8398998599003051416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007318 n + (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A238801.P8398998599003051416

namespace A238801

/-- `A007318(n)+T(n-1,k)-T(n-1,k-1)` -/
def P8398998599003051416.Spec : Prop :=
  ∀ n, P8398998599003051416.a n = A238801 n

end A238801

/-! ## A238801.P5748321470648543379

`abs(A130595(n))+T(n-1,k)-T(n-1,k-1)` with `a(0)=1`
-/

namespace A238801.P5748321470648543379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |A130595 n| + (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A238801.P5748321470648543379

namespace A238801

/-- `abs(A130595(n))+T(n-1,k)-T(n-1,k-1)` -/
def P5748321470648543379.Spec : Prop :=
  ∀ n, P5748321470648543379.a n = A238801 n

end A238801

/-! ## A238801.P9563649529238859150

`abs(A154926(n+1))+T(n-1,k)-T(n-1,k-1)` with `a(0)=1`
-/

namespace A238801.P9563649529238859150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |A154926 (n + 1)| + (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A238801.P9563649529238859150

namespace A238801

/-- `abs(A154926(n+1))+T(n-1,k)-T(n-1,k-1)` -/
def P9563649529238859150.Spec : Prop :=
  ∀ n, P9563649529238859150.a n = A238801 n

end A238801

/-! ## A238801.P11797872732363751215

`A133804(n)*A376583(n+1)`
-/

namespace A238801.P11797872732363751215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133804 n * A376583 (n + 1)

end

end A238801.P11797872732363751215

namespace A238801

/-- `A133804(n)*A376583(n+1)` -/
def P11797872732363751215.Spec : Prop :=
  ∀ n, P11797872732363751215.a n = A238801 n

end A238801

/-! ## A238801.P17196632131499367964

`A133807(n)*A376583(n+1)`
-/

namespace A238801.P17196632131499367964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133807 n * A376583 (n + 1)

end

end A238801.P17196632131499367964

namespace A238801

/-- `A133807(n)*A376583(n+1)` -/
def P17196632131499367964.Spec : Prop :=
  ∀ n, P17196632131499367964.a n = A238801 n

end A238801

/-! ## A238801.P7998871735047551727

`A135278(n)*A376583(n+1)`
-/

namespace A238801.P7998871735047551727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135278 n * A376583 (n + 1)

end

end A238801.P7998871735047551727

namespace A238801

/-- `A135278(n)*A376583(n+1)` -/
def P7998871735047551727.Spec : Prop :=
  ∀ n, P7998871735047551727.a n = A238801 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7998871735047551727.correct : P7998871735047551727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238801] [A238801.P7998871735047551727.a, A238801.P1344822745636537481.a] [A135278, A135278.P15294612270063548765.a, A376583, A376583.P3078053738808332107.a, A000035, A000035.P2023072528413494694.a, A002260, A002260.P9170571874073898642.a]

end A238801

/-! ## A238801.P14074974649696212926

`(1-A060510(n))*A135278(n)`
-/

namespace A238801.P14074974649696212926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A060510 n) * A135278 n

end

end A238801.P14074974649696212926

namespace A238801

/-- `(1-A060510(n))*A135278(n)` -/
def P14074974649696212926.Spec : Prop :=
  ∀ n, P14074974649696212926.a n = A238801 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14074974649696212926.correct : P14074974649696212926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238801] [A238801.P14074974649696212926.a, A238801.P1344822745636537481.a] [A060510, A060510.P4619639518901930436.a, A135278, A135278.P15294612270063548765.a, A002262, A002262.P17823619022233514403.a]

end A238801

/-! ## A238801.P12479106488582408875

`gcd(A000038(n), A095704(n+1))`
-/

namespace A238801.P12479106488582408875
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A095704 (n + 1))

end

end A238801.P12479106488582408875

namespace A238801

/-- `gcd(A000038(n), A095704(n+1))` -/
def P12479106488582408875.Spec : Prop :=
  ∀ n, (P12479106488582408875.a n : ℤ) = A238801 n

end A238801

/-! ## A238801.P15149285688988398870

`lcm(A020985(n), A095704(n+1))`
-/

namespace A238801.P15149285688988398870
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A095704 (n + 1))

end

end A238801.P15149285688988398870

namespace A238801

/-- `lcm(A020985(n), A095704(n+1))` -/
def P15149285688988398870.Spec : Prop :=
  ∀ n, (P15149285688988398870.a n : ℤ) = A238801 n

end A238801

/-! ## A238801.P9937823647176229841

`A133084(n+1)*A376583(n+1)`
-/

namespace A238801.P9937823647176229841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133084 (n + 1) * A376583 (n + 1)

end

end A238801.P9937823647176229841

namespace A238801

/-- `A133084(n+1)*A376583(n+1)` -/
def P9937823647176229841.Spec : Prop :=
  ∀ n, P9937823647176229841.a n = A238801 n

end A238801

/-! ## A238801.P15246859668748314829

`and(1, A002260(n+1))*A074909(n+1)`
-/

namespace A238801.P15246859668748314829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A002260 (n + 1)) * A074909 (n + 1)

end

end A238801.P15246859668748314829

namespace A238801

/-- `and(1, A002260(n+1))*A074909(n+1)` -/
def P15246859668748314829.Spec : Prop :=
  ∀ n, P15246859668748314829.a n = A238801 n

end A238801

/-! ## A238801.P16056899817245262756

`A059841(A002262(n))*A135278(n)`
-/

namespace A238801.P16056899817245262756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A002262 n).toNat * A135278 n

end

end A238801.P16056899817245262756

namespace A238801

/-- `A059841(A002262(n))*A135278(n)` -/
def P16056899817245262756.Spec : Prop :=
  ∀ n, P16056899817245262756.a n = A238801 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16056899817245262756.correct : P16056899817245262756.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238801] [A238801.P16056899817245262756.a, A238801.P1344822745636537481.a] [A002262, A002262.P17823619022233514403.a, A059841, A059841.P7264174615531153985.a, A135278, A135278.P15294612270063548765.a]

end A238801

/-! ## A238801.P6013808278753972335

`A000035(A002260(n+1))*A135278(n)`
-/

namespace A238801.P6013808278753972335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A002260 (n + 1)).toNat * A135278 n

end

end A238801.P6013808278753972335

namespace A238801

/-- `A000035(A002260(n+1))*A135278(n)` -/
def P6013808278753972335.Spec : Prop :=
  ∀ n, P6013808278753972335.a n = A238801 n

end A238801

/-! ## A238801.P16839766392988855586

`A131047(A038722(n+1))`
-/

namespace A238801.P16839766392988855586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131047 (A038722 (n + 1)).toNat

end

end A238801.P16839766392988855586

namespace A238801

/-- `A131047(A038722(n+1))` -/
def P16839766392988855586.Spec : Prop :=
  ∀ n, P16839766392988855586.a n = A238801 n

end A238801

/-!
# A238802: Number T(n,k) of standard Young tableaux with n cells where k is the length of the maximal consecutive sequence 1,2,...,k in the first column; triangle T(n,k), n>=0, 0<=k<=n, read by rows.

The programs for A238802, there is no canonical definition to state claims against.
-/

/-! ## A238802.P1778096892950359790

`A008326(n+2)-A165490(A135302(n))`
-/

namespace A238802.P1778096892950359790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008326 (n + 2) - A165490 (A135302 n).toNat

end

end A238802.P1778096892950359790

/-! ## A238802.P10062588379570468715

`A163352(A106234(n+1)²)`
-/

namespace A238802.P10062588379570468715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163352 (A106234 (n + 1) ^ 2).toNat

end

end A238802.P10062588379570468715

/-! ## A238802.P12910420142824202594

`A003056(A046923(A281446(n))²)`
-/

namespace A238802.P12910420142824202594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A046923 (A281446 n).toNat ^ 2).toNat

end

end A238802.P12910420142824202594

/-! ## A238802.P10672369833845133321

`A287822(n)-A281441(A330942(n))`
-/

namespace A238802.P10672369833845133321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287822 n - A281441 (A330942 n).toNat

end

end A238802.P10672369833845133321

/-! ## A238802.P15997076799742299101

`A097576(A109971(n))`
-/

namespace A238802.P15997076799742299101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097576 (A109971 n).toNat

end

end A238802.P15997076799742299101

/-!
# A238803: Number of ballot sequences of length 2n with exactly n fixed points.

The programs for A238803, the canonical program `A238803.P962036235110261935` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238803 has offset 0).

The definition of A238803 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238803.P962036235110261935

`((2*n-1)*a(n-1)+n*(n-2)*a(n-2))/(n-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238803

/-- `((2*n-1)*a(n-1)+n*(n-2)*a(n-2))/(n-1)` -/
def P962036235110261935.Spec : Prop :=
  ∀ n, P962036235110261935.a n = (A238803 n : ℚ)

end A238803

/-! ## A238803.P17088291608957983739

`A238802(C(2*n+1, 2)+n)`
-/

namespace A238803.P17088291608957983739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238802 (Nat.choose (2 * n + 1) 2 + n)

end

end A238803.P17088291608957983739

namespace A238803

/-- `A238802(C(2*n+1, 2)+n)` -/
def P17088291608957983739.Spec : Prop :=
  ∀ n, P17088291608957983739.a n = A238803 n

end A238803

/-! ## A238803.P7706133667153550774

`Δ[floor(A027412(n)/2)]`
-/

namespace A238803.P7706133667153550774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A027412 n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A238803.P7706133667153550774

namespace A238803

/-- `Δ[floor(A027412(n)/2)]` -/
def P7706133667153550774.Spec : Prop :=
  ∀ n, P7706133667153550774.a n = A238803 n

end A238803

/-! ## A238803.P3570671676230150587

`abs(Δ[A005425(abs(1-n))])`
-/

namespace A238803.P3570671676230150587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005425 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A238803.P3570671676230150587

namespace A238803

/-- `abs(Δ[A005425(abs(1-n))])` -/
def P3570671676230150587.Spec : Prop :=
  ∀ n, P3570671676230150587.a n = A238803 n

end A238803

/-! ## A238803.P3189205928066069203

`Δ[A027412(n)]/A040000(n)`
-/

namespace A238803.P3189205928066069203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027412 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A040000 n : ℚ)

end

end A238803.P3189205928066069203

namespace A238803

/-- `Δ[A027412(n)]/A040000(n)` -/
def P3189205928066069203.Spec : Prop :=
  ∀ n, P3189205928066069203.a n = (A238803 n : ℚ)

end A238803

/-! ## A238803.P5939182522147682421

`Δ[A027412(n)]/(A057427(n)+1)`
-/

namespace A238803.P5939182522147682421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027412 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A057427 n + 1 : ℚ)

end

end A238803.P5939182522147682421

namespace A238803

/-- `Δ[A027412(n)]/(A057427(n)+1)` -/
def P5939182522147682421.Spec : Prop :=
  ∀ n, P5939182522147682421.a n = (A238803 n : ℚ)

end A238803

/-! ## A238803.P4543618897107232746

`Δ[A027412(n)]/A040001(2*n)`
-/

namespace A238803.P4543618897107232746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027412 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A040001 (2 * n) : ℚ)

end

end A238803.P4543618897107232746

namespace A238803

/-- `Δ[A027412(n)]/A040001(2*n)` -/
def P4543618897107232746.Spec : Prop :=
  ∀ n, P4543618897107232746.a n = (A238803 n : ℚ)

end A238803

/-!
# A238804: Powers in a variant of Ramanujan's wrong identity for prime number partitions.

The programs for A238804, there is no canonical definition to state claims against.
-/

/-! ## A238804.P16814498143775070140

`lt[A274183(n), A274196(A274200(n+5))]`
-/

namespace A238804.P16814498143775070140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274183 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274196 (A274200 (n + 5)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A238804.P16814498143775070140

/-!
# A238805: Number of n X n 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of the elements above it, modulo 3.

The programs for A238805, there is no canonical definition to state claims against.
-/

/-! ## A238805.P3687249027880357689

`A238812(∑[4*n]+1)`
-/

namespace A238805.P3687249027880357689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238812 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A238805.P3687249027880357689

/-! ## A238805.P610743424937320174

`record[A003982(n)*A238812(n+1)]`
-/

namespace A238805.P610743424937320174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A238812 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238805.P610743424937320174

/-!
# A238806: Number of n X 2 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of the sum of elements above it, modulo 3.

The programs for A238806, the canonical program `A238806.P17536547482920335057` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238806 has offset 1).

The definition of A238806 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238806.P17536547482920335057

`ogf((3-4x+x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238806

/-- `ogf((3-4x+x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P17536547482920335057.Spec : Prop :=
  ∀ n, P17536547482920335057.a n = A238806 (n + 1)

theorem P17536547482920335057.correct : P17536547482920335057.Spec := by
  intro n
  simp only [A238806, Nat.add_sub_cancel]

end A238806

/-! ## A238806.P18083077747119519552

`1/6*(n+1)^3+23/6*(n+1)-1`
-/

namespace A238806.P18083077747119519552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 6 * ((n + 1) ^ 3 : ℚ) + (23 : ℚ) / 6 * (n + 1 : ℚ) - 1

end

end A238806.P18083077747119519552

namespace A238806

/-- `1/6*(n+1)^3+23/6*(n+1)-1` -/
def P18083077747119519552.Spec : Prop :=
  ∀ n, P18083077747119519552.a n = (A238806 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18083077747119519552.correct : P18083077747119519552.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238806, Nat.add_sub_cancel, A238806.P18083077747119519552.a, A238806.P17536547482920335057.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A238806

/-! ## A238806.P12795713981698438303

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=3, a(1)=8, a(2)=15, a(3)=25`
-/

namespace A238806.P12795713981698438303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8, 15, 25] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A238806.P12795713981698438303

namespace A238806

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P12795713981698438303.Spec : Prop :=
  ∀ n, P12795713981698438303.a n = A238806 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12795713981698438303.correct : P12795713981698438303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238806, Nat.add_sub_cancel, A238806.P12795713981698438303.a, A238806.P17536547482920335057.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A238806

/-! ## A238806.P2598092523092314373

`∑[ceil(∑[acot(n)²+n])]`
-/

namespace A238806.P2598092523092314373
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (n : ℝ) ^ 2 + (n : ℝ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f2 j⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238806.P2598092523092314373

namespace A238806

/-- `∑[ceil(∑[acot(n)²+n])]` -/
def P2598092523092314373.Spec : Prop :=
  ∀ n, P2598092523092314373.a n = A238806 (n + 1)

end A238806

/-! ## A238806.P4895770448065896297

`row(C(∑[∑[n]+4], 2))`
-/

namespace A238806.P4895770448065896297
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2)

end

end A238806.P4895770448065896297

namespace A238806

/-- `row(C(∑[∑[n]+4], 2))` -/
def P4895770448065896297.Spec : Prop :=
  ∀ n, (P4895770448065896297.a n : ℤ) = A238806 (n + 1)

end A238806

/-! ## A238806.P12293105607557274226

`∑[∑[C(3, n+2)+n]]`
-/

namespace A238806.P12293105607557274226
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (n + 2) + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238806.P12293105607557274226

namespace A238806

/-- `∑[∑[C(3, n+2)+n]]` -/
def P12293105607557274226.Spec : Prop :=
  ∀ n, (P12293105607557274226.a n : ℤ) = A238806 (n + 1)

end A238806

/-! ## A238806.P8821371787770308700

`∑[∑[round(acot(n)+n)]+1]`
-/

namespace A238806.P8821371787770308700
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238806.P8821371787770308700

namespace A238806

/-- `∑[∑[round(acot(n)+n)]+1]` -/
def P8821371787770308700.Spec : Prop :=
  ∀ n, P8821371787770308700.a n = A238806 (n + 1)

end A238806

/-! ## A238806.P352956640807103414

`∑[∑[floor(2*acot(n)+n)]]`
-/

namespace A238806.P352956640807103414
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238806.P352956640807103414

namespace A238806

/-- `∑[∑[floor(2*acot(n)+n)]]` -/
def P352956640807103414.Spec : Prop :=
  ∀ n, P352956640807103414.a n = A238806 (n + 1)

end A238806

/-! ## A238806.P6119829496189278487

`n-∑[a(n-1)-n]` with `a(0)=-3`
-/

namespace A238806.P6119829496189278487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-3] fun n f1 =>
  f1 (n - 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238806.P6119829496189278487

namespace A238806

/-- `n-∑[a(n-1)-n]` -/
def P6119829496189278487.Spec : Prop :=
  ∀ n, P6119829496189278487.a n = A238806 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P6119829496189278487.correct : P6119829496189278487.Spec := by
  sequence_tactic Tactics.offset_window_closers [A238806] [A238806.P6119829496189278487.f1, A238806.P6119829496189278487.a, A238806.P17536547482920335057.a] []

end A238806

/-! ## A238806.P13256871481001511044

`a(n-2)+n²+8` with `a(0)=3, a(1)=8`
-/

namespace A238806.P13256871481001511044
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 8] fun n a =>
  a (n - 2) + n ^ 2 + 8

end

end A238806.P13256871481001511044

namespace A238806

/-- `a(n-2)+n²+8` -/
def P13256871481001511044.Spec : Prop :=
  ∀ n, (P13256871481001511044.a n : ℤ) = A238806 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13256871481001511044.correct : P13256871481001511044.Spec := by
  sequence_tactic Tactics.keepers_merged [A238806] [A238806.P13256871481001511044.a, A238806.P17536547482920335057.a] []

end A238806

/-! ## A238806.P961838900480901061

`∑[(∑[n]+1)%(n+1)²+3]`
-/

namespace A238806.P961838900480901061
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j + 1) % (n + 1) ^ 2 + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238806.P961838900480901061

namespace A238806

/-- `∑[(∑[n]+1)%(n+1)²+3]` -/
def P961838900480901061.Spec : Prop :=
  ∀ n, (P961838900480901061.a n : ℤ) = A238806 (n + 1)

end A238806

/-! ## A238806.P10754529832281708743

`abs(2-abs(C(n+4, 3)+1-n²))`
-/

namespace A238806.P10754529832281708743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 - |(Nat.choose (n + 4) 3 + 1 : ℤ) - (n ^ 2 : ℤ)|)|

end

end A238806.P10754529832281708743

namespace A238806

/-- `abs(2-abs(C(n+4, 3)+1-n²))` -/
def P10754529832281708743.Spec : Prop :=
  ∀ n, P10754529832281708743.a n = A238806 (n + 1)

end A238806

/-! ## A238806.P831349122372688252

`Δ[C(n+2, 4)+n*(2*n+1)]`
-/

namespace A238806.P831349122372688252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 4 + n * (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A238806.P831349122372688252

namespace A238806

/-- `Δ[C(n+2, 4)+n*(2*n+1)]` -/
def P831349122372688252.Spec : Prop :=
  ∀ n, P831349122372688252.a n = A238806 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P831349122372688252.correct : P831349122372688252.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238806, Nat.add_sub_cancel, A238806.P831349122372688252.f1, A238806.P831349122372688252.a, A238806.P17536547482920335057.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A238806

/-! ## A238806.P4323372311763318272

`2*a(n-1)+n-a(n-2)` with `a(0)=3, a(1)=8`
-/

namespace A238806.P4323372311763318272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  2 * a (n - 1) + (n : ℤ) - a (n - 2)

end

end A238806.P4323372311763318272

namespace A238806

/-- `2*a(n-1)+n-a(n-2)` -/
def P4323372311763318272.Spec : Prop :=
  ∀ n, P4323372311763318272.a n = A238806 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4323372311763318272.correct : P4323372311763318272.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238806, Nat.add_sub_cancel, A238806.P4323372311763318272.a, A238806.P17536547482920335057.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A238806

/-! ## A238806.P7878681224041244780

`∑[A133263(n)+2]`
-/

namespace A238806.P7878681224041244780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133263 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238806.P7878681224041244780

namespace A238806

/-- `∑[A133263(n)+2]` -/
def P7878681224041244780.Spec : Prop :=
  ∀ n, P7878681224041244780.a n = A238806 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7878681224041244780.correct : P7878681224041244780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238806] [A238806.P7878681224041244780.f1, A238806.P7878681224041244780.a, A238806.P17536547482920335057.a] [A133263, A133263.P2239587293626440969.a]

end A238806

/-! ## A238806.P10779397038161128544

`Δ[A227161(n)+n²]`
-/

namespace A238806.P10779397038161128544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227161 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A238806.P10779397038161128544

namespace A238806

/-- `Δ[A227161(n)+n²]` -/
def P10779397038161128544.Spec : Prop :=
  ∀ n, P10779397038161128544.a n = A238806 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P10779397038161128544.correct : P10779397038161128544.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238806, Nat.add_sub_cancel, A238806.P10779397038161128544.f1, A238806.P10779397038161128544.a, A238806.P17536547482920335057.a, A227161, A227161.P16716399350339259251.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [3, -4, 1, 1] [1, -4, 6, -4, 1] [1, -5, 10, -10, 5, -1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, -2, 3, -2, 1] [1, -5, 10, -10, 5, -1] [1, -4, 6, -4, 1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, -2, 3, -2, 1] [1, -5, 10, -10, 5, -1] [1, -4, 6, -4, 1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238806

/-! ## A238806.P12835397240331532627

`Δ[A318054(n)+n²]`
-/

namespace A238806.P12835397240331532627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318054 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A238806.P12835397240331532627

namespace A238806

/-- `Δ[A318054(n)+n²]` -/
def P12835397240331532627.Spec : Prop :=
  ∀ n, P12835397240331532627.a n = A238806 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12835397240331532627.correct : P12835397240331532627.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238806, Nat.add_sub_cancel, A238806.P12835397240331532627.f1, A238806.P12835397240331532627.a, A238806.P17536547482920335057.a, A318054, A318054.P2618741877506832120.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [3, -4, 1, 1] [1, -4, 6, -4, 1] [1, -5, 10, -10, 5, -1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238806

/-! ## A238806.P2711325299817896795

`∑[A238531(n+1)+2]`
-/

namespace A238806.P2711325299817896795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238531 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238806.P2711325299817896795

namespace A238806

/-- `∑[A238531(n+1)+2]` -/
def P2711325299817896795.Spec : Prop :=
  ∀ n, P2711325299817896795.a n = A238806 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P2711325299817896795.correct : P2711325299817896795.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238806, Nat.add_sub_cancel, A238806.P2711325299817896795.f1, A238806.P2711325299817896795.a, A238806.P17536547482920335057.a, A238531, A238531.P13514544259633971617.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [3, -4, 1, 1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -2, 3, -2, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238806

/-!
# A238807: Number of n X 3 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of the sum of elements above it, modulo 3.

The programs for A238807, the canonical program `A238807.P14907391520541504710` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238807 has offset 1).

The definition of A238807 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238807.P14907391520541504710

`ogf((4-13x+27x^2-43x^3+51x^4-41x^5+27x^6-16x^7+6x^8)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238807

/-- `ogf((4-13x+27x^2-43x^3+51x^4-41x^5+27x^6-16x^7+6x^8)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P14907391520541504710.Spec : Prop :=
  ∀ n, P14907391520541504710.a n = A238807 (n + 1)

theorem P14907391520541504710.correct : P14907391520541504710.Spec := by
  intro n
  simp only [A238807, Nat.add_sub_cancel]

end A238807

/-! ## A238807.P9388250286364543087

`A238812(∑[n+2]+4)`
-/

namespace A238807.P9388250286364543087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238812 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A238807.P9388250286364543087

namespace A238807

/-- `A238812(∑[n+2]+4)` -/
def P9388250286364543087.Spec : Prop :=
  ∀ n, P9388250286364543087.a n = A238807 (n + 1)

end A238807

/-!
# A238808: Number of n X 4 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of the sum of elements above it, modulo 3.

The programs for A238808, there is no canonical definition to state claims against.
-/

/-! ## A238808.P16434025331373279931

`A238812(∑[n+3]+7)`
-/

namespace A238808.P16434025331373279931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238812 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A238808.P16434025331373279931

/-!
# A238809: Number of n X 5 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of the sum of elements above it, modulo 3.

The programs for A238809, there is no canonical definition to state claims against.
-/

/-! ## A238809.P9658096153436270711

`A238812(A374005(n+1))`
-/

namespace A238809.P9658096153436270711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238812 (A374005 (n + 1)).toNat

end

end A238809.P9658096153436270711

/-!
# A238810: Number of nX6 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of the sum of elements above it, modulo 3.

The programs for A238810, there is no canonical definition to state claims against.
-/

/-! ## A238810.P4849461441022647918

`A238812(A374007(n+1))`
-/

namespace A238810.P4849461441022647918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238812 (A374007 (n + 1)).toNat

end

end A238810.P4849461441022647918

/-!
# A238811: Number of nX7 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of the sum of elements above it, modulo 3.

The programs for A238811, there is no canonical definition to state claims against.
-/

/-! ## A238811.P12282721709940955417

`A238812(A374008(n+1))`
-/

namespace A238811.P12282721709940955417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238812 (A374008 (n + 1)).toNat

end

end A238811.P12282721709940955417

/-!
# A238812: T(n,k)=Number of nXk 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of the elements above it, modulo 3.

The programs for A238812, there is no canonical definition to state claims against.
-/

/-! ## A238812.P11207715826126570436

`A115009(n)+A077168(A068045(n))`
-/

namespace A238812.P11207715826126570436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115009 n + A077168 (A068045 n).toNat

end

end A238812.P11207715826126570436

/-! ## A238812.P1292010124965429687

`A198462(A091044(n+1))`
-/

namespace A238812.P1292010124965429687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198462 (A091044 (n + 1)).toNat

end

end A238812.P1292010124965429687

/-! ## A238812.P12089846648919493912

`A256221(A227269(n+1))`
-/

namespace A238812.P12089846648919493912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256221 (A227269 (n + 1)).toNat

end

end A238812.P12089846648919493912

/-! ## A238812.P15028886517785116462

`A360010(A184129(n+1))`
-/

namespace A238812.P15028886517785116462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360010 (A184129 (n + 1)).toNat

end

end A238812.P15028886517785116462

/-! ## A238812.P5924232560803085765

`A195932(A135835(n+1))+1`
-/

namespace A238812.P5924232560803085765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195932 (A135835 (n + 1)).toNat + 1

end

end A238812.P5924232560803085765

/-!
# A238813: Numerators of the coefficients of Euler-Ramanujan's harmonic number expansion into negative powers of a triangular number.

The programs for A238813, there is no canonical definition to state claims against.
-/

/-! ## A238813.P15903872668876321782

`1-A317839(∏[n+2]+n)`
-/

namespace A238813.P15903872668876321782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A317839 (∏ j ∈ Finset.range (n + 1), f1 j + n)

end

end A238813.P15903872668876321782

/-! ## A238813.P5299829634681016414

`(-1)^n-A161680(A051117(n))`
-/

namespace A238813.P5299829634681016414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n - A161680 (A051117 n).toNat

end

end A238813.P5299829634681016414

/-!
# A238814: Primes p with prime(p) - p + 1 and prime(q) - q + 1 both prime, where q is the first prime after p.

The programs for A238814, there is no canonical definition to state claims against.
-/

/-! ## A238814.P18293364342787577268

`∩[A234695(n+1), A064989(A234695(n+1))]`
-/

namespace A238814.P18293364342787577268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234695 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A234695 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238814.P18293364342787577268

/-! ## A238814.P6902216937510472848

`p?[Δ[A234852(n+1)]*A234695(n+1)]`
-/

namespace A238814.P6902216937510472848
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234852 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A234695 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A238814.P6902216937510472848

/-! ## A238814.P17158063222181603436

`∩[A234695(n+1), A175787(A234852(n+1))]`
-/

namespace A238814.P17158063222181603436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234695 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (A234852 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238814.P17158063222181603436

/-! ## A238814.P13345902272314713522

`∩[A234851(n+1), A175787(A234852(n+1))]`
-/

namespace A238814.P13345902272314713522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234851 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (A234852 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238814.P13345902272314713522

/-!
# A238815: Number of prime powers p^k (k >= 0) (A000961) <= 10^n.

The programs for A238815, there is no canonical definition to state claims against.
-/

/-! ## A238815.P15405343616954718169

`A076048(n)+A006880(n)`
-/

namespace A238815.P15405343616954718169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076048 n + A006880 n

end

end A238815.P15405343616954718169

/-! ## A238815.P10123194486341205866

`A076048(n)+∑[A006879(n)]`
-/

namespace A238815.P10123194486341205866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006879 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076048 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238815.P10123194486341205866

/-! ## A238815.P9124638886976584664

`A090226(n+1)+A076048(n)-1`
-/

namespace A238815.P9124638886976584664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090226 (n + 1) + (A076048 n - 1)

end

end A238815.P9124638886976584664

/-! ## A238815.P16791187255247177874

`A122121(2*n)+A076048(n)`
-/

namespace A238815.P16791187255247177874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122121 (2 * n) + A076048 n

end

end A238815.P16791187255247177874

/-!
# A238816: Number of Hamiltonian cycles on 2n X 2n grid with at least the symmetry of reflection in an axis.

The programs for A238816, there is no canonical definition to state claims against.
-/

/-! ## A238816.P6196184973306565915

`A238818(n+1)+2*A237429(n+1)`
-/

namespace A238816.P6196184973306565915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238818 (n + 1) + 2 * A237429 (n + 1)

end

end A238816.P6196184973306565915

/-! ## A238816.P9600437637379583252

`A238818(n+1)+2*(A227257(n+1)-A237430(n+1))`
-/

namespace A238816.P9600437637379583252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238818 (n + 1) + 2 * (A227257 (n + 1) - A237430 (n + 1))

end

end A238816.P9600437637379583252

/-! ## A238816.P2327194888979397226

`A227257(n+1)-A237430(n+1)+A238818(n+1)+A237429(n+1)`
-/

namespace A238816.P2327194888979397226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227257 (n + 1) - A237430 (n + 1) + (A238818 (n + 1) + A237429 (n + 1))

end

end A238816.P2327194888979397226

/-!
# A238818: Number of Hamiltonian cycles on 2n X 2n grid with at least the symmetries of two reflections and 180-degree rotation.

The programs for A238818, there is no canonical definition to state claims against.
-/

/-! ## A238818.P8511903311993105800

`A000007(n)+2*A237431(n+1)`
-/

namespace A238818.P8511903311993105800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + 2 * A237431 (n + 1)

end

end A238818.P8511903311993105800

/-! ## A238818.P13054655551717386943

`A014376(n)+2*A237431(n+1)`
-/

namespace A238818.P13054655551717386943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014376 n + 2 * A237431 (n + 1)

end

end A238818.P13054655551717386943

/-! ## A238818.P16784828643226816842

`A238816(n+1)-2*A237429(n+1)`
-/

namespace A238818.P16784828643226816842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238816 (n + 1) - 2 * A237429 (n + 1)

end

end A238818.P16784828643226816842

/-! ## A238818.P6381516391090094235

`or(A111373(n), A237431(n+1))*A040000(n)`
-/

namespace A238818.P6381516391090094235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A111373 n) (A237431 (n + 1)) * A040000 n

end

end A238818.P6381516391090094235

/-! ## A238818.P10591385161178909623

`A238816(n+1)-2*(A227257(n+1)-A237430(n+1))`
-/

namespace A238818.P10591385161178909623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238816 (n + 1) - 2 * (A227257 (n + 1) - A237430 (n + 1))

end

end A238818.P10591385161178909623

/-!
# A238819: Number of Hamiltonian cycles on 4n+2 X 4n+2 grid with at least 90-degree rotational symmetry.

The programs for A238819, there is no canonical definition to state claims against.
-/

/-! ## A238819.P16481930338554175888

`A237432(A205006(n+1))+A237432(n+1)`
-/

namespace A238819.P16481930338554175888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237432 (A205006 (n + 1)).toNat + A237432 (n + 1)

end

end A238819.P16481930338554175888

/-!
# A238821: Number of symmetry classes of triangulations of the vertex set of the n-dimensional cube.

The programs for A238821, there is no canonical definition to state claims against.
-/

/-! ## A238821.P11520394731331960377

`A101882(A101900(floor(n²/2)))`
-/

namespace A238821.P11520394731331960377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101882 (A101900 ⌊(n ^ 2 : ℚ) / 2⌋.toNat).toNat

end

end A238821.P11520394731331960377

/-!
# A238822: Number of equilateral triangles bounded by the sides and diagonals of a regular 3n-gon.

The programs for A238822, there is no canonical definition to state claims against.
-/

/-! ## A238822.P12446968233364662070

`A065428(n+1)*A237883(∑[n²+2]-1)`
-/

namespace A238822.P12446968233364662070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065428 (n + 1) * A237883 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A238822.P12446968233364662070

/-!
# A238823: a(n) = 3*a(n-1)-4*a(n-3)+a(n-4)+a(n-5)+3*a(n-6)-a(n-7) for n >= 8, with initial values as shown.

The programs for A238823, the canonical program `A238823.P9996838489078613064` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238823 has offset 1).

The definition of A238823 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238823.P9996838489078613064

`ogf((2-3x-3x^2+4x^3+2x^4+x^5-3x^6)/(1-3x+4x^3-x^4-x^5-3x^6+x^7))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238823

/-- `ogf((2-3x-3x^2+4x^3+2x^4+x^5-3x^6)/(1-3x+4x^3-x^4-x^5-3x^6+x^7))` -/
def P9996838489078613064.Spec : Prop :=
  ∀ n, P9996838489078613064.a n = A238823 (n + 1)

theorem P9996838489078613064.correct : P9996838489078613064.Spec := by
  intro n
  simp only [A238823, Nat.add_sub_cancel]

end A238823

/-! ## A238823.P474882723738311307

`A238829(n+1)+A238826(n+1)`
-/

namespace A238823.P474882723738311307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238829 (n + 1) + A238826 (n + 1)

end

end A238823.P474882723738311307

namespace A238823

/-- `A238829(n+1)+A238826(n+1)` -/
def P474882723738311307.Spec : Prop :=
  ∀ n, P474882723738311307.a n = A238823 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P474882723738311307.correct : P474882723738311307.Spec := by
  intro n
  simp only [A238823, Nat.add_sub_cancel, A238823.P474882723738311307.a, A238823.P9996838489078613064.a, A238826, A238826.P7920179472126145859.a, A238829, A238829.P521616362441325897.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A238823

/-! ## A238823.P22116222850650058

`A238826(n+1)+A238824(n+2)-A238828(n)`
-/

namespace A238823.P22116222850650058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238826 (n + 1) + (A238824 (n + 2) - A238828 n)

end

end A238823.P22116222850650058

namespace A238823

/-- `A238826(n+1)+A238824(n+2)-A238828(n)` -/
def P22116222850650058.Spec : Prop :=
  ∀ n, P22116222850650058.a n = A238823 (n + 1)

end A238823

/-! ## A238823.P15223580090084881081

`A238829(n+1)-(A238825(n+2)-A238825(n+4))`
-/

namespace A238823.P15223580090084881081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238829 (n + 1) - (A238825 (n + 2) - A238825 (n + 4))

end

end A238823.P15223580090084881081

namespace A238823

/-- `A238829(n+1)-(A238825(n+2)-A238825(n+4))` -/
def P15223580090084881081.Spec : Prop :=
  ∀ n, P15223580090084881081.a n = A238823 (n + 1)

end A238823

/-! ## A238823.P3650450266851936676

`A238826(n+1)+A238828(n+2)-A238825(n+3)-A238828(n)`
-/

namespace A238823.P3650450266851936676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238826 (n + 1) + (A238828 (n + 2) - A238825 (n + 3) - A238828 n)

end

end A238823.P3650450266851936676

namespace A238823

/-- `A238826(n+1)+A238828(n+2)-A238825(n+3)-A238828(n)` -/
def P3650450266851936676.Spec : Prop :=
  ∀ n, P3650450266851936676.a n = A238823 (n + 1)

end A238823

/-! ## A238823.P8444240930057954588

`A238826(n+1)+A238824(n+2)+A238831(n+2)-A238830(n+2)`
-/

namespace A238823.P8444240930057954588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238826 (n + 1) + (A238824 (n + 2) + (A238831 (n + 2) - A238830 (n + 2)))

end

end A238823.P8444240930057954588

namespace A238823

/-- `A238826(n+1)+A238824(n+2)+A238831(n+2)-A238830(n+2)` -/
def P8444240930057954588.Spec : Prop :=
  ∀ n, P8444240930057954588.a n = A238823 (n + 1)

end A238823

/-!
# A238824: a(1)=0, a(2)=1; thereafter a(n) = A238823(n-1)-2*a(n-1)-a(n-2).

The programs for A238824, the canonical program `A238824.P5320040184774246102` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238824 has offset 1).

The definition of A238824 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238824.P10740597059945717061

`ogf((x-x^2-2x^3+2x^4+x^5+x^6-x^7)/(1-2x-3x^2+4x^3+3x^4-2x^5-4x^6-2x^7+x^8))`
-/

namespace A238824.P10740597059945717061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, -2, 2, 1, 1, -1] [1, -2, -3, 4, 3, -2, -4, -2, 1] n

end

end A238824.P10740597059945717061

namespace A238824

/-- `ogf((x-x^2-2x^3+2x^4+x^5+x^6-x^7)/(1-2x-3x^2+4x^3+3x^4-2x^5-4x^6-2x^7+x^8))` -/
def P10740597059945717061.Spec : Prop :=
  ∀ n, P10740597059945717061.a n = A238824 (n + 1)

end A238824

/-! ## A238824.P5320040184774246102

`A238823(n)-2*a(n-1)-a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A238824

/-- `A238823(n)-2*a(n-1)-a(n-2)` -/
def P5320040184774246102.Spec : Prop :=
  ∀ n, P5320040184774246102.a n = A238824 (n + 1)

theorem P5320040184774246102.correct : P5320040184774246102.Spec := by
  intro n
  simp only [A238824, Nat.add_sub_cancel]

end A238824

/-! ## A238824.P2204417550799502550

`A238828(n+1)-A238825(n+2)`
-/

namespace A238824.P2204417550799502550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238828 (n + 1) - A238825 (n + 2)

end

end A238824.P2204417550799502550

namespace A238824

/-- `A238828(n+1)-A238825(n+2)` -/
def P2204417550799502550.Spec : Prop :=
  ∀ n, P2204417550799502550.a n = A238824 (n + 1)

end A238824

/-! ## A238824.P12133019486454614865

`A238832(n+2)-A238830(n+1)`
-/

namespace A238824.P12133019486454614865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238832 (n + 2) - A238830 (n + 1)

end

end A238824.P12133019486454614865

namespace A238824

/-- `A238832(n+2)-A238830(n+1)` -/
def P12133019486454614865.Spec : Prop :=
  ∀ n, P12133019486454614865.a n = A238824 (n + 1)

end A238824

/-! ## A238824.P17784573084761949433

`A238833(n+3)-A238832(n+2)`
-/

namespace A238824.P17784573084761949433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238833 (n + 3) - A238832 (n + 2)

end

end A238824.P17784573084761949433

namespace A238824

/-- `A238833(n+3)-A238832(n+2)` -/
def P17784573084761949433.Spec : Prop :=
  ∀ n, P17784573084761949433.a n = A238824 (n + 1)

end A238824

/-! ## A238824.P6582459639313842247

`A238832(n+2)-(A238831(n+3)-A238827(n+3))`
-/

namespace A238824.P6582459639313842247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238832 (n + 2) - (A238831 (n + 3) - A238827 (n + 3))

end

end A238824.P6582459639313842247

namespace A238824

/-- `A238832(n+2)-(A238831(n+3)-A238827(n+3))` -/
def P6582459639313842247.Spec : Prop :=
  ∀ n, P6582459639313842247.a n = A238824 (n + 1)

end A238824

/-!
# A238825: a(1)..a(4) = 0,0,0,1; thereafter a(n) = a(n-2)+a(n-3)+2*(d(n-3)+d(n-4)) where d(n) = A238824(n).

The programs for A238825, the canonical program `A238825.P14620764873828927085` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238825 has offset 1).

The definition of A238825 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238825.P14620764873828927085

`ogf((x^3-x^4-x^5+x^7)/(1-3x+4x^3-x^4-x^5-3x^6+x^7))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238825

/-- `ogf((x^3-x^4-x^5+x^7)/(1-3x+4x^3-x^4-x^5-3x^6+x^7))` -/
def P14620764873828927085.Spec : Prop :=
  ∀ n, P14620764873828927085.a n = A238825 (n + 1)

theorem P14620764873828927085.correct : P14620764873828927085.Spec := by
  intro n
  simp only [A238825, Nat.add_sub_cancel]

end A238825

/-! ## A238825.P9558446265440234359

`A238827(n+4)-A238827(n+2)`
-/

namespace A238825.P9558446265440234359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238827 (n + 4) - A238827 (n + 2)

end

end A238825.P9558446265440234359

namespace A238825

/-- `A238827(n+4)-A238827(n+2)` -/
def P9558446265440234359.Spec : Prop :=
  ∀ n, P9558446265440234359.a n = A238825 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9558446265440234359.correct : P9558446265440234359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238825] [A238825.P9558446265440234359.a, A238825.P14620764873828927085.a] [A238827, A238827.P8749231632388646233.a]

end A238825

/-! ## A238825.P15658473019550375845

`Δ[A238827(n+2)+A238827(n+3)]`
-/

namespace A238825.P15658473019550375845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238827 (n + 2) + A238827 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A238825.P15658473019550375845

namespace A238825

/-- `Δ[A238827(n+2)+A238827(n+3)]` -/
def P15658473019550375845.Spec : Prop :=
  ∀ n, P15658473019550375845.a n = A238825 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15658473019550375845.correct : P15658473019550375845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238825] [A238825.P15658473019550375845.f1, A238825.P15658473019550375845.a, A238825.P14620764873828927085.a] [A238827, A238827.P8749231632388646233.a]

end A238825

/-! ## A238825.P8903402030172322924

`A238828(n)-A238824(A028310(n))`
-/

namespace A238825.P8903402030172322924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238828 n - A238824 (A028310 n).toNat

end

end A238825.P8903402030172322924

namespace A238825

/-- `A238828(n)-A238824(A028310(n))` -/
def P8903402030172322924.Spec : Prop :=
  ∀ n, P8903402030172322924.a n = A238825 (n + 1)

end A238825

/-! ## A238825.P7587208138893738156

`A238828(n)-A238824(A065033(2*n))`
-/

namespace A238825.P7587208138893738156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238828 n - A238824 (A065033 (2 * n)).toNat

end

end A238825.P7587208138893738156

namespace A238825

/-- `A238828(n)-A238824(A065033(2*n))` -/
def P7587208138893738156.Spec : Prop :=
  ∀ n, P7587208138893738156.a n = A238825 (n + 1)

end A238825

/-! ## A238825.P1348290514248022105

`A238828(n)-A238824(A000007(n)+n)`
-/

namespace A238825.P1348290514248022105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238828 n - A238824 (A000007 n + (n : ℤ)).toNat

end

end A238825.P1348290514248022105

namespace A238825

/-- `A238828(n)-A238824(A000007(n)+n)` -/
def P1348290514248022105.Spec : Prop :=
  ∀ n, P1348290514248022105.a n = A238825 (n + 1)

end A238825

/-! ## A238825.P13869713247751480387

`A238828(n)-A238824(or(n, A000007(n)))`
-/

namespace A238825.P13869713247751480387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238828 n - A238824 (Int.lor (n : ℤ) (A000007 n)).toNat

end

end A238825.P13869713247751480387

namespace A238825

/-- `A238828(n)-A238824(or(n, A000007(n)))` -/
def P13869713247751480387.Spec : Prop :=
  ∀ n, P13869713247751480387.a n = A238825 (n + 1)

end A238825

/-!
# A238826: a(n) = p(n+3)-p(n+1), where p(n) = A238825(n).

The programs for A238826, the canonical program `A238826.P7920179472126145859` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238826 has offset 1).

The definition of A238826 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238826.P7920179472126145859

`ogf((1-x-2x^2+x^3+2x^4-x^6)/(1-3x+4x^3-x^4-x^5-3x^6+x^7))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238826

/-- `ogf((1-x-2x^2+x^3+2x^4-x^6)/(1-3x+4x^3-x^4-x^5-3x^6+x^7))` -/
def P7920179472126145859.Spec : Prop :=
  ∀ n, P7920179472126145859.a n = A238826 (n + 1)

theorem P7920179472126145859.correct : P7920179472126145859.Spec := by
  intro n
  simp only [A238826, Nat.add_sub_cancel]

end A238826

/-! ## A238826.P2152407008594113456

`A238823(n+1)-A238829(n+1)`
-/

namespace A238826.P2152407008594113456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238823 (n + 1) - A238829 (n + 1)

end

end A238826.P2152407008594113456

namespace A238826

/-- `A238823(n+1)-A238829(n+1)` -/
def P2152407008594113456.Spec : Prop :=
  ∀ n, P2152407008594113456.a n = A238826 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2152407008594113456.correct : P2152407008594113456.Spec := by
  intro n
  simp only [A238826, Nat.add_sub_cancel, A238826.P2152407008594113456.a, A238826.P7920179472126145859.a, A238823, A238823.P9996838489078613064.a, A238829, A238829.P521616362441325897.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A238826

/-! ## A238826.P4043797143268330487

`A238823(n+1)+A238828(n)-A238824(n+2)`
-/

namespace A238826.P4043797143268330487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238823 (n + 1) + (A238828 n - A238824 (n + 2))

end

end A238826.P4043797143268330487

namespace A238826

/-- `A238823(n+1)+A238828(n)-A238824(n+2)` -/
def P4043797143268330487.Spec : Prop :=
  ∀ n, P4043797143268330487.a n = A238826 (n + 1)

end A238826

/-! ## A238826.P371757459384929617

`A100196(A216454(n))`
-/

namespace A238826.P371757459384929617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A216454 n).toNat

end

end A238826.P371757459384929617

namespace A238826

/-- `A100196(A216454(n))` -/
def P371757459384929617.Spec : Prop :=
  ∀ n, P371757459384929617.a n = A238826 (n + 1)

end A238826

/-!
# A238827: a(n) = 0 for n <= 3; thereafter a(n) = a(n-2)+A238825(n-3).

The programs for A238827, the canonical program `A238827.P8749231632388646233` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238827 has offset 1).

The definition of A238827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238827.P6259737216354933765

`ogf((x^6-x^8-x^9)/(1-2x-3x^2+4x^3+3x^4-2x^5-4x^6-2x^7+x^8))`
-/

namespace A238827.P6259737216354933765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 1, 0, -1, -1] [1, -2, -3, 4, 3, -2, -4, -2, 1] n

end

end A238827.P6259737216354933765

namespace A238827

/-- `ogf((x^6-x^8-x^9)/(1-2x-3x^2+4x^3+3x^4-2x^5-4x^6-2x^7+x^8))` -/
def P6259737216354933765.Spec : Prop :=
  ∀ n, P6259737216354933765.a n = A238827 (n + 1)

end A238827

/-! ## A238827.P8749231632388646233

`a(n-2)+A238825(n-2)` with `a(0)=0, a(1)=0, a(2)=0`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A238827

/-- `a(n-2)+A238825(n-2)` -/
def P8749231632388646233.Spec : Prop :=
  ∀ n, P8749231632388646233.a n = A238827 (n + 1)

theorem P8749231632388646233.correct : P8749231632388646233.Spec := by
  intro n
  simp only [A238827, Nat.add_sub_cancel]

end A238827

/-! ## A238827.P4412405940891823478

`floor(A319721(n)/(2*(n+1)²))`
-/

namespace A238827.P4412405940891823478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A319721 n : ℚ) / (2 * (n + 1) ^ 2 : ℚ)⌋

end

end A238827.P4412405940891823478

namespace A238827

/-- `floor(A319721(n)/(2*(n+1)²))` -/
def P4412405940891823478.Spec : Prop :=
  ∀ n, P4412405940891823478.a n = A238827 (n + 1)

end A238827

/-! ## A238827.P9605649074678283986

`floor(A319768(n)/(3*floor((n+1)*ϕ)+2*n))`
-/

namespace A238827.P9605649074678283986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A319768 n : ℚ) / (3 * ⌊(n + 1 : ℝ) * Real.goldenRatio⌋ + (2 * n : ℤ) : ℚ)⌋

end

end A238827.P9605649074678283986

namespace A238827

/-- `floor(A319768(n)/(3*floor((n+1)*ϕ)+2*n))` -/
def P9605649074678283986.Spec : Prop :=
  ∀ n, P9605649074678283986.a n = A238827 (n + 1)

end A238827

/-! ## A238827.P4862249071045365061

`A117172(A068041(n))`
-/

namespace A238827.P4862249071045365061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117172 (A068041 n).toNat

end

end A238827.P4862249071045365061

namespace A238827

/-- `A117172(A068041(n))` -/
def P4862249071045365061.Spec : Prop :=
  ∀ n, P4862249071045365061.a n = A238827 (n + 1)

end A238827

/-!
# A238828: a(0)=0; thereafter a(n) = A238824(n-1)+A238825(n).

The programs for A238828, the canonical program `A238828.P3483806167537716638` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238828 has offset 0).

The definition of A238828 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238828.P3483806167537716638

`ogf((x^2-2x^4+2x^7)/(1-2x-3x^2+4x^3+3x^4-2x^5-4x^6-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238828

/-- `ogf((x^2-2x^4+2x^7)/(1-2x-3x^2+4x^3+3x^4-2x^5-4x^6-2x^7+x^8))` -/
def P3483806167537716638.Spec : Prop :=
  ∀ n, P3483806167537716638.a n = A238828 n

theorem P3483806167537716638.correct : P3483806167537716638.Spec := by
  intro n
  simp only [A238828]

end A238828

/-! ## A238828.P6920635703690596913

`A238830(n+2)-A238831(n+2)`
-/

namespace A238828.P6920635703690596913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238830 (n + 2) - A238831 (n + 2)

end

end A238828.P6920635703690596913

namespace A238828

/-- `A238830(n+2)-A238831(n+2)` -/
def P6920635703690596913.Spec : Prop :=
  ∀ n, P6920635703690596913.a n = A238828 n

end A238828

/-! ## A238828.P8177808515835572307

`A238825(1+n)+A238824(A028310(n))`
-/

namespace A238828.P8177808515835572307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238825 (1 + n) + A238824 (A028310 n).toNat

end

end A238828.P8177808515835572307

namespace A238828

/-- `A238825(1+n)+A238824(A028310(n))` -/
def P8177808515835572307.Spec : Prop :=
  ∀ n, P8177808515835572307.a n = A238828 n

end A238828

/-! ## A238828.P6956623174559890068

`A238825(n+1)+A238824(A000007(n)+n)`
-/

namespace A238828.P6956623174559890068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238825 (n + 1) + A238824 (A000007 n + (n : ℤ)).toNat

end

end A238828.P6956623174559890068

namespace A238828

/-- `A238825(n+1)+A238824(A000007(n)+n)` -/
def P6956623174559890068.Spec : Prop :=
  ∀ n, P6956623174559890068.a n = A238828 n

end A238828

/-! ## A238828.P10799189254661297312

`A238824(n+2)-A238829(n+1)`
-/

namespace A238828.P10799189254661297312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238824 (n + 2) - A238829 (n + 1)

end

end A238828.P10799189254661297312

namespace A238828

/-- `A238824(n+2)-A238829(n+1)` -/
def P10799189254661297312.Spec : Prop :=
  ∀ n, P10799189254661297312.a n = A238828 n

end A238828

/-! ## A238828.P16318105967436244315

`A238824(A000027(n+2))%A238829(n+1)`
-/

namespace A238828.P16318105967436244315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A238824 (A000027 (n + 2)).toNat) (A238829 (n + 1))

end

end A238828.P16318105967436244315

namespace A238828

/-- `A238824(A000027(n+2))%A238829(n+1)` -/
def P16318105967436244315.Spec : Prop :=
  ∀ n, P16318105967436244315.a n = A238828 n

end A238828

/-! ## A238828.P17523401789448430659

`A238826(n+1)+A238824(n+2)-A238823(n+1)`
-/

namespace A238828.P17523401789448430659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238826 (n + 1) + (A238824 (n + 2) - A238823 (n + 1))

end

end A238828.P17523401789448430659

namespace A238828

/-- `A238826(n+1)+A238824(n+2)-A238823(n+1)` -/
def P17523401789448430659.Spec : Prop :=
  ∀ n, P17523401789448430659.a n = A238828 n

end A238828

/-!
# A238829: a(n) = A238823(n) - A238826(n).

The programs for A238829, the canonical program `A238829.P521616362441325897` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238829 has offset 1).

The definition of A238829 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238829.P15315866022367380078

`ogf((1-2x-x^2+3x^3+x^5-2x^6)/(1-3x+4x^3-x^4-x^5-3x^6+x^7))`
-/

namespace A238829.P15315866022367380078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -1, 3, 0, 1, -2] [1, -3, 0, 4, -1, -1, -3, 1] n

end

end A238829.P15315866022367380078

namespace A238829

/-- `ogf((1-2x-x^2+3x^3+x^5-2x^6)/(1-3x+4x^3-x^4-x^5-3x^6+x^7))` -/
def P15315866022367380078.Spec : Prop :=
  ∀ n, P15315866022367380078.a n = A238829 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15315866022367380078.correct : P15315866022367380078.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238829, Nat.add_sub_cancel, A238829.P15315866022367380078.a, A238829.P521616362441325897.a, A238823, A238823.P9996838489078613064.a, A238826, A238826.P7920179472126145859.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -2, -1, 3, 0, 1, -2] [1, -3, 0, 4, -1, -1, -3, 1] [1] [1, -3, 0, 4, -1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -1, -2, 1, 2, 0, -1] [1, -3, 0, 4, -1, -1, -3, 1] [1] [1, -3, 0, 4, -1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [2, -3, -3, 4, 2, 1, -3] [1, -3, 0, 4, -1, -1, -3, 1] [1] [1, -3, 0, 4, -1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238829

/-! ## A238829.P521616362441325897

`A238823(n+1)-A238826(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A238829

/-- `A238823(n+1)-A238826(n+1)` -/
def P521616362441325897.Spec : Prop :=
  ∀ n, P521616362441325897.a n = A238829 (n + 1)

theorem P521616362441325897.correct : P521616362441325897.Spec := by
  intro n
  simp only [A238829, Nat.add_sub_cancel]

end A238829

/-! ## A238829.P9525944313961131952

`A238824(2+n)-A238828(n)`
-/

namespace A238829.P9525944313961131952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238824 (2 + n) - A238828 n

end

end A238829.P9525944313961131952

namespace A238829

/-- `A238824(2+n)-A238828(n)` -/
def P9525944313961131952.Spec : Prop :=
  ∀ n, P9525944313961131952.a n = A238829 (n + 1)

end A238829

/-! ## A238829.P8844662871239521199

`A238824(n+2)+A238831(n+2)-A238830(n+2)`
-/

namespace A238829.P8844662871239521199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238824 (n + 2) + (A238831 (n + 2) - A238830 (n + 2))

end

end A238829.P8844662871239521199

namespace A238829

/-- `A238824(n+2)+A238831(n+2)-A238830(n+2)` -/
def P8844662871239521199.Spec : Prop :=
  ∀ n, P8844662871239521199.a n = A238829 (n + 1)

end A238829

/-! ## A238829.P7004988997477770457

`A238824(n+2)-(A238825(n+1)+A238824(A028310(n)))`
-/

namespace A238829.P7004988997477770457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238824 (n + 2) - (A238825 (n + 1) + A238824 (A028310 n).toNat)

end

end A238829.P7004988997477770457

namespace A238829

/-- `A238824(n+2)-(A238825(n+1)+A238824(A028310(n)))` -/
def P7004988997477770457.Spec : Prop :=
  ∀ n, P7004988997477770457.a n = A238829 (n + 1)

end A238829

/-! ## A238829.P14531715903742039377

`A238824(n+2)-(A238825(n+1)+A238824(A000007(n)+n))`
-/

namespace A238829.P14531715903742039377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238824 (n + 2) - (A238825 (n + 1) + A238824 (A000007 n + (n : ℤ)).toNat)

end

end A238829.P14531715903742039377

namespace A238829

/-- `A238824(n+2)-(A238825(n+1)+A238824(A000007(n)+n))` -/
def P14531715903742039377.Spec : Prop :=
  ∀ n, P14531715903742039377.a n = A238829 (n + 1)

end A238829

/-! ## A238829.P10531201545727674446

`A238828(n+2)-A238825(n+3)-A238828(n)`
-/

namespace A238829.P10531201545727674446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238828 (n + 2) - A238825 (n + 3) - A238828 n

end

end A238829.P10531201545727674446

namespace A238829

/-- `A238828(n+2)-A238825(n+3)-A238828(n)` -/
def P10531201545727674446.Spec : Prop :=
  ∀ n, P10531201545727674446.a n = A238829 (n + 1)

end A238829

/-! ## A238829.P9070020402972330891

`A000007(n)+A238823(n+1)%A238826(n+1)`
-/

namespace A238829.P9070020402972330891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + Int.tmod (A238823 (n + 1)) (A238826 (n + 1))

end

end A238829.P9070020402972330891

namespace A238829

/-- `A000007(n)+A238823(n+1)%A238826(n+1)` -/
def P9070020402972330891.Spec : Prop :=
  ∀ n, P9070020402972330891.a n = A238829 (n + 1)

end A238829

/-!
# A238830: a(1)=a(2)=0; thereafter a(n) = a(n-2)+A238828(n-1)+A238827(n).

The programs for A238830, the canonical program `A238830.P4420782333871582046` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238830 has offset 1).

The definition of A238830 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238830.P4420782333871582046

`ogf((x^3+x^4-x^5+x^8)/(1-x-5x^2+x^3+7x^4+x^5-6x^6-6x^7-x^8+x^9))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238830

/-- `ogf((x^3+x^4-x^5+x^8)/(1-x-5x^2+x^3+7x^4+x^5-6x^6-6x^7-x^8+x^9))` -/
def P4420782333871582046.Spec : Prop :=
  ∀ n, P4420782333871582046.a n = A238830 (n + 1)

theorem P4420782333871582046.correct : P4420782333871582046.Spec := by
  intro n
  simp only [A238830, Nat.add_sub_cancel]

end A238830

/-! ## A238830.P16618072022118684496

`A238831(n+3)-A238827(n+3)`
-/

namespace A238830.P16618072022118684496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238831 (n + 3) - A238827 (n + 3)

end

end A238830.P16618072022118684496

namespace A238830

/-- `A238831(n+3)-A238827(n+3)` -/
def P16618072022118684496.Spec : Prop :=
  ∀ n, P16618072022118684496.a n = A238830 (n + 1)

end A238830

/-! ## A238830.P12109520335219325316

`A238831(1+n)+A238828(abs(1-n))`
-/

namespace A238830.P12109520335219325316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238831 (1 + n) + A238828 |1 - (n : ℤ)|.toNat

end

end A238830.P12109520335219325316

namespace A238830

/-- `A238831(1+n)+A238828(abs(1-n))` -/
def P12109520335219325316.Spec : Prop :=
  ∀ n, P12109520335219325316.a n = A238830 (n + 1)

end A238830

/-! ## A238830.P5511985455714570715

`A238832(A233583(n+1))+A238827(n+3)`
-/

namespace A238830.P5511985455714570715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238832 (A233583 (n + 1)).toNat + A238827 (n + 3)

end

end A238830.P5511985455714570715

namespace A238830

/-- `A238832(A233583(n+1))+A238827(n+3)` -/
def P5511985455714570715.Spec : Prop :=
  ∀ n, P5511985455714570715.a n = A238830 (n + 1)

end A238830

/-! ## A238830.P15651212832002973472

`A238832(n+2)-A238824(n+1)`
-/

namespace A238830.P15651212832002973472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238832 (n + 2) - A238824 (n + 1)

end

end A238830.P15651212832002973472

namespace A238830

/-- `A238832(n+2)-A238824(n+1)` -/
def P15651212832002973472.Spec : Prop :=
  ∀ n, P15651212832002973472.a n = A238830 (n + 1)

end A238830

/-! ## A238830.P15963154080597081656

`A238825(n+2)+A238832(n+2)-A238828(n+1)`
-/

namespace A238830.P15963154080597081656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238825 (n + 2) + (A238832 (n + 2) - A238828 (n + 1))

end

end A238830.P15963154080597081656

namespace A238830

/-- `A238825(n+2)+A238832(n+2)-A238828(n+1)` -/
def P15963154080597081656.Spec : Prop :=
  ∀ n, P15963154080597081656.a n = A238830 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15963154080597081656.correct : P15963154080597081656.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238830, Nat.add_sub_cancel, A238830.P15963154080597081656.a, A238830.P4420782333871582046.a, A238825, A238825.P14620764873828927085.a, A238828, A238828.P3483806167537716638.a, A238832, A238832.P10816296105593177969.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 0, 0, 1, 1, -1, 0, 0, 1] [1, -1, -5, 1, 7, 1, -6, -6, -1, 1] [1] [1, -1, -5, 1, 7, 1, -6, -6, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 1, 0, -2, 1, 2, 2] [1, -1, -5, 1, 7, 1, -6, -6, -1, 1] [1] [1, -1, -5, 1, 7, 1, -6, -6, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 1, 0, -2, 0, 0, 2] [1, -2, -3, 4, 3, -2, -4, -2, 1] [1, 1] [1, -1, -5, 1, 7, 1, -6, -6, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 0, 0, 1, -1, -1, 0, 1] [1, -3, 0, 4, -1, -1, -3, 1] [1, 2, 1] [1, -1, -5, 1, 7, 1, -6, -6, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238830

/-!
# A238831: a(n) = 0 if n <= 2; thereafter a(n) = A238827(n) + A238830(n-2).

The programs for A238831, the canonical program `A238831.P18215454617934360790` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238831 has offset 1).

The definition of A238831 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238831.P18215454617934360790

`ogf((x^5+2x^6-x^8-2x^9)/(1-x-5x^2+x^3+7x^4+x^5-6x^6-6x^7-x^8+x^9))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238831

/-- `ogf((x^5+2x^6-x^8-2x^9)/(1-x-5x^2+x^3+7x^4+x^5-6x^6-6x^7-x^8+x^9))` -/
def P18215454617934360790.Spec : Prop :=
  ∀ n, P18215454617934360790.a n = A238831 (n + 1)

theorem P18215454617934360790.correct : P18215454617934360790.Spec := by
  intro n
  simp only [A238831, Nat.add_sub_cancel]

end A238831

/-! ## A238831.P12213472469665670986

`A131138(A036636(n))`
-/

namespace A238831.P12213472469665670986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131138 (A036636 n).toNat

end

end A238831.P12213472469665670986

namespace A238831

/-- `A131138(A036636(n))` -/
def P12213472469665670986.Spec : Prop :=
  ∀ n, P12213472469665670986.a n = A238831 (n + 1)

end A238831

/-! ## A238831.P164494811782192507

`A033111(A148242(n))`
-/

namespace A238831.P164494811782192507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033111 (A148242 n).toNat

end

end A238831.P164494811782192507

namespace A238831

/-- `A033111(A148242(n))` -/
def P164494811782192507.Spec : Prop :=
  ∀ n, P164494811782192507.a n = A238831 (n + 1)

end A238831

/-! ## A238831.P16221593802444106517

`A259361(A045905(n))`
-/

namespace A238831.P16221593802444106517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A045905 n).toNat

end

end A238831.P16221593802444106517

namespace A238831

/-- `A259361(A045905(n))` -/
def P16221593802444106517.Spec : Prop :=
  ∀ n, P16221593802444106517.a n = A238831 (n + 1)

end A238831

/-! ## A238831.P7757877820656049286

`A122313(A007326(n+1))`
-/

namespace A238831.P7757877820656049286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122313 (A007326 (n + 1)).toNat

end

end A238831.P7757877820656049286

namespace A238831

/-- `A122313(A007326(n+1))` -/
def P7757877820656049286.Spec : Prop :=
  ∀ n, P7757877820656049286.a n = A238831 (n + 1)

end A238831

/-!
# A238832: a(1)=0; thereafter a(n) = A238824(n-1)+A238830(n-1).

The programs for A238832, the canonical program `A238832.P10816296105593177969` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238832 has offset 1).

The definition of A238832 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238832.P10816296105593177969

`ogf((x^2-2x^4+x^5+2x^6+2x^7)/(1-x-5x^2+x^3+7x^4+x^5-6x^6-6x^7-x^8+x^9))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238832

/-- `ogf((x^2-2x^4+x^5+2x^6+2x^7)/(1-x-5x^2+x^3+7x^4+x^5-6x^6-6x^7-x^8+x^9))` -/
def P10816296105593177969.Spec : Prop :=
  ∀ n, P10816296105593177969.a n = A238832 (n + 1)

theorem P10816296105593177969.correct : P10816296105593177969.Spec := by
  intro n
  simp only [A238832, Nat.add_sub_cancel]

end A238832

/-! ## A238832.P16039036482222428365

`A238830(n+2)-A238827(n+4)`
-/

namespace A238832.P16039036482222428365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238830 (n + 2) - A238827 (n + 4)

end

end A238832.P16039036482222428365

namespace A238832

/-- `A238830(n+2)-A238827(n+4)` -/
def P16039036482222428365.Spec : Prop :=
  ∀ n, P16039036482222428365.a n = A238832 (n + 1)

end A238832

/-! ## A238832.P17773685338465051151

`A238831(n+2)-(A238827(n+4)-A238828(n))`
-/

namespace A238832.P17773685338465051151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238831 (n + 2) - (A238827 (n + 4) - A238828 n)

end

end A238832.P17773685338465051151

namespace A238832

/-- `A238831(n+2)-(A238827(n+4)-A238828(n))` -/
def P17773685338465051151.Spec : Prop :=
  ∀ n, P17773685338465051151.a n = A238832 (n + 1)

end A238832

/-! ## A238832.P6916156900144931365

`A238831(n+4)-A238827(n+4)-A238827(n+4)`
-/

namespace A238832.P6916156900144931365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238831 (n + 4) - A238827 (n + 4) - A238827 (n + 4)

end

end A238832.P6916156900144931365

namespace A238832

/-- `A238831(n+4)-A238827(n+4)-A238827(n+4)` -/
def P6916156900144931365.Spec : Prop :=
  ∀ n, P6916156900144931365.a n = A238832 (n + 1)

end A238832

/-! ## A238832.P2121803706931726197

`A238830(A028310(n))+A238824(A028310(n))`
-/

namespace A238832.P2121803706931726197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238830 (A028310 n).toNat + A238824 (A028310 n).toNat

end

end A238832.P2121803706931726197

namespace A238832

/-- `A238830(A028310(n))+A238824(A028310(n))` -/
def P2121803706931726197.Spec : Prop :=
  ∀ n, P2121803706931726197.a n = A238832 (n + 1)

end A238832

/-!
# A238833: a(n) = n-1 for n <= 2; thereafter a(n) = A238824(n-2) + A238832(n-1).

The programs for A238833, the canonical program `A238833.P7428198526962565806` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238833 has offset 1).

The definition of A238833 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A238833.P7428198526962565806

`ogf((x-x^2-3x^3+x^4+2x^5+2x^6-x^7-2x^8-x^9)/(1-x-5x^2+x^3+7x^4+x^5-6x^6-6x^7-x^8+x^9))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238833

/-- `ogf((x-x^2-3x^3+x^4+2x^5+2x^6-x^7-2x^8-x^9)/(1-x-5x^2+x^3+7x^4+x^5-6x^6-6x^7-x^8+x^9))` -/
def P7428198526962565806.Spec : Prop :=
  ∀ n, P7428198526962565806.a n = A238833 (n + 1)

theorem P7428198526962565806.correct : P7428198526962565806.Spec := by
  intro n
  simp only [A238833, Nat.add_sub_cancel]

end A238833

/-!
# A238837: Numerators in the enumeration of the rationals by Czyz and Self.

The programs for A238837, the canonical program `A238837.P2652607451931087932` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238837 has offset 1).

The definition of A238837 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8192 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238837.P15955580496831394355

`A245327(A059894(n+1))-A036987(n)`
-/

namespace A238837.P15955580496831394355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245327 (A059894 (n + 1)).toNat - A036987 n

end

end A238837.P15955580496831394355

namespace A238837

/-- `A245327(A059894(n+1))-A036987(n)` -/
def P15955580496831394355.Spec : Prop :=
  ∀ n, P15955580496831394355.a n = A238837 (n + 1)

end A238837

/-! ## A238837.P15664952294525146336

`A071585(n+1)-(A209229(n+1)+A071766(n+1))`
-/

namespace A238837.P15664952294525146336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071585 (n + 1) - (A209229 (n + 1) + A071766 (n + 1))

end

end A238837.P15664952294525146336

namespace A238837

/-- `A071585(n+1)-(A209229(n+1)+A071766(n+1))` -/
def P15664952294525146336.Spec : Prop :=
  ∀ n, P15664952294525146336.a n = A238837 (n + 1)

end A238837

/-! ## A238837.P642456468015204987

`A229742(A153152(n))`
-/

namespace A238837.P642456468015204987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229742 (A153152 n).toNat

end

end A238837.P642456468015204987

namespace A238837

/-- `A229742(A153152(n))` -/
def P642456468015204987.Spec : Prop :=
  ∀ n, P642456468015204987.a n = A238837 (n + 1)

end A238837

/-! ## A238837.P2116229584973678417

`A229742(n+1)-A036987(n)`
-/

namespace A238837.P2116229584973678417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229742 (n + 1) - A036987 n

end

end A238837.P2116229584973678417

namespace A238837

/-- `A229742(n+1)-A036987(n)` -/
def P2116229584973678417.Spec : Prop :=
  ∀ n, P2116229584973678417.a n = A238837 (n + 1)

end A238837

/-! ## A238837.P10766492715889709491

`A229742(n+1)-A209229(n+1)`
-/

namespace A238837.P10766492715889709491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229742 (n + 1) - A209229 (n + 1)

end

end A238837.P10766492715889709491

namespace A238837

/-- `A229742(n+1)-A209229(n+1)` -/
def P10766492715889709491.Spec : Prop :=
  ∀ n, P10766492715889709491.a n = A238837 (n + 1)

end A238837

/-! ## A238837.P10212374610849207156

`A229742(n+1)+A070941(n)-A070941(n+1)`
-/

namespace A238837.P10212374610849207156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229742 (n + 1) + (A070941 n - A070941 (n + 1))

end

end A238837.P10212374610849207156

namespace A238837

/-- `A229742(n+1)+A070941(n)-A070941(n+1)` -/
def P10212374610849207156.Spec : Prop :=
  ∀ n, P10212374610849207156.a n = A238837 (n + 1)

end A238837

/-! ## A238837.P2652607451931087932

`A071766(A063946(n)+1)%(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A238837

/-- `A071766(A063946(n)+1)%(n+1)` -/
def P2652607451931087932.Spec : Prop :=
  ∀ n, P2652607451931087932.a n = A238837 (n + 1)

theorem P2652607451931087932.correct : P2652607451931087932.Spec := by
  intro n
  simp only [A238837, Nat.add_sub_cancel]

end A238837

/-! ## A238837.P8184312017779243180

`A020650(A059893(n+1))-A036987(n)`
-/

namespace A238837.P8184312017779243180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020650 (A059893 (n + 1)).toNat - A036987 n

end

end A238837.P8184312017779243180

namespace A238837

/-- `A020650(A059893(n+1))-A036987(n)` -/
def P8184312017779243180.Spec : Prop :=
  ∀ n, P8184312017779243180.a n = A238837 (n + 1)

end A238837

/-! ## A238837.P13627435807458785418

`A071766(A063946(n)+1)-A000007(n)`
-/

namespace A238837.P13627435807458785418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071766 (A063946 n + 1).toNat - A000007 n

end

end A238837.P13627435807458785418

namespace A238837

/-- `A071766(A063946(n)+1)-A000007(n)` -/
def P13627435807458785418.Spec : Prop :=
  ∀ n, P13627435807458785418.a n = A238837 (n + 1)

end A238837

/-! ## A238837.P13950691861040207833

`A020650(A059893(n+1))-A209229(n+1)`
-/

namespace A238837.P13950691861040207833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020650 (A059893 (n + 1)).toNat - A209229 (n + 1)

end

end A238837.P13950691861040207833

namespace A238837

/-- `A020650(A059893(n+1))-A209229(n+1)` -/
def P13950691861040207833.Spec : Prop :=
  ∀ n, P13950691861040207833.a n = A238837 (n + 1)

end A238837

/-! ## A238837.P8428876323227946342

`A245326(A117120(n+1))-A036987(n)`
-/

namespace A238837.P8428876323227946342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245326 (A117120 (n + 1)).toNat - A036987 n

end

end A238837.P8428876323227946342

namespace A238837

/-- `A245326(A117120(n+1))-A036987(n)` -/
def P8428876323227946342.Spec : Prop :=
  ∀ n, P8428876323227946342.a n = A238837 (n + 1)

end A238837

/-!
# A238838: Number of 2n X 2n addition squares in which every digram (s,s;), s' != s, appears once horizontally and once vertically.

The programs for A238838, there is no canonical definition to state claims against.
-/

/-! ## A238838.P12292083672314841361

`A048296(A007840(n+1))*A053657(2*n+1)`
-/

namespace A238838.P12292083672314841361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048296 (A007840 (n + 1)).toNat * A053657 (2 * n + 1)

end

end A238838.P12292083672314841361

/-!
# A238844: Combinatorial configuration types of n (unlabeled) queens on a square board.

The programs for A238844, there is no canonical definition to state claims against.
-/

/-! ## A238844.P12470276052057387225

`A306736(n+1)-A065843(A007282(n+1))`
-/

namespace A238844.P12470276052057387225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306736 (n + 1) - A065843 (A007282 (n + 1)).toNat

end

end A238844.P12470276052057387225

/-!
# A238845: Prefix overlap between binary expansions of n and n+1.

The programs for A238845, the canonical program `A238845.P1323273595676224108` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238845 has offset 0).

The definition of A238845 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238845.P9021058406632365212

`log2(abs(Δ[A280995(n)]))`
-/

namespace A238845.P9021058406632365212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280995 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (|f1 (n + 1) - f1 n| : ℝ)

end

end A238845.P9021058406632365212

namespace A238845

/-- `log2(abs(Δ[A280995(n)]))` -/
def P9021058406632365212.Spec : Prop :=
  ∀ n, P9021058406632365212.a n = (A238845 n : ℝ)

end A238845

/-! ## A238845.P11761507696831125649

`val(A265026(1+n), 2)`
-/

namespace A238845.P11761507696831125649
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A265026 (1 + n)).toNat 2

end

end A238845.P11761507696831125649

namespace A238845

/-- `val(A265026(1+n), 2)` -/
def P11761507696831125649.Spec : Prop :=
  ∀ n, (P11761507696831125649.a n : ℤ) = A238845 n

end A238845

/-! ## A238845.P1323273595676224108

`abs(val(n+1, 2)+1-A070939(n))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A238845

/-- `abs(val(n+1, 2)+1-A070939(n))` -/
def P1323273595676224108.Spec : Prop :=
  ∀ n, P1323273595676224108.a n = A238845 n

theorem P1323273595676224108.correct : P1323273595676224108.Spec := by
  intro n
  simp only [A238845]

end A238845

/-! ## A238845.P14556231153020980558

`A070939(floor(n/(xor(n, n+1)+1)))%Δ[n²]`
-/

namespace A238845.P14556231153020980558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070939 ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋.toNat) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A238845.P14556231153020980558

namespace A238845

/-- `A070939(floor(n/(xor(n, n+1)+1)))%Δ[n²]` -/
def P14556231153020980558.Spec : Prop :=
  ∀ n, P14556231153020980558.a n = A238845 n

end A238845

/-! ## A238845.P8309446712451411556

`∑[A036987(n)]-A091090(n)`
-/

namespace A238845.P8309446712451411556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A091090 n

end

end A238845.P8309446712451411556

namespace A238845

/-- `∑[A036987(n)]-A091090(n)` -/
def P8309446712451411556.Spec : Prop :=
  ∀ n, P8309446712451411556.a n = A238845 n

end A238845

/-! ## A238845.P16550079156141500010

`A113473(n+1)-A091090(n)`
-/

namespace A238845.P16550079156141500010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113473 (n + 1) - A091090 n

end

end A238845.P16550079156141500010

namespace A238845

/-- `A113473(n+1)-A091090(n)` -/
def P16550079156141500010.Spec : Prop :=
  ∀ n, P16550079156141500010.a n = A238845 n

end A238845

/-! ## A238845.P14256529041790849830

`A070940(n+1)-A267442(n)`
-/

namespace A238845.P14256529041790849830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070940 (n + 1) - A267442 n

end

end A238845.P14256529041790849830

namespace A238845

/-- `A070940(n+1)-A267442(n)` -/
def P14256529041790849830.Spec : Prop :=
  ∀ n, P14256529041790849830.a n = A238845 n

end A238845

/-! ## A238845.P4334799613912888314

`A000523((n+1)/A135517(n))`
-/

namespace A238845.P4334799613912888314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A135517 n : ℚ))).toNat

end

end A238845.P4334799613912888314

namespace A238845

/-- `A000523((n+1)/A135517(n))` -/
def P4334799613912888314.Spec : Prop :=
  ∀ n, P4334799613912888314.a n = A238845 n

end A238845

/-! ## A238845.P6082863405569232128

`abs(A001511(n+1)-A070939(n))`
-/

namespace A238845.P6082863405569232128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001511 (n + 1) - A070939 n|

end

end A238845.P6082863405569232128

namespace A238845

/-- `abs(A001511(n+1)-A070939(n))` -/
def P6082863405569232128.Spec : Prop :=
  ∀ n, P6082863405569232128.a n = A238845 n

end A238845

/-! ## A238845.P9841093710943761773

`A000523(n+1)+1-A091090(n)`
-/

namespace A238845.P9841093710943761773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 1) + (1 - A091090 n)

end

end A238845.P9841093710943761773

namespace A238845

/-- `A000523(n+1)+1-A091090(n)` -/
def P9841093710943761773.Spec : Prop :=
  ∀ n, P9841093710943761773.a n = A238845 n

end A238845

/-! ## A238845.P8604355036334490405

`A319855(n+1)-A339823(n+1)`
-/

namespace A238845.P8604355036334490405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319855 (n + 1) - A339823 (n + 1)

end

end A238845.P8604355036334490405

namespace A238845

/-- `A319855(n+1)-A339823(n+1)` -/
def P8604355036334490405.Spec : Prop :=
  ∀ n, P8604355036334490405.a n = A238845 n

end A238845

/-! ## A238845.P13847017120591457195

`val(A035928(n+1)-A036044(n), 2)`
-/

namespace A238845.P13847017120591457195
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A035928 (n + 1) - A036044 n).toNat 2

end

end A238845.P13847017120591457195

namespace A238845

/-- `val(A035928(n+1)-A036044(n), 2)` -/
def P13847017120591457195.Spec : Prop :=
  ∀ n, (P13847017120591457195.a n : ℤ) = A238845 n

end A238845

/-! ## A238845.P4766750521421933164

`abs(∏{e}[2*n+1-A006257(n), #]-A001511(n+1))`
-/

namespace A238845.P4766750521421933164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - A006257 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ) - A001511 (n + 1)|

end

end A238845.P4766750521421933164

namespace A238845

/-- `abs(∏{e}[2*n+1-A006257(n), #]-A001511(n+1))` -/
def P4766750521421933164.Spec : Prop :=
  ∀ n, P4766750521421933164.a n = A238845 n

end A238845

/-! ## A238845.P12788524350320397201

`A000523(n+1)-A000523(A135517(n))`
-/

namespace A238845.P12788524350320397201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 1) - A000523 (A135517 n).toNat

end

end A238845.P12788524350320397201

namespace A238845

/-- `A000523(n+1)-A000523(A135517(n))` -/
def P12788524350320397201.Spec : Prop :=
  ∀ n, P12788524350320397201.a n = A238845 n

end A238845

/-! ## A238845.P192202541538708214

`abs(A001511(n+1)-(A023416(n)+A000120(n)))`
-/

namespace A238845.P192202541538708214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001511 (n + 1) - (A023416 n + A000120 n)|

end

end A238845.P192202541538708214

namespace A238845

/-- `abs(A001511(n+1)-(A023416(n)+A000120(n)))` -/
def P192202541538708214.Spec : Prop :=
  ∀ n, P192202541538708214.a n = A238845 n

end A238845

/-! ## A238845.P9566858872700824034

`A000523(n+1)+A070940(n+1)-A070939(n)`
-/

namespace A238845.P9566858872700824034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 1) + (A070940 (n + 1) - A070939 n)

end

end A238845.P9566858872700824034

namespace A238845

/-- `A000523(n+1)+A070940(n+1)-A070939(n)` -/
def P9566858872700824034.Spec : Prop :=
  ∀ n, P9566858872700824034.a n = A238845 n

end A238845

/-! ## A238845.P16023615052245079251

`A070940(n+1)-A035327(n)/A080079(n+1)`
-/

namespace A238845.P16023615052245079251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070940 (n + 1) : ℚ) - (A035327 n : ℚ) / (A080079 (n + 1) : ℚ)

end

end A238845.P16023615052245079251

namespace A238845

/-- `A070940(n+1)-A035327(n)/A080079(n+1)` -/
def P16023615052245079251.Spec : Prop :=
  ∀ n, P16023615052245079251.a n = (A238845 n : ℚ)

end A238845

/-! ## A238845.P9865109047551863524

`val(Δ[A048701(n)], 2)`
-/

namespace A238845.P9865109047551863524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048701 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A238845.P9865109047551863524

namespace A238845

/-- `val(Δ[A048701(n)], 2)` -/
def P9865109047551863524.Spec : Prop :=
  ∀ n, (P9865109047551863524.a n : ℤ) = A238845 n

end A238845

/-! ## A238845.P15676726167569865712

`val(Δ[A048702(n)], 2)`
-/

namespace A238845.P15676726167569865712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048702 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A238845.P15676726167569865712

namespace A238845

/-- `val(Δ[A048702(n)], 2)` -/
def P15676726167569865712.Spec : Prop :=
  ∀ n, (P15676726167569865712.a n : ℤ) = A238845 n

end A238845

/-! ## A238845.P198011779251126674

`val(Δ[A342036(n)], 2)`
-/

namespace A238845.P198011779251126674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342036 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A238845.P198011779251126674

namespace A238845

/-- `val(Δ[A342036(n)], 2)` -/
def P198011779251126674.Spec : Prop :=
  ∀ n, (P198011779251126674.a n : ℤ) = A238845 n

end A238845

/-!
# A238846: Expansion of (1-2*x)/(1-3*x+x^2)^2.

The programs for A238846, the canonical program `A238846.P8140967244062019446` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238846 has offset 0).

The definition of A238846 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x)/(1-6x+11x^2-6x^3+x^4))` (program `A238846.P8140967244062019446`, by `A238846.P8140967244062019446.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A238846.P8140967244062019446

`ogf((1-2x)/(1-6x+11x^2-6x^3+x^4))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A238846

/-- `ogf((1-2x)/(1-6x+11x^2-6x^3+x^4))` -/
def P8140967244062019446.Spec : Prop :=
  ∀ n, P8140967244062019446.a n = A238846 n

theorem P8140967244062019446.correct : P8140967244062019446.Spec := by
  intro n
  simp only [A238846]

end A238846

/-! ## A238846.P5560626772614435074

`3*a(n-1)-a(n-2)+A001519(n)` with `a(0)=1, a(1)=4`
-/

namespace A238846.P5560626772614435074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  3 * a (n - 1) - a (n - 2) + A001519 n

end

end A238846.P5560626772614435074

namespace A238846

/-- `3*a(n-1)-a(n-2)+A001519(n)` -/
def P5560626772614435074.Spec : Prop :=
  ∀ n, P5560626772614435074.a n = A238846 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5560626772614435074.correct : P5560626772614435074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A238846] [A238846.P5560626772614435074.a, A238846.P8140967244062019446.a] [A001519, A001519.P3024448327137573148.a]

end A238846

/-! ## A238846.P58160861527984233

`6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=13, a(3)=40`
-/

namespace A238846.P58160861527984233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 13, 40] fun n a =>
  6 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3) - a (n - 4)

end

end A238846.P58160861527984233

namespace A238846

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` -/
def P58160861527984233.Spec : Prop :=
  ∀ n, P58160861527984233.a n = A238846 n

/-- Found by the tactic `generating_function`. -/
theorem P58160861527984233.correct : P58160861527984233.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238846, Nat.add_sub_cancel, A238846.P58160861527984233.a, A238846.P8140967244062019446.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A238846

/-! ## A238846.P10250392633619904415

`2*A001870(n)-A001871(n)`
-/

namespace A238846.P10250392633619904415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001870 n - A001871 n

end

end A238846.P10250392633619904415

namespace A238846

/-- `2*A001870(n)-A001871(n)` -/
def P10250392633619904415.Spec : Prop :=
  ∀ n, P10250392633619904415.a n = A238846 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10250392633619904415.correct : P10250392633619904415.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238846, Nat.add_sub_cancel, A238846.P10250392633619904415.a, A238846.P8140967244062019446.a, A001870, A001870.P8517268419378659254.a, A001871, A001871.P11548629244035987798.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2] [1, -6, 11, -6, 1] [1] [1, -6, 11, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -6, 11, -6, 1] [1] [1, -6, 11, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -6, 11, -6, 1] [1] [1, -6, 11, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238846

/-! ## A238846.P13889039982993058454

`∑[∑[A094864(n)]]`
-/

namespace A238846.P13889039982993058454
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094864 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238846.P13889039982993058454

namespace A238846

/-- `∑[∑[A094864(n)]]` -/
def P13889039982993058454.Spec : Prop :=
  ∀ n, P13889039982993058454.a n = A238846 n

end A238846

/-! ## A238846.P12753188413636336863

`∑[A059502(n+1)]`
-/

namespace A238846.P12753188413636336863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059502 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238846.P12753188413636336863

namespace A238846

/-- `∑[A059502(n+1)]` -/
def P12753188413636336863.Spec : Prop :=
  ∀ n, P12753188413636336863.a n = A238846 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12753188413636336863.correct : P12753188413636336863.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238846, Nat.add_sub_cancel, A238846.P12753188413636336863.f1, A238846.P12753188413636336863.a, A238846.P8140967244062019446.a, A059502, A059502.P10283954321853873557.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -2] [1, -6, 11, -6, 1] [1, -1] [1, -7, 17, -17, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, -3, 2] [1, -6, 11, -6, 1] [1] [1, -6, 11, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238846

/-! ## A238846.P14568709812426897638

`A116845(n+2)-1`
-/

namespace A238846.P14568709812426897638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116845 (n + 2) - 1

end

end A238846.P14568709812426897638

namespace A238846

/-- `A116845(n+2)-1` -/
def P14568709812426897638.Spec : Prop :=
  ∀ n, P14568709812426897638.a n = A238846 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14568709812426897638.correct : P14568709812426897638.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238846, Nat.add_sub_cancel, A238846.P14568709812426897638.a, A238846.P8140967244062019446.a, A116845, A116845.P16676049407834793497.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, -2] [1, -6, 11, -6, 1] [1, -7, 17, -17, 7, -1] [1, -13, 70, -202, 339, -339, 202, -70, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238846

/-! ## A238846.P13148807119901971595

`A279735(n+2)/2`
-/

namespace A238846.P13148807119901971595
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A279735 (n + 2) : ℚ) / 2

end

end A238846.P13148807119901971595

namespace A238846

/-- `A279735(n+2)/2` -/
def P13148807119901971595.Spec : Prop :=
  ∀ n, P13148807119901971595.a n = (A238846 n : ℚ)

end A238846

/-! ## A238846.P34217281481793016

`∑[A102702(2*n)/2]`
-/

namespace A238846.P34217281481793016
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102702 (2 * n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238846.P34217281481793016

namespace A238846

/-- `∑[A102702(2*n)/2]` -/
def P34217281481793016.Spec : Prop :=
  ∀ n, P34217281481793016.a n = (A238846 n : ℚ)

end A238846

/-! ## A238846.P4614489162150865437

`A006367(2*n+3)/2`
-/

namespace A238846.P4614489162150865437
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006367 (2 * n + 3) : ℚ) / 2

end

end A238846.P4614489162150865437

namespace A238846

/-- `A006367(2*n+3)/2` -/
def P4614489162150865437.Spec : Prop :=
  ∀ n, P4614489162150865437.a n = (A238846 n : ℚ)

end A238846

/-! ## A238846.P5558754838153244271

`∑{#}[n+1, C(n+1, #)*A029907(#)]`
-/

namespace A238846.P5558754838153244271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A029907 k

end

end A238846.P5558754838153244271

namespace A238846

/-- `∑{#}[n+1, C(n+1, #)*A029907(#)]` -/
def P5558754838153244271.Spec : Prop :=
  ∀ n, P5558754838153244271.a n = A238846 n

end A238846

/-! ## A238846.P14286599112699648616

`A038731(n)+A001906(n)`
-/

namespace A238846.P14286599112699648616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038731 n + A001906 n

end

end A238846.P14286599112699648616

namespace A238846

/-- `A038731(n)+A001906(n)` -/
def P14286599112699648616.Spec : Prop :=
  ∀ n, P14286599112699648616.a n = A238846 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14286599112699648616.correct : P14286599112699648616.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238846, Nat.add_sub_cancel, A238846.P14286599112699648616.a, A238846.P8140967244062019446.a, A001906, A001906.P15149022156944616941.a, A038731, A038731.P6700874595404502670.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2] [1, -6, 11, -6, 1] [1] [1, -6, 11, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238846

/-! ## A238846.P7964563588090631813

`∑[record[A059502(A008676(n))]]`
-/

namespace A238846.P7964563588090631813
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059502 (A008676 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238846.P7964563588090631813

namespace A238846

/-- `∑[record[A059502(A008676(n))]]` -/
def P7964563588090631813.Spec : Prop :=
  ∀ n, P7964563588090631813.a n = A238846 n

end A238846

/-! ## A238846.P9377181261594603667

`A038731(n)+Δ[A001519(n)]`
-/

namespace A238846.P9377181261594603667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038731 n + (f1 (n + 1) - f1 n)

end

end A238846.P9377181261594603667

namespace A238846

/-- `A038731(n)+Δ[A001519(n)]` -/
def P9377181261594603667.Spec : Prop :=
  ∀ n, P9377181261594603667.a n = A238846 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9377181261594603667.correct : P9377181261594603667.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238846, Nat.add_sub_cancel, A238846.P9377181261594603667.f1, A238846.P9377181261594603667.a, A238846.P8140967244062019446.a, A001519, A001519.P3024448327137573148.a, A038731, A038731.P6700874595404502670.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2] [1, -6, 11, -6, 1] [1] [1, -6, 11, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238846

/-! ## A238846.P14046203780161891346

`record[A006367(n)/A141056(n)]`
-/

namespace A238846.P14046203780161891346
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006367 n : ℚ) / (A141056 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238846.P14046203780161891346

namespace A238846

/-- `record[A006367(n)/A141056(n)]` -/
def P14046203780161891346.Spec : Prop :=
  ∀ n, P14046203780161891346.a n = (A238846 n : ℚ)

end A238846

/-! ## A238846.P6678665464750467509

`A038731(n)+A000045(2*n)`
-/

namespace A238846.P6678665464750467509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038731 n + A000045 (2 * n)

end

end A238846.P6678665464750467509

namespace A238846

/-- `A038731(n)+A000045(2*n)` -/
def P6678665464750467509.Spec : Prop :=
  ∀ n, P6678665464750467509.a n = A238846 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6678665464750467509.correct : P6678665464750467509.Spec := by
  sequence_tactic Tactics.window7_closers_references [A238846] [A238846.P6678665464750467509.a, A238846.P8140967244062019446.a] [A000045, A000045.P11838749114346432762.a, A038731, A038731.P6700874595404502670.a]

end A238846

/-! ## A238846.P12485085475057491474

`A094966(2*n)+A038731(n)`
-/

namespace A238846.P12485085475057491474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094966 (2 * n) + A038731 n

end

end A238846.P12485085475057491474

namespace A238846

/-- `A094966(2*n)+A038731(n)` -/
def P12485085475057491474.Spec : Prop :=
  ∀ n, P12485085475057491474.a n = A238846 n

end A238846

/-! ## A238846.P2129948179141692498

`A094864(n+1)-A001519(n+1)`
-/

namespace A238846.P2129948179141692498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094864 (n + 1) - A001519 (n + 1)

end

end A238846.P2129948179141692498

namespace A238846

/-- `A094864(n+1)-A001519(n+1)` -/
def P2129948179141692498.Spec : Prop :=
  ∀ n, P2129948179141692498.a n = A238846 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2129948179141692498.correct : P2129948179141692498.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238846, Nat.add_sub_cancel, A238846.P2129948179141692498.a, A238846.P8140967244062019446.a, A001519, A001519.P3024448327137573148.a, A094864, A094864.P4837053295833192980.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2] [1, -6, 11, -6, 1] [1] [1, -6, 11, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238846

/-! ## A238846.P4568368012846300372

`A059502(n+2)-A059505(n+1)`
-/

namespace A238846.P4568368012846300372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059502 (n + 2) - A059505 (n + 1)

end

end A238846.P4568368012846300372

namespace A238846

/-- `A059502(n+2)-A059505(n+1)` -/
def P4568368012846300372.Spec : Prop :=
  ∀ n, P4568368012846300372.a n = A238846 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4568368012846300372.correct : P4568368012846300372.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A238846, Nat.add_sub_cancel, A238846.P4568368012846300372.a, A238846.P8140967244062019446.a, A059502, A059502.P10283954321853873557.a, A059505, A059505.P6125141901206031610.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2] [1, -6, 11, -6, 1] [1] [1, -6, 11, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, -3, 2] [1, -6, 11, -6, 1] [1] [1, -6, 11, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A238846

/-! ## A238846.P6324167556776637839

`A129722(2*n)+A001906(n+1)`
-/

namespace A238846.P6324167556776637839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129722 (2 * n) + A001906 (n + 1)

end

end A238846.P6324167556776637839

namespace A238846

/-- `A129722(2*n)+A001906(n+1)` -/
def P6324167556776637839.Spec : Prop :=
  ∀ n, P6324167556776637839.a n = A238846 n

end A238846

/-!
# A238847: Smallest k such that k*n^3 + 1 is prime.

The programs for A238847, there is no canonical definition to state claims against.
-/

/-! ## A238847.P14636084327339403712

`A034693(Δ[∑[n]²])`
-/

namespace A238847.P14636084327339403712
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034693 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A238847.P14636084327339403712

/-!
# A238848: Smallest k such that k*n^3 - 1 is prime.

The programs for A238848, there is no canonical definition to state claims against.
-/

/-! ## A238848.P4578327431488597170

`A053989(Δ[∑[n]²])`
-/

namespace A238848.P4578327431488597170
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053989 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A238848.P4578327431488597170

/-! ## A238848.P1273625720484832261

`A053989(floor(sqrt((n+1)^6+3)))+floor(acot(n))`
-/

namespace A238848.P1273625720484832261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053989 (Nat.sqrt ((n + 1) ^ 6 + 3)) + ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A238848.P1273625720484832261

/-!
# A238849: Smallest k such that k*n^3 - 1 and k*n^3 + 1 are twin primes.

The programs for A238849, there is no canonical definition to state claims against.
-/

/-! ## A238849.P16478147269393232580

`A071558(Δ[∑[n]²])`
-/

namespace A238849.P16478147269393232580
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071558 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A238849.P16478147269393232580

/-! ## A238849.P16936463875882065130

`ceil(acot(n))*A071558(A184628(n+1))`
-/

namespace A238849.P16936463875882065130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (n : ℝ)⌉ * A071558 (A184628 (n + 1)).toNat

end

end A238849.P16936463875882065130

/-! ## A238849.P2347440152844210034

`A071256(A000578(n+1))/A000578(n+1)`
-/

namespace A238849.P2347440152844210034
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071256 (A000578 (n + 1)).toNat : ℚ) / (A000578 (n + 1) : ℚ)

end

end A238849.P2347440152844210034

/-!
# A238850: Right-truncatable reversible primes in base 10.

The programs for A238850, there is no canonical definition to state claims against.
-/

/-! ## A238850.P16316344755119484612

`p?[A151764(A024770(n+1))]`
-/

namespace A238850.P16316344755119484612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151764 (A024770 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A238850.P16316344755119484612

/-! ## A238850.P8062406757659312646

`∩[A007500(n+1), A024770(n+1)]`
-/

namespace A238850.P8062406757659312646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007500 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024770 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238850.P8062406757659312646

/-! ## A238850.P8059472286376432986

`∩[A024770(n+1), A062895(n+1)]`
-/

namespace A238850.P8059472286376432986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062895 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238850.P8059472286376432986

/-! ## A238850.P16881948691144532550

`∩[A024770(n+1), A069706(n+1)]`
-/

namespace A238850.P16881948691144532550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069706 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238850.P16881948691144532550

/-! ## A238850.P464576808501620337

`∩[A024770(n+1), A074895(n+1)]`
-/

namespace A238850.P464576808501620337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074895 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238850.P464576808501620337

/-!
# A238851: Right-truncatable, reversible primes in base 16.

The programs for A238851, there is no canonical definition to state claims against.
-/

/-! ## A238851.P579415481860579104

`A000040(∑[A008287(C(n, 4))])`
-/

namespace A238851.P579415481860579104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008287 (Nat.choose n 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A238851.P579415481860579104

/-! ## A238851.P7225339121284222487

`filter[A103144(n+1), A119981(#)]`
-/

namespace A238851.P7225339121284222487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103144 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A119981 (f1 j).toNat = 1) n)

end

end A238851.P7225339121284222487

/-! ## A238851.P2087034745028057176

`filter[A384744(n+1), A119981(#)]`
-/

namespace A238851.P2087034745028057176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384744 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A119981 (f1 j).toNat = 1) n)

end

end A238851.P2087034745028057176

/-! ## A238851.P3079355065908530215

`p?[∑[A325471(A325511(2*(n+1)))]]`
-/

namespace A238851.P3079355065908530215
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325471 (A325511 (2 * (n + 1))).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A238851.P3079355065908530215

/-!
# A238852: Right-truncatable, reversible primes in base 100.

The programs for A238852, there is no canonical definition to state claims against.
-/

/-! ## A238852.P13157276999540964369

`∩[A061022(n+1), A387963(n+1)]`
-/

namespace A238852.P13157276999540964369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A238852.P13157276999540964369

/-!
# A238856: Number of digits of the largest right-truncatable reversible prime in base n.

The programs for A238856, there is no canonical definition to state claims against.
-/

/-! ## A238856.P778841508966020373

`A007302(lcm(A005449(n), A098850(n)))`
-/

namespace A238856.P778841508966020373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007302 (Int.lcm (A005449 n) (A098850 n))

end

end A238856.P778841508966020373

/-! ## A238856.P2231572780328534254

`A001222(lcm(A202349(n+1), A310761(n)))`
-/

namespace A238856.P2231572780328534254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.lcm (A202349 (n + 1)) (A310761 n))

end

end A238856.P2231572780328534254

/-! ## A238856.P1383809747888341944

`A329362(lcm(A121855(3*n), A329362(n)))`
-/

namespace A238856.P1383809747888341944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329362 (Int.lcm (A121855 (3 * n)) (A329362 n))

end

end A238856.P1383809747888341944

/-! ## A238856.P11590150771024423515

`A057514(A134617(3*n+2)*A243071(n+1))`
-/

namespace A238856.P11590150771024423515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057514 (A134617 (3 * n + 2) * A243071 (n + 1)).toNat

end

end A238856.P11590150771024423515

/-! ## A238856.P11917747092693518116

`A265744(A134331(n+1)^(A327939(2*n+3)+1))`
-/

namespace A238856.P11917747092693518116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265744 (SequenceMachineLib.roundAway ((A134331 (n + 1) : ℚ) ^ (A327939 (2 * n + 3) + 1 : ℤ))).toNat

end

end A238856.P11917747092693518116

/-!
# A238857: Array read by rows: row n lists total number of m-digit right-truncatable reversible primes in base n.

The programs for A238857, there is no canonical definition to state claims against.
-/

/-! ## A238857.P12547687181897458542

`A327624(3*(n+1))%A327669(A327664(n))`
-/

namespace A238857.P12547687181897458542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A327624 (3 * (n + 1))) (A327669 (A327664 n).toNat)

end

end A238857.P12547687181897458542

/-!
# A238858: Triangle T(n,k) read by rows: T(n,k) is the number of length-n ascent sequences with exactly k descents.

The programs for A238858, there is no canonical definition to state claims against.
-/

/-! ## A238858.P11928223579589636220

`A000120(A005582(A158830(n+1)))`
-/

namespace A238858.P11928223579589636220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A005582 (A158830 (n + 1)).toNat).toNat

end

end A238858.P11928223579589636220

/-! ## A238858.P10021646697153192585

`A086971(C(A073256(2*n+5), A238121(n)))`
-/

namespace A238858.P10021646697153192585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (Nat.choose (A073256 (2 * n + 5)).toNat (A238121 n).toNat)

end

end A238858.P10021646697153192585

/-! ## A238858.P7149348430582671005

`A341904(n)%A069544(A359907(3*n+4))`
-/

namespace A238858.P7149348430582671005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A341904 n) (A069544 (A359907 (3 * n + 4)).toNat)

end

end A238858.P7149348430582671005

/-!
# A238859: Compositions with subdiagonal growth: number of compositions (p0, p1, p2, ...) of n with pi - p0 <= i.

The programs for A238859, there is no canonical definition to state claims against.
-/

/-! ## A238859.P2295680307784441308

`A171682(n+1)+A000007(n)-A008930(n)`
-/

namespace A238859.P2295680307784441308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171682 (n + 1) + (A000007 n - A008930 n)

end

end A238859.P2295680307784441308

/-! ## A238859.P15442119925051558284

`A171682(n+1)+A008930(n)*A057428(n)`
-/

namespace A238859.P15442119925051558284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171682 (n + 1) + A008930 n * A057428 n

end

end A238859.P15442119925051558284

/-! ## A238859.P4020372238481839811

`A171682(n+1)-A008930(n)*A057427(n)`
-/

namespace A238859.P4020372238481839811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171682 (n + 1) - A008930 n * A057427 n

end

end A238859.P4020372238481839811

/-! ## A238859.P9840677516014798939

`A171682(n+1)+A008683(A008574(n))-A008930(n)`
-/

namespace A238859.P9840677516014798939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171682 (n + 1) + (A008683 (A008574 n).toNat - A008930 n)

end

end A238859.P9840677516014798939

/-! ## A238859.P15024643893289751433

`A171682(n+1)-A008930(n)%A000079(n)`
-/

namespace A238859.P15024643893289751433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171682 (n + 1) - Int.tmod (A008930 n) (A000079 n)

end

end A238859.P15024643893289751433

/-!
# A238860: Partitions with superdiagonal growth: number of partitions (p0, p1, p2, ...) of n with pi - p0 >= i.

The programs for A238860, there is no canonical definition to state claims against.
-/

/-! ## A238860.P18206831419155700007

`∑[A005044(n)]-A073097(A130315(n+1))`
-/

namespace A238860.P18206831419155700007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A073097 (A130315 (n + 1)).toNat

end

end A238860.P18206831419155700007

/-!
# A238861: Compositions with superdiagonal growth: number of compositions (p0, p1, p2, ...) of n with pi - p0 >= i.

The programs for A238861, there is no canonical definition to state claims against.
-/

/-! ## A238861.P9459096633831764041

`A000196(A247143(n)+A001383(n))`
-/

namespace A238861.P9459096633831764041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A247143 n + A001383 n).toNat

end

end A238861.P9459096633831764041

/-! ## A238861.P2369029292792030332

`A139338(A237834(n+1)+1)`
-/

namespace A238861.P2369029292792030332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139338 (A237834 (n + 1) + 1).toNat

end

end A238861.P2369029292792030332

/-! ## A238861.P16448615503730264636

`A112318(A027193(n)+A003982(n))`
-/

namespace A238861.P16448615503730264636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112318 (A027193 n + A003982 n).toNat

end

end A238861.P16448615503730264636

/-! ## A238861.P5241736888795235612

`A316846(A002990(n+1))`
-/

namespace A238861.P5241736888795235612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316846 (A002990 (n + 1)).toNat

end

end A238861.P5241736888795235612

/-! ## A238861.P12543989247367339952

`A316843(A130131(n+1))`
-/

namespace A238861.P12543989247367339952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316843 (A130131 (n + 1)).toNat

end

end A238861.P12543989247367339952

/-!
# A238862: Inverse permutation to A239965.

The programs for A238862, there is no canonical definition to state claims against.
-/

/-! ## A238862.P14410116866446186933

`A065855(A240024(n+1))+1`
-/

namespace A238862.P14410116866446186933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065855 (A240024 (n + 1)).toNat + 1

end

end A238862.P14410116866446186933

/-! ## A238862.P16918367318060657450

`A240024(1+n)-A000720(A240024(n+1))`
-/

namespace A238862.P16918367318060657450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240024 (1 + n) - A000720 (A240024 (n + 1)).toNat

end

end A238862.P16918367318060657450

/-! ## A238862.P6941201115003591274

`fo[A239965(n+1)-1]+1`
-/

namespace A238862.P6941201115003591274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239965 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A238862.P6941201115003591274

/-! ## A238862.P17881253808658627278

`A022447(A240024(1+n))`
-/

namespace A238862.P17881253808658627278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022447 (A240024 (1 + n)).toNat

end

end A238862.P17881253808658627278

/-! ## A238862.P11244919261209201139

`A026233(A240024(n+1))`
-/

namespace A238862.P11244919261209201139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026233 (A240024 (n + 1)).toNat

end

end A238862.P11244919261209201139

/-!
# A238863: Number of partitions of n where the difference between consecutive parts is at most 3.

The programs for A238863, there is no canonical definition to state claims against.
-/

/-! ## A238863.P16170556717270234847

`A083375(A001255(n))`
-/

namespace A238863.P16170556717270234847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083375 (A001255 n).toNat

end

end A238863.P16170556717270234847

/-! ## A238863.P5469768929980361262

`A366066(A261562(n))`
-/

namespace A238863.P5469768929980361262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366066 (A261562 n).toNat

end

end A238863.P5469768929980361262

/-! ## A238863.P11569693183880720490

`A092982(A238374(n))`
-/

namespace A238863.P11569693183880720490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092982 (A238374 n).toNat

end

end A238863.P11569693183880720490

/-! ## A238863.P9332809338251338050

`A337769(A000041(n))`
-/

namespace A238863.P9332809338251338050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337769 (A000041 n).toNat

end

end A238863.P9332809338251338050

/-!
# A238864: Number of partitions of n where the difference between consecutive parts is at most 4.

The programs for A238864, there is no canonical definition to state claims against.
-/

/-! ## A238864.P5830163270960346412

`∑[A048766(A095368(n+3))]`
-/

namespace A238864.P5830163270960346412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A095368 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A238864.P5830163270960346412

/-! ## A238864.P14631277992033424208

`A280937(n)+A025469(A001255(n))`
-/

namespace A238864.P14631277992033424208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280937 n + A025469 (A001255 n).toNat

end

end A238864.P14631277992033424208

/-! ## A238864.P2447189083832108521

`A280937(n)+A116378(A077168(n))`
-/

namespace A238864.P2447189083832108521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280937 n + A116378 (A077168 n).toNat

end

end A238864.P2447189083832108521

/-! ## A238864.P13442025044386948495

`A280937(n)+A126010(A075657(n+1))`
-/

namespace A238864.P13442025044386948495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280937 n + A126010 (A075657 (n + 1)).toNat

end

end A238864.P13442025044386948495

/-! ## A238864.P12744963411233788360

`A280937(n)+A104853(A350260(n))`
-/

namespace A238864.P12744963411233788360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280937 n + A104853 (A350260 n).toNat

end

end A238864.P12744963411233788360

/-!
# A238865: Number of partitions of n where the difference between consecutive parts is at most 5.

The programs for A238865, there is no canonical definition to state claims against.
-/

/-! ## A238865.P6920212464854052084

`A003056(A309267(n)-a(n-1)+1)` with `a(0)=1`
-/

namespace A238865.P6920212464854052084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003056 (A309267 n - a (n - 1) + 1).toNat

end

end A238865.P6920212464854052084

/-! ## A238865.P8608832343733261540

`A002024(A000930(n)*A033638(n))`
-/

namespace A238865.P8608832343733261540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A000930 n * A033638 n).toNat

end

end A238865.P8608832343733261540

/-! ## A238865.P15160012702622875405

`A000194(A298407(n))`
-/

namespace A238865.P15160012702622875405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A298407 n).toNat

end

end A238865.P15160012702622875405

/-! ## A238865.P17178491015028999065

`A057554(A158162(n+2))`
-/

namespace A238865.P17178491015028999065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057554 (A158162 (n + 2)).toNat

end

end A238865.P17178491015028999065

/-! ## A238865.P15829486528276572434

`A337101(A158164(n+2))`
-/

namespace A238865.P15829486528276572434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337101 (A158164 (n + 2)).toNat

end

end A238865.P15829486528276572434

/-!
# A238866: Number of partitions of n where the difference between consecutive parts is at most 6.

The programs for A238866, there is no canonical definition to state claims against.
-/

/-! ## A238866.P10564095069179602912

`A162781(A076921(n+1))+A027341(n)`
-/

namespace A238866.P10564095069179602912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162781 (A076921 (n + 1)).toNat + A027341 n

end

end A238866.P10564095069179602912

/-! ## A238866.P1698825350928559332

`A000041(n)-A351831(A218027(n+3))`
-/

namespace A238866.P1698825350928559332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A351831 (A218027 (n + 3)).toNat

end

end A238866.P1698825350928559332

/-! ## A238866.P13677398275699589039

`A003056(A174465(n)+A131689(n))`
-/

namespace A238866.P13677398275699589039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A174465 n + A131689 n).toNat

end

end A238866.P13677398275699589039

/-! ## A238866.P13019369453294089757

`A325400(A008630(n))`
-/

namespace A238866.P13019369453294089757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325400 (A008630 n).toNat

end

end A238866.P13019369453294089757

/-! ## A238866.P12485688966251675316

`A338331(A347573(n))`
-/

namespace A238866.P12485688966251675316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338331 (A347573 (n + 21)).toNat

end

end A238866.P12485688966251675316

/-!
# A238867: Number of partitions of n where the difference between consecutive parts is at most 7.

The programs for A238867, there is no canonical definition to state claims against.
-/

/-! ## A238867.P2685942407079606200

`A167520(A115671(n))+A000701(n)`
-/

namespace A238867.P2685942407079606200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167520 (A115671 n).toNat + A000701 n

end

end A238867.P2685942407079606200

/-! ## A238867.P7171511383566208722

`A051903(A290622(n))+A027342(n)`
-/

namespace A238867.P7171511383566208722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A290622 n).toNat + A027342 n

end

end A238867.P7171511383566208722

/-! ## A238867.P12201044132240782706

`A218511(n)%A000427(n+5)-A053392(n)`
-/

namespace A238867.P12201044132240782706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A218511 n) (A000427 (n + 5)) - A053392 n

end

end A238867.P12201044132240782706

/-! ## A238867.P9986049582655591777

`A122922(A014375(n))+A008632(n)`
-/

namespace A238867.P9986049582655591777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122922 (A014375 n).toNat + A008632 n

end

end A238867.P9986049582655591777

/-! ## A238867.P6837402108158272710

`A122922(A014375(n))+A008638(n)`
-/

namespace A238867.P6837402108158272710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122922 (A014375 n).toNat + A008638 n

end

end A238867.P6837402108158272710

/-!
# A238868: Number of partitions of n where the difference between consecutive parts is at most 8.

The programs for A238868, there is no canonical definition to state claims against.
-/

/-! ## A238868.P16047051565285315066

`A060576(A127193(n+1))+A027343(n)`
-/

namespace A238868.P16047051565285315066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 (A127193 (n + 1)).toNat + A027343 n

end

end A238868.P16047051565285315066

/-! ## A238868.P4524458170435457051

`A343609(n)+A072769(A299775(n+1))+A027343(n)`
-/

namespace A238868.P4524458170435457051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343609 n + (A072769 (A299775 (n + 1)).toNat + A027343 n)

end

end A238868.P4524458170435457051

/-! ## A238868.P8232261905328783654

`A060576(A122055(n))+A027343(n)`
-/

namespace A238868.P8232261905328783654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 (A122055 n).toNat + A027343 n

end

end A238868.P8232261905328783654

/-! ## A238868.P11712606445965219480

`A027343(n)+A343609(n)^A000041(n)`
-/

namespace A238868.P11712606445965219480
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027343 n : ℚ) + (A343609 n : ℚ) ^ (A000041 n : ℤ)

end

end A238868.P11712606445965219480

/-! ## A238868.P218564912460760266

`A027343(n)+A343609(n)^A027344(n)`
-/

namespace A238868.P218564912460760266
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027343 n : ℚ) + (A343609 n : ℚ) ^ (A027344 n : ℤ)

end

end A238868.P218564912460760266

/-!
# A238869: Number of partitions of n where the difference between consecutive parts is at most 9.

The programs for A238869, there is no canonical definition to state claims against.
-/

/-! ## A238869.P2899322666540866518

`A060576(A146655(n+1))+A027344(n)`
-/

namespace A238869.P2899322666540866518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 (A146655 (n + 1)).toNat + A027344 n

end

end A238869.P2899322666540866518

/-! ## A238869.P12394464497834664511

`A261776(n)+A001221(A146655(n+1))`
-/

namespace A238869.P12394464497834664511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261776 n + A001221 (A146655 (n + 1)).toNat

end

end A238869.P12394464497834664511

/-! ## A238869.P11432652197449465009

`A057427(A011846(n))+A027344(n)`
-/

namespace A238869.P11432652197449465009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A011846 n).toNat + A027344 n

end

end A238869.P11432652197449465009

/-! ## A238869.P16553433380727165517

`A261776(n)+A057427(A011846(n))`
-/

namespace A238869.P16553433380727165517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261776 n + A057427 (A011846 n).toNat

end

end A238869.P16553433380727165517

/-! ## A238869.P13100101572949204940

`A057427(A033483(n))+A027344(n)`
-/

namespace A238869.P13100101572949204940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A033483 n).toNat + A027344 n

end

end A238869.P13100101572949204940

/-!
# A238871: Number of weakly unimodal compositions of n with absolute difference of successive parts <= 1.

The programs for A238871, there is no canonical definition to state claims against.
-/

/-! ## A238871.P13194903105801336948

`A362962(A391629(n+1))`
-/

namespace A238871.P13194903105801336948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362962 (A391629 (n + 1)).toNat

end

end A238871.P13194903105801336948

/-! ## A238871.P12996379952029219532

`A358909(n+1)-A001222(A089472(n))`
-/

namespace A238871.P12996379952029219532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358909 (n + 1) - A001222 (A089472 n).toNat

end

end A238871.P12996379952029219532

/-! ## A238871.P15869637179028199314

`A064428(n+3)-A020639(A053347(n))`
-/

namespace A238871.P15869637179028199314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064428 (n + 3) - A020639 (A053347 n).toNat

end

end A238871.P15869637179028199314

/-! ## A238871.P14600586149755138923

`round(A360620(2*(n+1))/A360622(n+4))`
-/

namespace A238871.P14600586149755138923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A360620 (2 * (n + 1)) : ℚ) / (A360622 (n + 4) : ℚ))

end

end A238871.P14600586149755138923

/-! ## A238871.P13563064340227120745

`xor(A140692(A035985(n)), A308928(n))`
-/

namespace A238871.P13563064340227120745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A140692 (A035985 n).toNat) (A308928 n)

end

end A238871.P13563064340227120745

/-!
# A238872: Number of strongly unimodal compositions of n with absolute difference of successive parts = 1.

The programs for A238872, there is no canonical definition to state claims against.
-/

/-! ## A238872.P11141333399745495184

`abs(A292511(abs(1-n)))`
-/

namespace A238872.P11141333399745495184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A292511 |1 - (n : ℤ)|.toNat)|

end

end A238872.P11141333399745495184

/-! ## A238872.P16872657729753500411

`gcd(C(2, n), A260195(n))`
-/

namespace A238872.P16872657729753500411
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.choose 2 n : ℤ) (A260195 n)

end

end A238872.P16872657729753500411

/-! ## A238872.P5537957129572780037

`A260195(floor(acot(n)+n))`
-/

namespace A238872.P5537957129572780037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260195 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat

end

end A238872.P5537957129572780037

/-! ## A238872.P7821948673582384154

`A028310(A260195(n))`
-/

namespace A238872.P7821948673582384154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A260195 n).toNat

end

end A238872.P7821948673582384154

/-! ## A238872.P10166939885299703762

`A260195(n)+A000007(n)`
-/

namespace A238872.P10166939885299703762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260195 n + A000007 n

end

end A238872.P10166939885299703762

/-! ## A238872.P18147685329601002972

`A260195(n)+A151878(n)`
-/

namespace A238872.P18147685329601002972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260195 n + A151878 n

end

end A238872.P18147685329601002972

/-! ## A238872.P10747447317851285672

`A260195(n)+A151909(n)`
-/

namespace A238872.P10747447317851285672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260195 n + A151909 n

end

end A238872.P10747447317851285672

/-! ## A238872.P16789796312405567324

`A260195(n)+A151933(n)`
-/

namespace A238872.P16789796312405567324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260195 n + A151933 n

end

end A238872.P16789796312405567324

/-! ## A238872.P4393374471936954012

`gcd(A003418(n), A260195(n))`
-/

namespace A238872.P4393374471936954012
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003418 n) (A260195 n)

end

end A238872.P4393374471936954012

/-!
# A238873: Number of superdiagonal partitions: partitions (p1, p2, p3, ...) of n such that pi >= i.

The programs for A238873, there is no canonical definition to state claims against.
-/

/-! ## A238873.P10302526045643907880

`A000041(n)-A387118(n)`
-/

namespace A238873.P10302526045643907880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A387118 n

end

end A238873.P10302526045643907880

/-! ## A238873.P15002143731439941148

`A213598(n)-A387118(n)`
-/

namespace A238873.P15002143731439941148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213598 n - A387118 n

end

end A238873.P15002143731439941148

/-! ## A238873.P18411690133550939466

`∑[A002865(n)]-A387118(n)`
-/

namespace A238873.P18411690133550939466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A387118 n

end

end A238873.P18411690133550939466

/-! ## A238873.P655070458842334311

`A238343(A000217(n))-A387118(n)`
-/

namespace A238873.P655070458842334311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238343 (A000217 n).toNat - A387118 n

end

end A238873.P655070458842334311

/-! ## A238873.P16050768985017861221

`A292745(A034856(n+1))-A387118(n)`
-/

namespace A238873.P16050768985017861221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292745 (A034856 (n + 1)).toNat - A387118 n

end

end A238873.P16050768985017861221

/-!
# A238874: Strictly superdiagonal compositions: compositions (p1, p2, p3, ...) of n such that pi > i.

The programs for A238874, there is no canonical definition to state claims against.
-/

/-! ## A238874.P9995549847305067101

`Δ[Δ[A063978(A028310(n)-1)]]`
-/

namespace A238874.P9995549847305067101
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063978 (A028310 n - 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A238874.P9995549847305067101

/-! ## A238874.P4911515706346425382

`Δ[A219282(n)]+A137688(n)%2`
-/

namespace A238874.P4911515706346425382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219282 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + Int.tmod (A137688 n) 2

end

end A238874.P4911515706346425382

/-! ## A238874.P5028821395920008035

`A219282(n+1)-A219282(n)%A063978(n)`
-/

namespace A238874.P5028821395920008035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219282 (n + 1) - Int.tmod (A219282 n) (A063978 n)

end

end A238874.P5028821395920008035

/-! ## A238874.P14521928334140380832

`Δ[A219282(n)+and(1, A228233(n+1))]`
-/

namespace A238874.P14521928334140380832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219282 n + Int.land 1 (A228233 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A238874.P14521928334140380832

/-! ## A238874.P15757002830234901087

`Δ[A219282(n)%A219282(n+2)]`
-/

namespace A238874.P15757002830234901087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A219282 n) (A219282 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A238874.P15757002830234901087

/-! ## A238874.P8782743813792485492

`Δ[A219282(n)%(2^n)]`
-/

namespace A238874.P8782743813792485492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A219282 n) (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A238874.P8782743813792485492

/-! ## A238874.P13273623153859227309

`A352522(∑[n])`
-/

namespace A238874.P13273623153859227309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352522 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A238874.P13273623153859227309

/-!
# A238876: Partitions with subdiagonal growth: number of partitions (p0, p1, p2, ...) of n with pi - p0 <= i.

The programs for A238876, there is no canonical definition to state claims against.
-/

/-! ## A238876.P12199687424767474047

`xor(A035956(n+1), A067397(A050370(2^(n+1))))`
-/

namespace A238876.P12199687424767474047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A035956 (n + 1)) (A067397 (A050370 (2 ^ (n + 1))).toNat)

end

end A238876.P12199687424767474047

/-! ## A238876.P11719449852898482499

`xor(A208856(n), A331416(A032302(n)))`
-/

namespace A238876.P11719449852898482499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A208856 n) (A331416 (A032302 n).toNat)

end

end A238876.P11719449852898482499

/-! ## A238876.P4599590850589252912

`A238482(n+1)-A010060(A000583(n))`
-/

namespace A238876.P4599590850589252912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238482 (n + 1) - A010060 (A000583 n).toNat

end

end A238876.P4599590850589252912

/-!
# A238877: Members of a pair (a,b) such that a is the number of Abelian groups of order n and b is the number of non-Abelian groups of order n.

The programs for A238877, there is no canonical definition to state claims against.
-/

/-! ## A238877.P17145068046948613964

`A338021(A173579(2*n+5)+A100980(n+1))`
-/

namespace A238877.P17145068046948613964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338021 (A173579 (2 * n + 5) + A100980 (n + 1)).toNat

end

end A238877.P17145068046948613964

/-! ## A238877.P14243500041983342663

`A196563(A214899(n)/A242784(n))`
-/

namespace A238877.P14243500041983342663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196563 (SequenceMachineLib.roundAway ((A214899 n : ℚ) / (A242784 n : ℚ))).toNat

end

end A238877.P14243500041983342663

/-! ## A238877.P16728447061118270654

`A048881(gcd(A072843(n), A265368(n)))`
-/

namespace A238877.P16728447061118270654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (Int.gcd (A072843 n) (A265368 n))

end

end A238877.P16728447061118270654

/-! ## A238877.P397736361733905550

`A327166(A014964(n+1))`
-/

namespace A238877.P397736361733905550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327166 (A014964 (n + 1)).toNat

end

end A238877.P397736361733905550

/-! ## A238877.P10169154530569373525

`A357860(A079747(n+1))`
-/

namespace A238877.P10169154530569373525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357860 (A079747 (n + 1)).toNat

end

end A238877.P10169154530569373525

/-!
# A238879: Row sums of the triangle of generalized ballot numbers A238762.

The programs for A238879, there is no canonical definition to state claims against.
-/

/-! ## A238879.P11891554868203134710

`A079508(∑[n%2+n]+2)`
-/

namespace A238879.P11891554868203134710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079508 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A238879.P11891554868203134710

/-! ## A238879.P3168762164384266137

`A108263(∑[∑[(n+1)%2]]+n+2)`
-/

namespace A238879.P3168762164384266137
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108263 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 2))

end

end A238879.P3168762164384266137

/-! ## A238879.P18193579238065116095

`A037955(n+2)/ceil(C(or(1, n), n)/2)`
-/

namespace A238879.P18193579238065116095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037955 (n + 2) : ℚ) / (⌈(Nat.choose (Nat.lor 1 n) n : ℚ) / 2⌉ : ℚ)

end

end A238879.P18193579238065116095

/-! ## A238879.P17701940335427273441

`A086810(A101881(n+1))`
-/

namespace A238879.P17701940335427273441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086810 (A101881 (n + 1)).toNat

end

end A238879.P17701940335427273441

/-! ## A238879.P6902090752617978929

`A104978(A134519(n+1))`
-/

namespace A238879.P6902090752617978929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104978 (A134519 (n + 1)).toNat

end

end A238879.P6902090752617978929

/-!
# A238880: The sequence is a succession of pairs of nonnegative integers. The digits in each pair form a palindromic pattern. The sequence starts with a(1) = 0 and is always extended with the smallest available integer not yet present in the sequence.

The programs for A238880, there is no canonical definition to state claims against.
-/

/-! ## A238880.P10219271179835124870

`fo[A245234(n)-1]`
-/

namespace A238880.P10219271179835124870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245234 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A238880.P10219271179835124870

/-! ## A238880.P7850778179931681554

`fo[(2*n)%fp[cot(n+3)]]`
-/

namespace A238880.P7850778179931681554
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cot (n + 3 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n % SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = n) 0

end

end A238880.P7850778179931681554

/-!
# A238881: Number of odd primes p < 2*n with prime(n*(p+1)/2) + n*(p+1)/2 prime.

The programs for A238881, there is no canonical definition to state claims against.
-/

/-! ## A238881.P713410486687125225

`A023416(or(A014312(n+1), A014314(n)))`
-/

namespace A238881.P713410486687125225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (Int.lor (A014312 (n + 1)) (A014314 n)).toNat

end

end A238881.P713410486687125225

/-! ## A238881.P458042975768543834

`A368239(A181141(n+1))%A054541(3*n+5)`
-/

namespace A238881.P458042975768543834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A368239 (A181141 (n + 1)).toNat) (A054541 (3 * n + 5))

end

end A238881.P458042975768543834

/-!
# A238882: Coefficients in a variant of Ramanujan's wrong identity for prime number partitions.

The programs for A238882, there is no canonical definition to state claims against.
-/

/-! ## A238882.P6793270044164640207

`A132382(A223943(n+1)%A273040(n+1))`
-/

namespace A238882.P6793270044164640207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132382 (Int.tmod (A223943 (n + 1)) (A273040 (n + 1))).toNat

end

end A238882.P6793270044164640207

/-! ## A238882.P169261330562763173

`A130595(A194270(3*n+2)%A008315(n))`
-/

namespace A238882.P169261330562763173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 (Int.tmod (A194270 (3 * n + 2)) (A008315 n)).toNat

end

end A238882.P169261330562763173

/-! ## A238882.P11581793120065980640

`A110503(xor(A030102(n+1), A033627(2*(n+1))))`
-/

namespace A238882.P11581793120065980640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110503 (Int.xor (A030102 (n + 1)) (A033627 (2 * (n + 1)))).toNat

end

end A238882.P11581793120065980640

/-!
# A238885: Array: row n gives number of times each possible lower triangular partition L(p) occurs as p ranges through the partitions of n.

The programs for A238885, there is no canonical definition to state claims against.
-/

/-! ## A238885.P18004653877202218973

`A238325(∑[A260189(n+1)!])`
-/

namespace A238885.P18004653877202218973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A260189 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238325 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A238885.P18004653877202218973

/-! ## A238885.P12666059618667301695

`A238325(n+1)+A000038(A008885(n))`
-/

namespace A238885.P12666059618667301695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238325 (n + 1) + A000038 (A008885 n).toNat

end

end A238885.P12666059618667301695

/-!
# A238886: Number of lower triangular partitions of n.

The programs for A238886, there is no canonical definition to state claims against.
-/

/-! ## A238886.P939643221886302145

`ceil(∑[A084506(A035382(n))]/2)`
-/

namespace A238886.P939643221886302145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084506 (A035382 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2⌉

end

end A238886.P939643221886302145

/-! ## A238886.P10878856467407453012

`ceil(∑[A106742(A254528(n))/2])`
-/

namespace A238886.P10878856467407453012
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106742 (A254528 n).toNat : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A238886.P10878856467407453012

/-! ## A238886.P4341597037590308075

`ceil(∑[A083036(A085089(n+1))/2])`
-/

namespace A238886.P4341597037590308075
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083036 (A085089 (n + 1)).toNat : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A238886.P4341597037590308075

/-! ## A238886.P2487024982931266583

`round(∑[A048766(A004682(n+1))/2])`
-/

namespace A238886.P2487024982931266583
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048766 (A004682 (n + 1)).toNat : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A238886.P2487024982931266583

/-! ## A238886.P2855474398816306830

`A065033(∑[A048766(A004682(n+1))])`
-/

namespace A238886.P2855474398816306830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A004682 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A238886.P2855474398816306830

/-!
# A238887: Cumulated number of leaves in computations trees induced by process trees of size n.

The programs for A238887, there is no canonical definition to state claims against.
-/

/-! ## A238887.P9967249360449022017

`ceil((∏{p}[A000772(n+1)², #]-char[5]+3)*n/7)`
-/

namespace A238887.P9967249360449022017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000772 (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + 3 : ℚ) * ((n : ℚ) / 7)⌉

end

end A238887.P9967249360449022017

/-! ## A238887.P16986784685285684100

`A275811(n)+A045917(A132164(n))`
-/

namespace A238887.P16986784685285684100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275811 n + A045917 (A132164 n).toNat

end

end A238887.P16986784685285684100

/-!
# A238888: Number A(n,k) of self-inverse permutations p on [n] with displacement of elements restricted by k: |p(i)-i| <= k, square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A238888, there is no canonical definition to state claims against.
-/

/-! ## A238888.P8135813129577886804

`A114214(A215086(n)%A114226(n))`
-/

namespace A238888.P8135813129577886804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114214 (Int.tmod (A215086 n) (A114226 n)).toNat

end

end A238888.P8135813129577886804

/-! ## A238888.P15996126339447860146

`A238598(A276921(n))`
-/

namespace A238888.P15996126339447860146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238598 (A276921 n).toNat

end

end A238888.P15996126339447860146

/-! ## A238888.P15073091276582208748

`A144406(A135381(n)+1)`
-/

namespace A238888.P15073091276582208748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144406 (A135381 n + 1).toNat

end

end A238888.P15073091276582208748

/-! ## A238888.P2092176938327637880

`A274011(A291709(n)+1)`
-/

namespace A238888.P2092176938327637880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274011 (A291709 n + 1).toNat

end

end A238888.P2092176938327637880

/-! ## A238888.P16305655403100968418

`A347643(A325201(n+1))`
-/

namespace A238888.P16305655403100968418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347643 (A325201 (n + 1)).toNat

end

end A238888.P16305655403100968418

/-!
# A238889: Number T(n,k) of self-inverse permutations p on [n] where the maximal displacement of an element equals k: k = max_{i=1..n} |p(i)-i|; triangle T(n,k), n>=0, 0<=k<=n, read by rows.

The programs for A238889, there is no canonical definition to state claims against.
-/

/-! ## A238889.P13894383213634064416

`A134452(A340606(3*n+5))+A055277(n+1)`
-/

namespace A238889.P13894383213634064416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 (A340606 (3 * n + 5)).toNat + A055277 (n + 1)

end

end A238889.P13894383213634064416

/-! ## A238889.P7676815872588153066

`A237284(3^A292804(n))`
-/

namespace A238889.P7676815872588153066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237284 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A292804 n : ℤ))).toNat

end

end A238889.P7676815872588153066

/-! ## A238889.P251184270575034520

`A243924(A301922(n+1)+char[∑[n]])`
-/

namespace A238889.P251184270575034520
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243924 (A301922 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A238889.P251184270575034520

/-! ## A238889.P8886720987858911290

`A007305(A007305(A278881(n)²))`
-/

namespace A238889.P8886720987858911290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007305 (A007305 (A278881 n ^ 2).toNat).toNat

end

end A238889.P8886720987858911290

/-! ## A238889.P5599006968024804569

`A367452(A094816(n))+A055277(n+1)`
-/

namespace A238889.P5599006968024804569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367452 (A094816 n).toNat + A055277 (n + 1)

end

end A238889.P5599006968024804569

/-!
# A238891: Largest squarefree number in row n of Pascal's triangle.

The programs for A238891, there is no canonical definition to state claims against.
-/

/-! ## A238891.P13729398198197976146

`C(n, A238892(n))`
-/

namespace A238891.P13729398198197976146
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (A238892 n).toNat

end

end A238891.P13729398198197976146

/-! ## A238891.P9730033287032309506

`A007318(A238892(n)+∑[n])`
-/

namespace A238891.P9730033287032309506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A238892 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A238891.P9730033287032309506

/-! ## A238891.P13716140415202676766

`abs(A108086(A238892(n)+∑[n]))`
-/

namespace A238891.P13716140415202676766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108086 (A238892 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat|

end

end A238891.P13716140415202676766

/-! ## A238891.P14286182803707706124

`A097247(A001405(n))`
-/

namespace A238891.P14286182803707706124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097247 (A001405 n).toNat

end

end A238891.P14286182803707706124

/-! ## A238891.P17782149306211245094

`A099209(A036557(n))`
-/

namespace A238891.P17782149306211245094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099209 (A036557 n).toNat

end

end A238891.P17782149306211245094

/-!
# A238892: Index of last squarefree number in the first half of row n of Pascal's triangle.

The programs for A238892, there is no canonical definition to state claims against.
-/

/-! ## A238892.P12955369380359084167

`A357327(A238891(n))`
-/

namespace A238892.P12955369380359084167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357327 (A238891 n).toNat

end

end A238892.P12955369380359084167

/-! ## A238892.P8918230488210409752

`and(floor(n/2), A007895(A130707(n)))`
-/

namespace A238892.P8918230488210409752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ⌊(n : ℚ) / 2⌋ (A007895 (A130707 n).toNat)

end

end A238892.P8918230488210409752

/-! ## A238892.P5357674672915465363

`and(floor(n/2), A008620(A306613(n+1)))`
-/

namespace A238892.P5357674672915465363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ⌊(n : ℚ) / 2⌋ (A008620 (A306613 (n + 1)).toNat)

end

end A238892.P5357674672915465363

/-! ## A238892.P17324175704987800884

`and(floor(n/2), A316615(A026287(n+1)))`
-/

namespace A238892.P17324175704987800884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ⌊(n : ℚ) / 2⌋ (A316615 (A026287 (n + 1)).toNat)

end

end A238892.P17324175704987800884

/-! ## A238892.P15470095809459673145

`and(A008620(A306613(n+1)), A123108(n))`
-/

namespace A238892.P15470095809459673145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008620 (A306613 (n + 1)).toNat) (A123108 n)

end

end A238892.P15470095809459673145

/-!
# A238894: Irregular triangle of the number of times that sums +- 3 +- 5 +- 7 +- 11 +-...+- prime(2n+1) equal an even number in the range -d to d, where d = 3 + 5 + 7 + 11 +...+ prime(2n+1).

The programs for A238894, there is no canonical definition to state claims against.
-/

/-! ## A238894.P6335269391954911767

`A089809(lcm(A020715(n), A070552(n+1)))`
-/

namespace A238894.P6335269391954911767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089809 (Int.lcm (A020715 n) (A070552 (n + 1)))

end

end A238894.P6335269391954911767

/-! ## A238894.P15238651917313298101

`A288375(lt[A087936(n), A072593(3*n+4)])`
-/

namespace A238894.P15238651917313298101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087936 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072593 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288375 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A238894.P15238651917313298101

/-! ## A238894.P18035092237748040831

`A284775(∑[A167499(n)+(n+1)²-A000034(n)])`
-/

namespace A238894.P18035092237748040831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167499 n + ((n + 1) ^ 2 : ℤ) - A000034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284775 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A238894.P18035092237748040831

/-! ## A238894.P7564526333373006334

`A188014(lt[A054252(n), A106443(n)])`
-/

namespace A238894.P7564526333373006334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054252 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188014 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A238894.P7564526333373006334

/-! ## A238894.P12507228454458664756

`A263428(A131632(n+1)+A001414(n+1))`
-/

namespace A238894.P12507228454458664756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263428 (A131632 (n + 1) + A001414 (n + 1)).toNat

end

end A238894.P12507228454458664756

/-!
# A238895: Numbers m > 1 such that a record number of numbers k have m as the sum of the proper divisors of k.

The programs for A238895, there is no canonical definition to state claims against.
-/

/-! ## A238895.P3968190446114265548

`A247131(1+n)+1`
-/

namespace A238895.P3968190446114265548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247131 (1 + n) + 1

end

end A238895.P3968190446114265548

/-! ## A238895.P11772319856262366784

`A125601(A238896(1+n))`
-/

namespace A238895.P11772319856262366784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125601 (A238896 (1 + n)).toNat

end

end A238895.P11772319856262366784

/-! ## A238895.P6930550993228679535

`record[A123930(A022290(n))]`
-/

namespace A238895.P6930550993228679535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123930 (A022290 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238895.P6930550993228679535

/-! ## A238895.P12133678782854465560

`A123930(A238896(n+1))`
-/

namespace A238895.P12133678782854465560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123930 (A238896 (n + 1)).toNat

end

end A238895.P12133678782854465560

/-! ## A238895.P14100239540622573870

`record[A123930(n)/A250208(n+1)]`
-/

namespace A238895.P14100239540622573870
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123930 n : ℚ) / (A250208 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238895.P14100239540622573870

/-! ## A238895.P3372667836072122237

`record[A123930(n)%A123930(n+10)]`
-/

namespace A238895.P3372667836072122237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A123930 n) (A123930 (n + 10))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238895.P3372667836072122237

/-! ## A238895.P4485261317175911064

`record[A123930(n)*A189203(A250208(n+1)+1)]`
-/

namespace A238895.P4485261317175911064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123930 n * A189203 (A250208 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238895.P4485261317175911064

/-! ## A238895.P16202455790432286951

`A020725(A247131(n+1))`
-/

namespace A238895.P16202455790432286951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A247131 (n + 1)).toNat

end

end A238895.P16202455790432286951

/-!
# A238896: Number of times that the number A238895(n) occurs in the sum of proper divisors function (A001065).

The programs for A238896, there is no canonical definition to state claims against.
-/

/-! ## A238896.P1735488368509916989

`A048138(A238895(n+1))`
-/

namespace A238896.P1735488368509916989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048138 (A238895 (n + 1)).toNat

end

end A238896.P1735488368509916989

/-! ## A238896.P16318737050823186398

`record[A048138(n+2)]`
-/

namespace A238896.P16318737050823186398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048138 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A238896.P16318737050823186398

/-! ## A238896.P6245182285725058766

`lt[2, A123930(Δ[A123930(n)])]`
-/

namespace A238896.P6245182285725058766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123930 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123930 (f3 (n + 1) - f3 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A238896.P6245182285725058766

/-! ## A238896.P14352631414505099454

`eq[2, A125601(A125601(n)-A123930(n))]`
-/

namespace A238896.P14352631414505099454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125601 (A125601 n - A123930 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A238896.P14352631414505099454

/-!
# A238897: Pi in the base sqrt(2).

The programs for A238897, there is no canonical definition to state claims against.
-/

/-! ## A238897.P12795063002879816389

`A010054(and(A153037(n), A348614(n+1)))`
-/

namespace A238897.P12795063002879816389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (Int.land (A153037 n) (A348614 (n + 1))).toNat

end

end A238897.P12795063002879816389

/-! ## A238897.P2575938807071563890

`A005369(2*and(A153037(n), A348614(n+1)))`
-/

namespace A238897.P2575938807071563890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005369 (2 * Int.land (A153037 n) (A348614 (n + 1))).toNat

end

end A238897.P2575938807071563890

/-! ## A238897.P5347166559363973001

`val(A239699(A046143(n+1)+1), A239695(n+1))`
-/

namespace A238897.P5347166559363973001
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A239699 (A046143 (n + 1) + 1).toNat).toNat (A239695 (n + 1)).toNat

end

end A238897.P5347166559363973001

/-! ## A238897.P10982467564460033123

`A319691(A016754(n)+A000931(n+4))`
-/

namespace A238897.P10982467564460033123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319691 (A016754 n + A000931 (n + 4)).toNat

end

end A238897.P10982467564460033123

/-! ## A238897.P9605681074914534112

`A000078(gcd(A139725(n+1), A139768(n+1)))`
-/

namespace A238897.P9605681074914534112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000078 (Int.gcd (A139725 (n + 1)) (A139768 (n + 1)))

end

end A238897.P9605681074914534112

/-!
# A238898: Least number m such that lcm(1,2,3,...,m) = lcm(n,n+1,n+2,...,m).

The programs for A238898, the canonical program `A238898.P6484849418121387212` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A238898 has offset 1).

The definition of A238898 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A238898.P6031430415658316991

`A031218(A028310(n))*A040000(n)`
-/

namespace A238898.P6031430415658316991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031218 (A028310 n).toNat * A040000 n

end

end A238898.P6031430415658316991

namespace A238898

/-- `A031218(A028310(n))*A040000(n)` -/
def P6031430415658316991.Spec : Prop :=
  ∀ n, P6031430415658316991.a n = A238898 (n + 1)

end A238898

/-! ## A238898.P6484849418121387212

`(2-A000007(n))*A031218(A028310(n))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A238898

/-- `(2-A000007(n))*A031218(A028310(n))` -/
def P6484849418121387212.Spec : Prop :=
  ∀ n, P6484849418121387212.a n = A238898 (n + 1)

theorem P6484849418121387212.correct : P6484849418121387212.Spec := by
  intro n
  simp only [A238898, Nat.add_sub_cancel]

end A238898

/-! ## A238898.P11035678004022810470

`A004277(A031218(A028310(n))-A000007(n))`
-/

namespace A238898.P11035678004022810470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A031218 (A028310 n).toNat - A000007 n).toNat

end

end A238898.P11035678004022810470

namespace A238898

/-- `A004277(A031218(A028310(n))-A000007(n))` -/
def P11035678004022810470.Spec : Prop :=
  ∀ n, P11035678004022810470.a n = A238898 (n + 1)

end A238898

/-! ## A238898.P18194373393712754318

`A020639(A237709(n+1))*A322990(A000015(n+1))`
-/

namespace A238898.P18194373393712754318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A237709 (n + 1)).toNat * A322990 (A000015 (n + 1)).toNat

end

end A238898.P18194373393712754318

namespace A238898

/-- `A020639(A237709(n+1))*A322990(A000015(n+1))` -/
def P18194373393712754318.Spec : Prop :=
  ∀ n, P18194373393712754318.a n = A238898 (n + 1)

end A238898

/-! ## A238898.P7537095563143296297

`A031218(A028310(n))*A046698(n+2)`
-/

namespace A238898.P7537095563143296297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031218 (A028310 n).toNat * A046698 (n + 2)

end

end A238898.P7537095563143296297

namespace A238898

/-- `A031218(A028310(n))*A046698(n+2)` -/
def P7537095563143296297.Spec : Prop :=
  ∀ n, P7537095563143296297.a n = A238898 (n + 1)

end A238898

/-! ## A238898.P15283135669342084841

`A040000(n)*A136623(A000015(n+1))`
-/

namespace A238898.P15283135669342084841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A136623 (A000015 (n + 1)).toNat

end

end A238898.P15283135669342084841

namespace A238898

/-- `A040000(n)*A136623(A000015(n+1))` -/
def P15283135669342084841.Spec : Prop :=
  ∀ n, P15283135669342084841.a n = A238898 (n + 1)

end A238898

/-! ## A238898.P5836311902705180333

`A006530(A277561(n))*A136623(A000015(n+1))`
-/

namespace A238898.P5836311902705180333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A277561 n).toNat * A136623 (A000015 (n + 1)).toNat

end

end A238898.P5836311902705180333

namespace A238898

/-- `A006530(A277561(n))*A136623(A000015(n+1))` -/
def P5836311902705180333.Spec : Prop :=
  ∀ n, P5836311902705180333.a n = A238898 (n + 1)

end A238898

/-! ## A238898.P13805427609854272582

`A000005(A088387(n+1))*A136623(A000015(n+1))`
-/

namespace A238898.P13805427609854272582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A088387 (n + 1)).toNat * A136623 (A000015 (n + 1)).toNat

end

end A238898.P13805427609854272582

namespace A238898

/-- `A000005(A088387(n+1))*A136623(A000015(n+1))` -/
def P13805427609854272582.Spec : Prop :=
  ∀ n, P13805427609854272582.a n = A238898 (n + 1)

end A238898

/-! ## A238898.P8941974590908859616

`A000034(A305430(n+1))*A136623(A000015(n+1))`
-/

namespace A238898.P8941974590908859616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A305430 (n + 1)).toNat * A136623 (A000015 (n + 1)).toNat

end

end A238898.P8941974590908859616

namespace A238898

/-- `A000034(A305430(n+1))*A136623(A000015(n+1))` -/
def P8941974590908859616.Spec : Prop :=
  ∀ n, P8941974590908859616.a n = A238898 (n + 1)

end A238898

/-! ## A238898.P3147266341918038005

`fp[A188666(n+1)]+1`
-/

namespace A238898.P3147266341918038005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188666 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A238898.P3147266341918038005

namespace A238898

/-- `fp[A188666(n+1)]+1` -/
def P3147266341918038005.Spec : Prop :=
  ∀ n, (P3147266341918038005.a n : ℤ) = A238898 (n + 1)

end A238898

