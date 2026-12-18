import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B009.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C003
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
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A183400: Half the number of nX4 binary arrays with no element equal to a strict majority of its diagonal and antidiagonal neighbors.

The programs for A183400, there is no canonical definition to state claims against.
-/

/-! ## A183400.P17537622871079719337

`A183402(A374004(n+1))`
-/

namespace A183400.P17537622871079719337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183402 (A374004 (n + 1)).toNat

end

end A183400.P17537622871079719337

/-! ## A183400.P16736096135608229157

`A183402(A141214(n+1))`
-/

namespace A183400.P16736096135608229157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183402 (A141214 (n + 1)).toNat

end

end A183400.P16736096135608229157

/-!
# A183401: Half the number of nX5 binary arrays with no element equal to a strict majority of its diagonal and antidiagonal neighbors.

The programs for A183401, there is no canonical definition to state claims against.
-/

/-! ## A183401.P13522201876727014711

`A183402(A374005(n+1))`
-/

namespace A183401.P13522201876727014711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183402 (A374005 (n + 1)).toNat

end

end A183401.P13522201876727014711

/-!
# A183402: T(n,k)=Half the number of nXk binary arrays with no element equal to a strict majority of its diagonal and antidiagonal neighbors.

The programs for A183402, there is no canonical definition to state claims against.
-/

/-! ## A183402.P5135084561755934154

`gcd(A067824(A257621(n)), A257609(n))`
-/

namespace A183402.P5135084561755934154
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A067824 (A257621 n).toNat) (A257609 n)

end

end A183402.P5135084561755934154

/-! ## A183402.P854837865431079221

`A131816(n)+1-A031045(A173504(n))`
-/

namespace A183402.P854837865431079221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131816 n + (1 - A031045 (A173504 n).toNat)

end

end A183402.P854837865431079221

/-! ## A183402.P15992969041994844084

`A380691(A038273(n))`
-/

namespace A183402.P15992969041994844084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380691 (A038273 n).toNat

end

end A183402.P15992969041994844084

/-! ## A183402.P5194590438531439137

`A321320(A220977(n+1))`
-/

namespace A183402.P5194590438531439137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321320 (A220977 (n + 1)).toNat

end

end A183402.P5194590438531439137

/-! ## A183402.P18416619441360691933

`gcd(A105681(2*n+1)!, A299753(n+1))`
-/

namespace A183402.P18416619441360691933
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.factorial (A105681 (2 * n + 1)).toNat : ℤ) (A299753 (n + 1))

end

end A183402.P18416619441360691933

/-!
# A183403: Number of n X n binary arrays with each sum of a(1..i,1..j) no greater than i*j/2.

The programs for A183403, there is no canonical definition to state claims against.
-/

/-! ## A183403.P1232321057618230667

`A183407(∑[4*n]+1)`
-/

namespace A183403.P1232321057618230667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183407 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183403.P1232321057618230667

/-! ## A183403.P7638874671946379863

`record[gcd(A037012(n), A183407(n+1))]`
-/

namespace A183403.P7638874671946379863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037012 n) (A183407 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183403.P7638874671946379863

/-!
# A183404: Number of nX3 binary arrays with each sum of a(1..i,1..j) no greater than i*j/2.

The programs for A183404, there is no canonical definition to state claims against.
-/

/-! ## A183404.P6835138839487320167

`A183407(∑[n+2]+4)`
-/

namespace A183404.P6835138839487320167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183407 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183404.P6835138839487320167

/-!
# A183405: Number of nX4 binary arrays with each sum of a(1..i,1..j) no greater than i*j/2.

The programs for A183405, there is no canonical definition to state claims against.
-/

/-! ## A183405.P9564336492896186766

`A183407(A052905(n)+9)`
-/

namespace A183405.P9564336492896186766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183407 (A052905 n + 9).toNat

end

end A183405.P9564336492896186766

/-! ## A183405.P6885990218919106926

`A183407(A141214(n+1))`
-/

namespace A183405.P6885990218919106926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183407 (A141214 (n + 1)).toNat

end

end A183405.P6885990218919106926

/-!
# A183406: Number of nX5 binary arrays with each sum of a(1..i,1..j) no greater than i*j/2.

The programs for A183406, there is no canonical definition to state claims against.
-/

/-! ## A183406.P14451961038454765418

`A183407(eq[4, col(n)]+1)`
-/

namespace A183406.P14451961038454765418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183407 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A183406.P14451961038454765418

/-!
# A183407: T(n,k)=Number of nXk binary arrays with each sum of a(1..i,1..j) no greater than i*j/2.

The programs for A183407, there is no canonical definition to state claims against.
-/

/-! ## A183407.P6160617707516034695

`A380305(A368219(n+1))+A368219(n+1)`
-/

namespace A183407.P6160617707516034695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380305 (A368219 (n + 1)).toNat + A368219 (n + 1)

end

end A183407.P6160617707516034695

/-!
# A183408: Number of n X n binary arrays with each sum of a(1..i,1..j) no greater than i*j/2 and rows and columns in nondecreasing order.

The programs for A183408, there is no canonical definition to state claims against.
-/

/-! ## A183408.P9214304936897586197

`A183413(∑[4*n]+1)`
-/

namespace A183408.P9214304936897586197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183413 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183408.P9214304936897586197

/-! ## A183408.P1350919560550760753

`record[A003982(n)*A183413(n+1)]`
-/

namespace A183408.P1350919560550760753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183413 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183408.P1350919560550760753

/-! ## A183408.P8139107167362085779

`record[gcd(A008482(n), A183413(n+1))]`
-/

namespace A183408.P8139107167362085779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008482 n) (A183413 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183408.P8139107167362085779

/-!
# A183409: Number of n X 2 binary arrays with each sum of a(1..i,1..j) no greater than i*j/2 and rows and columns in nondecreasing order.

The programs for A183409, the canonical program `A183409.P13666591434493509880` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183409 has offset 1).

The definition of A183409 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183409.P1246043356790787846

`ogf((2+3x-3x^2-2x^3+3x^4+x^5-x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`
-/

namespace A183409.P1246043356790787846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 3, -3, -2, 3, 1, -1] [1, -1, -3, 3, 3, -3, -1, 1] n

end

end A183409.P1246043356790787846

namespace A183409

/-- `ogf((2+3x-3x^2-2x^3+3x^4+x^5-x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P1246043356790787846.Spec : Prop :=
  ∀ n, P1246043356790787846.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P7232792938455418075

`(2*(n+1)^3+11*(n+1)²+31*(n+1)+27+((n+1)²+n+1+5)*(-1)^(n+1))/32`
-/

namespace A183409.P7232792938455418075
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) ^ 3 + 11 * (n + 1) ^ 2 + 31 * (n + 1) + 27 : ℤ) + ((n + 1) ^ 2 + (n + 1) + 5 : ℤ) * (-1) ^ (n + 1) : ℚ) / 32

end

end A183409.P7232792938455418075

namespace A183409

/-- `(2*(n+1)^3+11*(n+1)²+31*(n+1)+27+((n+1)²+n+1+5)*(-1)^(n+1))/32` -/
def P7232792938455418075.Spec : Prop :=
  ∀ n, P7232792938455418075.a n = (A183409 (n + 1) : ℚ)

end A183409

/-! ## A183409.P13666591434493509880

`n+1+A319390(n)+a(n-2)` with `a(0)=2, a(1)=5`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A183409

/-- `n+1+A319390(n)+a(n-2)` -/
def P13666591434493509880.Spec : Prop :=
  ∀ n, P13666591434493509880.a n = A183409 (n + 1)

theorem P13666591434493509880.correct : P13666591434493509880.Spec := by
  intro n
  simp only [A183409, Nat.add_sub_cancel]

end A183409

/-! ## A183409.P13264279067199338272

`a(n-2)+A001318(n)+2+n` with `a(0)=2, a(1)=5`
-/

namespace A183409.P13264279067199338272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  a (n - 2) + (A001318 n + 2 + (n : ℤ))

end

end A183409.P13264279067199338272

namespace A183409

/-- `a(n-2)+A001318(n)+2+n` -/
def P13264279067199338272.Spec : Prop :=
  ∀ n, P13264279067199338272.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P13198441597427010900

`A053307(n)+A000292(A080513(n))`
-/

namespace A183409.P13198441597427010900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053307 n + A000292 (A080513 n).toNat

end

end A183409.P13198441597427010900

namespace A183409

/-- `A053307(n)+A000292(A080513(n))` -/
def P13198441597427010900.Spec : Prop :=
  ∀ n, P13198441597427010900.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P8429772924944768421

`A167875(A110654(n))+A058187(n)`
-/

namespace A183409.P8429772924944768421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167875 (A110654 n).toNat + A058187 n

end

end A183409.P8429772924944768421

namespace A183409

/-- `A167875(A110654(n))+A058187(n)` -/
def P8429772924944768421.Spec : Prop :=
  ∀ n, P8429772924944768421.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P11130526595909711530

`A000292(A080513(n))+∑[A008795(n)]`
-/

namespace A183409.P11130526595909711530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008795 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (A080513 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183409.P11130526595909711530

namespace A183409

/-- `A000292(A080513(n))+∑[A008795(n)]` -/
def P11130526595909711530.Spec : Prop :=
  ∀ n, P11130526595909711530.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P14811921088362956760

`A080513(n)+A000217(A080513(n))*A008619(n)`
-/

namespace A183409.P14811921088362956760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 n + A000217 (A080513 n).toNat * A008619 n

end

end A183409.P14811921088362956760

namespace A183409

/-- `A080513(n)+A000217(A080513(n))*A008619(n)` -/
def P14811921088362956760.Spec : Prop :=
  ∀ n, P14811921088362956760.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P6525206771586512013

`A008619(n+1)+A000217(A008619(n+1))*A110654(n+1)`
-/

namespace A183409.P6525206771586512013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (n + 1) + A000217 (A008619 (n + 1)).toNat * A110654 (n + 1)

end

end A183409.P6525206771586512013

namespace A183409

/-- `A008619(n+1)+A000217(A008619(n+1))*A110654(n+1)` -/
def P6525206771586512013.Spec : Prop :=
  ∀ n, P6525206771586512013.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P15499022111818309652

`Δ[A005994(n)]-A160790(n)`
-/

namespace A183409.P15499022111818309652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005994 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A160790 n

end

end A183409.P15499022111818309652

namespace A183409

/-- `Δ[A005994(n)]-A160790(n)` -/
def P15499022111818309652.Spec : Prop :=
  ∀ n, P15499022111818309652.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P9258425079203722661

`A058187(n+1)+A053307(n)`
-/

namespace A183409.P9258425079203722661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058187 (n + 1) + A053307 n

end

end A183409.P9258425079203722661

namespace A183409

/-- `A058187(n+1)+A053307(n)` -/
def P9258425079203722661.Spec : Prop :=
  ∀ n, P9258425079203722661.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P15352649765712605584

`A005993(n+1)-A160790(n)`
-/

namespace A183409.P15352649765712605584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005993 (n + 1) - A160790 n

end

end A183409.P15352649765712605584

namespace A183409

/-- `A005993(n+1)-A160790(n)` -/
def P15352649765712605584.Spec : Prop :=
  ∀ n, P15352649765712605584.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P18264897448286641671

`A008619(n+1)+A008619(n)*A008805(n+1)`
-/

namespace A183409.P18264897448286641671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (n + 1) + A008619 n * A008805 (n + 1)

end

end A183409.P18264897448286641671

namespace A183409

/-- `A008619(n+1)+A008619(n)*A008805(n+1)` -/
def P18264897448286641671.Spec : Prop :=
  ∀ n, P18264897448286641671.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P16896741733745254134

`A028724(n+3)+A002620(n+3)`
-/

namespace A183409.P16896741733745254134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028724 (n + 3) + A002620 (n + 3)

end

end A183409.P16896741733745254134

namespace A183409

/-- `A028724(n+3)+A002620(n+3)` -/
def P16896741733745254134.Spec : Prop :=
  ∀ n, P16896741733745254134.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P16147033393020120179

`∑[A243099(n+7)]+1`
-/

namespace A183409.P16147033393020120179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243099 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A183409.P16147033393020120179

namespace A183409

/-- `∑[A243099(n+7)]+1` -/
def P16147033393020120179.Spec : Prop :=
  ∀ n, P16147033393020120179.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P13322347041427076377

`A144677(A007494(n))+A080513(n)`
-/

namespace A183409.P13322347041427076377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144677 (A007494 n).toNat + A080513 n

end

end A183409.P13322347041427076377

namespace A183409

/-- `A144677(A007494(n))+A080513(n)` -/
def P13322347041427076377.Spec : Prop :=
  ∀ n, P13322347041427076377.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P16276813289736584407

`A144677(A007494(n))+A008619(n+1)`
-/

namespace A183409.P16276813289736584407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144677 (A007494 n).toNat + A008619 (n + 1)

end

end A183409.P16276813289736584407

namespace A183409

/-- `A144677(A007494(n))+A008619(n+1)` -/
def P16276813289736584407.Spec : Prop :=
  ∀ n, P16276813289736584407.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P13121467676793246459

`A080513(n)+A008670(A007310(n+1))`
-/

namespace A183409.P13121467676793246459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 n + A008670 (A007310 (n + 1)).toNat

end

end A183409.P13121467676793246459

namespace A183409

/-- `A080513(n)+A008670(A007310(n+1))` -/
def P13121467676793246459.Spec : Prop :=
  ∀ n, P13121467676793246459.a n = A183409 (n + 1)

end A183409

/-! ## A183409.P1158423370197360467

`A128141(A080827(n+2))`
-/

namespace A183409.P1158423370197360467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128141 (A080827 (n + 2)).toNat

end

end A183409.P1158423370197360467

namespace A183409

/-- `A128141(A080827(n+2))` -/
def P1158423370197360467.Spec : Prop :=
  ∀ n, P1158423370197360467.a n = A183409 (n + 1)

end A183409

/-!
# A183410: Number of nX3 binary arrays with each sum of a(1..i,1..j) no greater than i*j/2 and rows and columns in nondecreasing order.

The programs for A183410, there is no canonical definition to state claims against.
-/

/-! ## A183410.P13227427608203502416

`A183413(∑[n+2]+4)`
-/

namespace A183410.P13227427608203502416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183413 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183410.P13227427608203502416

/-!
# A183411: Number of nX4 binary arrays with each sum of a(1..i,1..j) no greater than i*j/2 and rows and columns in nondecreasing order.

The programs for A183411, there is no canonical definition to state claims against.
-/

/-! ## A183411.P10185409491353830807

`A183413(A374004(n+1))`
-/

namespace A183411.P10185409491353830807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183413 (A374004 (n + 1)).toNat

end

end A183411.P10185409491353830807

/-! ## A183411.P11912157341346081336

`A183413(A141214(n+1))`
-/

namespace A183411.P11912157341346081336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183413 (A141214 (n + 1)).toNat

end

end A183411.P11912157341346081336

/-!
# A183412: Number of nX5 binary arrays with each sum of a(1..i,1..j) no greater than i*j/2 and rows and columns in nondecreasing order.

The programs for A183412, there is no canonical definition to state claims against.
-/

/-! ## A183412.P11231431352873281822

`A183413(A374005(n+1))`
-/

namespace A183412.P11231431352873281822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183413 (A374005 (n + 1)).toNat

end

end A183412.P11231431352873281822

/-!
# A183413: T(n,k)=Number of nXk binary arrays with each sum of a(1..i,1..j) no greater than i*j/2 and rows and columns in nondecreasing order.

The programs for A183413, there is no canonical definition to state claims against.
-/

/-! ## A183413.P17989963518758659755

`row(A292257(A257613(n))+A060187(n+1))`
-/

namespace A183413.P17989963518758659755
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A292257 (A257613 n).toNat + A060187 (n + 1)).toNat

end

end A183413.P17989963518758659755

/-! ## A183413.P17659894789199581963

`A195119(A000005(A038319(n)))`
-/

namespace A183413.P17659894789199581963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195119 (A000005 (A038319 n).toNat).toNat

end

end A183413.P17659894789199581963

/-!
# A183414: Number of n X n 0..2 arrays with each sum of a(1..i,1..j) no greater than i*j.

The programs for A183414, there is no canonical definition to state claims against.
-/

/-! ## A183414.P14852888525218076432

`A183419(∑[4*n]+1)`
-/

namespace A183414.P14852888525218076432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183419 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183414.P14852888525218076432

/-!
# A183415: Number of nX2 0..2 arrays with each sum of a(1..i,1..j) no greater than i*j.

The programs for A183415, there is no canonical definition to state claims against.
-/

/-! ## A183415.P16978583595794928840

`A183419(∑[n+1]+2)`
-/

namespace A183415.P16978583595794928840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183419 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183415.P16978583595794928840

/-! ## A183415.P4671118634912855678

`record[A010054(n)*A183419(n+2)]`
-/

namespace A183415.P4671118634912855678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A183419 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183415.P4671118634912855678

/-! ## A183415.P10585403188050834713

`record[root(A183419(n+2), A062105(n))]`
-/

namespace A183415.P10585403188050834713
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A183419 (n + 2) : ℝ) ^ (1 / (A062105 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183415.P10585403188050834713

/-!
# A183416: Number of nX3 0..2 arrays with each sum of a(1..i,1..j) no greater than i*j.

The programs for A183416, there is no canonical definition to state claims against.
-/

/-! ## A183416.P10666428791919157327

`A183419(∑[n+2]+4)`
-/

namespace A183416.P10666428791919157327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183419 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183416.P10666428791919157327

/-!
# A183417: Number of nX4 0..2 arrays with each sum of a(1..i,1..j) no greater than i*j.

The programs for A183417, there is no canonical definition to state claims against.
-/

/-! ## A183417.P13746192920234248741

`A183419(A141214(n)+7)`
-/

namespace A183417.P13746192920234248741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183419 (A141214 n + 7).toNat

end

end A183417.P13746192920234248741

/-! ## A183417.P862107840794691528

`A183419(A141214(n+1))`
-/

namespace A183417.P862107840794691528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183419 (A141214 (n + 1)).toNat

end

end A183417.P862107840794691528

/-!
# A183418: Number of n X 5 0..2 arrays with each sum of a(1..i,1..j) no greater than i*j.

The programs for A183418, there is no canonical definition to state claims against.
-/

/-! ## A183418.P14654233857650266475

`A183419(A056000(n)+15)`
-/

namespace A183418.P14654233857650266475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183419 (A056000 n + 15).toNat

end

end A183418.P14654233857650266475

/-! ## A183418.P3074161869909521063

`A183419(A374005(n+1))`
-/

namespace A183418.P3074161869909521063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183419 (A374005 (n + 1)).toNat

end

end A183418.P3074161869909521063

/-!
# A183422: Ordering of the numbers in the tree A183420; complement of A183423.

The programs for A183422, there is no canonical definition to state claims against.
-/

/-! ## A183422.P11056822579515453552

`lt[0, Δ[A257023(n)]]`
-/

namespace A183422.P11056822579515453552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257023 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A183422.P11056822579515453552

/-! ## A183422.P6077099032853839024

`eq[1, A257022(2+n)]+1`
-/

namespace A183422.P6077099032853839024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257022 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A183422.P6077099032853839024

/-! ## A183422.P8735147643930418280

`lt[A257022(n+2), 2]+1`
-/

namespace A183422.P8735147643930418280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257022 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A183422.P8735147643930418280

/-! ## A183422.P5256203405026319953

`eq[1, Δ[A241834(2*(n+1))]]`
-/

namespace A183422.P5256203405026319953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241834 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A183422.P5256203405026319953

/-! ## A183422.P9455719297407672395

`record[n+3-A257022(n+3)]`
-/

namespace A183422.P9455719297407672395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - A257022 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183422.P9455719297407672395

/-! ## A183422.P1642747076241677533

`eq[1, A257022(abs(A131738(n)))]`
-/

namespace A183422.P1642747076241677533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257022 |A131738 n|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A183422.P1642747076241677533

/-! ## A183422.P16719077654848697244

`eq[1, A257022(A055087(n+1))]`
-/

namespace A183422.P16719077654848697244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257022 (A055087 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A183422.P16719077654848697244

/-! ## A183422.P7478154916940898194

`eq[1, A257022(A087156(n+1))]`
-/

namespace A183422.P7478154916940898194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257022 (A087156 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A183422.P7478154916940898194

/-! ## A183422.P16352299253247078530

`eq[1, A257022(A233583(n+2))]`
-/

namespace A183422.P16352299253247078530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257022 (A233583 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A183422.P16352299253247078530

/-! ## A183422.P14984756941021057793

`comp[A183423(n+1)-1]+1`
-/

namespace A183422.P14984756941021057793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183423 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A183422.P14984756941021057793

/-!
# A183423: Ordering of the numbers in tree A183421; complement of A183422.

The programs for A183423, the canonical program `A183423.P11999650306193014405` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183423 has offset 1).

The definition of A183423 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183423.P14594793304289976504

`comp[n-A257022(n)]`
-/

namespace A183423.P14594793304289976504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A257022 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A183423.P14594793304289976504

namespace A183423

/-- `comp[n-A257022(n)]` -/
def P14594793304289976504.Spec : Prop :=
  ∀ n, (P14594793304289976504.a n : ℤ) = A183423 (n + 1)

end A183423

/-! ## A183423.P3197634162756383157

`lt[1, A257022(1+n)]`
-/

namespace A183423.P3197634162756383157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257022 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A183423.P3197634162756383157

namespace A183423

/-- `lt[1, A257022(1+n)]` -/
def P3197634162756383157.Spec : Prop :=
  ∀ n, (P3197634162756383157.a n : ℤ) = A183423 (n + 1)

end A183423

/-! ## A183423.P15804152699266407873

`comp[eq[1, A257022(n+1)]]`
-/

namespace A183423.P15804152699266407873
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257022 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A183423.P15804152699266407873

namespace A183423

/-- `comp[eq[1, A257022(n+1)]]` -/
def P15804152699266407873.Spec : Prop :=
  ∀ n, (P15804152699266407873.a n : ℤ) = A183423 (n + 1)

end A183423

/-! ## A183423.P11999650306193014405

`lt[n*Δ[A257023(n)], n]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A183423

/-- `lt[n*Δ[A257023(n)], n]` -/
def P11999650306193014405.Spec : Prop :=
  ∀ n, (P11999650306193014405.a n : ℤ) = A183423 (n + 1)

theorem P11999650306193014405.correct : P11999650306193014405.Spec := by
  intro n
  simp only [A183423, Nat.add_sub_cancel]

end A183423

/-! ## A183423.P4655330090432598998

`comp[A183422(n+1)-1]+1`
-/

namespace A183423.P4655330090432598998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183422 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A183423.P4655330090432598998

namespace A183423

/-- `comp[A183422(n+1)-1]+1` -/
def P4655330090432598998.Spec : Prop :=
  ∀ n, (P4655330090432598998.a n : ℤ) = A183423 (n + 1)

end A183423

/-! ## A183423.P514776036279805721

`lt[Δ[A241834(2*(n+1))], 1]`
-/

namespace A183423.P514776036279805721
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241834 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A183423.P514776036279805721

namespace A183423

/-- `lt[Δ[A241834(2*(n+1))], 1]` -/
def P514776036279805721.Spec : Prop :=
  ∀ n, (P514776036279805721.a n : ℤ) = A183423 (n + 1)

end A183423

/-! ## A183423.P8322678703353682164

`lt[A054977(n), A257022(n)]-1`
-/

namespace A183423.P8322678703353682164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257022 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) - 1

end

end A183423.P8322678703353682164

namespace A183423

/-- `lt[A054977(n), A257022(n)]-1` -/
def P8322678703353682164.Spec : Prop :=
  ∀ n, P8322678703353682164.a n = A183423 (n + 1)

end A183423

/-! ## A183423.P974835221408919884

`lt[A057427(n), A257022(n)]-1`
-/

namespace A183423.P974835221408919884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257022 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) - 1

end

end A183423.P974835221408919884

namespace A183423

/-- `lt[A057427(n), A257022(n)]-1` -/
def P974835221408919884.Spec : Prop :=
  ∀ n, P974835221408919884.a n = A183423 (n + 1)

end A183423

/-! ## A183423.P11460172474463753958

`eq[1, A257022(A257022(n+1)+1)]`
-/

namespace A183423.P11460172474463753958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257022 (A257022 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A183423.P11460172474463753958

namespace A183423

/-- `eq[1, A257022(A257022(n+1)+1)]` -/
def P11460172474463753958.Spec : Prop :=
  ∀ n, (P11460172474463753958.a n : ℤ) = A183423 (n + 1)

end A183423

/-! ## A183423.P14034693449993256845

`record[A233583(n+1)-A263111(A257022(n))]`
-/

namespace A183423.P14034693449993256845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (n + 1) - A263111 (A257022 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183423.P14034693449993256845

namespace A183423

/-- `record[A233583(n+1)-A263111(A257022(n))]` -/
def P14034693449993256845.Spec : Prop :=
  ∀ n, P14034693449993256845.a n = A183423 (n + 1)

end A183423

/-!
# A183424: Half the number of n X n 0..2 arrays with no element equal its row sum plus its column sum mod 3.

The programs for A183424, there is no canonical definition to state claims against.
-/

/-! ## A183424.P5180672588518182546

`A183429(∑[4*n]+1)`
-/

namespace A183424.P5180672588518182546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183429 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183424.P5180672588518182546

/-!
# A183425: Half the number of n X 2 0..2 arrays with no element equal its row sum plus its column sum mod 3.

The programs for A183425, the canonical program `A183425.P398023806096275593` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183425 has offset 1).

The definition of A183425 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183425.P7299888854573146039

`ogf((3-3x-4x^2-2x^3)/(1-4x-x^3+4x^4))`
-/

namespace A183425.P7299888854573146039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -3, -4, -2] [1, -4, 0, -1, 4] n

end

end A183425.P7299888854573146039

namespace A183425

/-- `ogf((3-3x-4x^2-2x^3)/(1-4x-x^3+4x^4))` -/
def P7299888854573146039.Spec : Prop :=
  ∀ n, P7299888854573146039.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P13439458696285868033

`4*a(n-1)+a(n-3)-4*a(n-4)` with `a(0)=3, a(1)=9, a(2)=32, a(3)=129`
-/

namespace A183425.P13439458696285868033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 9, 32, 129] fun n a =>
  4 * a (n - 1) + a (n - 3) - 4 * a (n - 4)

end

end A183425.P13439458696285868033

namespace A183425

/-- `4*a(n-1)+a(n-3)-4*a(n-4)` -/
def P13439458696285868033.Spec : Prop :=
  ∀ n, P13439458696285868033.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P398023806096275593

`(n+1)²%3+2*4^n`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183425

/-- `(n+1)²%3+2*4^n` -/
def P398023806096275593.Spec : Prop :=
  ∀ n, (P398023806096275593.a n : ℤ) = A183425 (n + 1)

theorem P398023806096275593.correct : P398023806096275593.Spec := by
  intro n
  simp only [A183425, Nat.add_sub_cancel]

end A183425

/-! ## A183425.P17336697447175428867

`(1+n)²%3+4^n+4^n`
-/

namespace A183425.P17336697447175428867
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ 2 % 3 + 4 ^ n + 4 ^ n

end

end A183425.P17336697447175428867

namespace A183425

/-- `(1+n)²%3+4^n+4^n` -/
def P17336697447175428867.Spec : Prop :=
  ∀ n, (P17336697447175428867.a n : ℤ) = A183425 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P17336697447175428867.correct : P17336697447175428867.Spec := by
  intro n
  simp only [A183425, Nat.add_sub_cancel, A183425.P17336697447175428867.a, A183425.P398023806096275593.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A183425

/-! ## A183425.P8101194033668987177

`A010892(n)²+2*4^n`
-/

namespace A183425.P8101194033668987177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 n ^ 2 + (2 * 4 ^ n : ℤ)

end

end A183425.P8101194033668987177

namespace A183425

/-- `A010892(n)²+2*4^n` -/
def P8101194033668987177.Spec : Prop :=
  ∀ n, P8101194033668987177.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P12215039163991644084

`A004171(n)+(n+1)²%3`
-/

namespace A183425.P12215039163991644084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004171 n + (((n + 1) ^ 2 % 3 : ℕ) : ℤ)

end

end A183425.P12215039163991644084

namespace A183425

/-- `A004171(n)+(n+1)²%3` -/
def P12215039163991644084.Spec : Prop :=
  ∀ n, P12215039163991644084.a n = A183425 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12215039163991644084.correct : P12215039163991644084.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183425] [A183425.P12215039163991644084.a, A183425.P398023806096275593.a] [A004171, A004171.P4825528214568774058.a]

end A183425

/-! ## A183425.P7868005367158579668

`A011655(n+1)+2*4^n`
-/

namespace A183425.P7868005367158579668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 (n + 1) + (2 * 4 ^ n : ℤ)

end

end A183425.P7868005367158579668

namespace A183425

/-- `A011655(n+1)+2*4^n` -/
def P7868005367158579668.Spec : Prop :=
  ∀ n, P7868005367158579668.a n = A183425 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7868005367158579668.correct : P7868005367158579668.Spec := by
  intro n
  simp only [A183425, Nat.add_sub_cancel, A183425.P7868005367158579668.a, A183425.P398023806096275593.a, A011655, A011655.P15232422005463079339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A183425

/-! ## A183425.P10018402616891453577

`abs(1-A080425(n))+2*4^n`
-/

namespace A183425.P10018402616891453577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A080425 n| + (2 * 4 ^ n : ℤ)

end

end A183425.P10018402616891453577

namespace A183425

/-- `abs(1-A080425(n))+2*4^n` -/
def P10018402616891453577.Spec : Prop :=
  ∀ n, P10018402616891453577.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P5684497652864628979

`A130196(n+1)+2*4^n-1`
-/

namespace A183425.P5684497652864628979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130196 (n + 1) + ((2 * 4 ^ n : ℤ) - 1)

end

end A183425.P5684497652864628979

namespace A183425

/-- `A130196(n+1)+2*4^n-1` -/
def P5684497652864628979.Spec : Prop :=
  ∀ n, P5684497652864628979.a n = A183425 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5684497652864628979.correct : P5684497652864628979.Spec := by
  intro n
  simp only [A183425, Nat.add_sub_cancel, A183425.P5684497652864628979.a, A183425.P398023806096275593.a, A130196, A130196.P7264130166430657238.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A183425

/-! ## A183425.P8695729602894861602

`and(1, A000032(n+1))+2*4^n`
-/

namespace A183425.P8695729602894861602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A000032 (n + 1)) + (2 * 4 ^ n : ℤ)

end

end A183425.P8695729602894861602

namespace A183425

/-- `and(1, A000032(n+1))+2*4^n` -/
def P8695729602894861602.Spec : Prop :=
  ∀ n, P8695729602894861602.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P6584437129582735432

`and(1, A000045(n+1))+2*4^n`
-/

namespace A183425.P6584437129582735432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A000045 (n + 1)) + (2 * 4 ^ n : ℤ)

end

end A183425.P6584437129582735432

namespace A183425

/-- `and(1, A000045(n+1))+2*4^n` -/
def P6584437129582735432.Spec : Prop :=
  ∀ n, P6584437129582735432.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P5004220830232321427

`A283070(n)-A177702(n)`
-/

namespace A183425.P5004220830232321427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283070 n - A177702 n

end

end A183425.P5004220830232321427

namespace A183425

/-- `A283070(n)-A177702(n)` -/
def P5004220830232321427.Spec : Prop :=
  ∀ n, P5004220830232321427.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P6610210419519018804

`A308124(n)-A191597(n)`
-/

namespace A183425.P6610210419519018804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308124 n - A191597 n

end

end A183425.P6610210419519018804

namespace A183425

/-- `A308124(n)-A191597(n)` -/
def P6610210419519018804.Spec : Prop :=
  ∀ n, P6610210419519018804.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P15231320670587720426

`A004171(n)+abs(A010892(n))`
-/

namespace A183425.P15231320670587720426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004171 n + |A010892 n|

end

end A183425.P15231320670587720426

namespace A183425

/-- `A004171(n)+abs(A010892(n))` -/
def P15231320670587720426.Spec : Prop :=
  ∀ n, P15231320670587720426.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P14440597213569523717

`A004171(n)+A049347(n)²`
-/

namespace A183425.P14440597213569523717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004171 n + A049347 n ^ 2

end

end A183425.P14440597213569523717

namespace A183425

/-- `A004171(n)+A049347(n)²` -/
def P14440597213569523717.Spec : Prop :=
  ∀ n, P14440597213569523717.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P17241681625782882813

`A004171(n)+char[A032766(n)]`
-/

namespace A183425.P17241681625782882813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004171 n + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A183425.P17241681625782882813

namespace A183425

/-- `A004171(n)+char[A032766(n)]` -/
def P17241681625782882813.Spec : Prop :=
  ∀ n, P17241681625782882813.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P3231356976431912270

`A221130(n+1)-A130481(n)`
-/

namespace A183425.P3231356976431912270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221130 (n + 1) - A130481 n

end

end A183425.P3231356976431912270

namespace A183425

/-- `A221130(n+1)-A130481(n)` -/
def P3231356976431912270.Spec : Prop :=
  ∀ n, P3231356976431912270.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P12154056795342119178

`A204418(n)+A130752(2*n)`
-/

namespace A183425.P12154056795342119178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204418 n + A130752 (2 * n)

end

end A183425.P12154056795342119178

namespace A183425

/-- `A204418(n)+A130752(2*n)` -/
def P12154056795342119178.Spec : Prop :=
  ∀ n, P12154056795342119178.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P15800438555424403876

`and(A037660(n+1), A087289(n))`
-/

namespace A183425.P15800438555424403876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A037660 (n + 1)) (A087289 n)

end

end A183425.P15800438555424403876

namespace A183425

/-- `and(A037660(n+1), A087289(n))` -/
def P15800438555424403876.Spec : Prop :=
  ∀ n, P15800438555424403876.a n = A183425 (n + 1)

end A183425

/-! ## A183425.P12017856698059315176

`A004171(n)+A057078(n+2)²`
-/

namespace A183425.P12017856698059315176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004171 n + A057078 (n + 2) ^ 2

end

end A183425.P12017856698059315176

namespace A183425

/-- `A004171(n)+A057078(n+2)²` -/
def P12017856698059315176.Spec : Prop :=
  ∀ n, P12017856698059315176.a n = A183425 (n + 1)

end A183425

/-!
# A183426: Half the number of n X 3 0..2 arrays with no element equal its row sum plus its column sum mod 3.

The programs for A183426, the canonical program `A183426.P4371803264327980275` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183426 has offset 1).

The definition of A183426 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183426.P4371803264327980275

`ogf((9-40x-14x^3-112x^4-32x^6)/(1-8x-7x^3+56x^4-8x^6+64x^7))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183426

/-- `ogf((9-40x-14x^3-112x^4-32x^6)/(1-8x-7x^3+56x^4-8x^6+64x^7))` -/
def P4371803264327980275.Spec : Prop :=
  ∀ n, P4371803264327980275.a n = A183426 (n + 1)

theorem P4371803264327980275.correct : P4371803264327980275.Spec := by
  intro n
  simp only [A183426, Nat.add_sub_cancel]

end A183426

/-! ## A183426.P17007077726479757787

`A183429(∑[n+2]+4)`
-/

namespace A183426.P17007077726479757787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183429 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183426.P17007077726479757787

namespace A183426

/-- `A183429(∑[n+2]+4)` -/
def P17007077726479757787.Spec : Prop :=
  ∀ n, P17007077726479757787.a n = A183426 (n + 1)

end A183426

/-! ## A183426.P5492290585246623428

`record[A183429(A008795(n)+3)]`
-/

namespace A183426.P5492290585246623428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183429 (A008795 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183426.P5492290585246623428

namespace A183426

/-- `record[A183429(A008795(n)+3)]` -/
def P5492290585246623428.Spec : Prop :=
  ∀ n, P5492290585246623428.a n = A183426 (n + 1)

end A183426

/-! ## A183426.P18060063223454928168

`record[A183429(n+4)/A055584(n)]`
-/

namespace A183426.P18060063223454928168
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183429 (n + 4) : ℚ) / (A055584 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183426.P18060063223454928168

namespace A183426

/-- `record[A183429(n+4)/A055584(n)]` -/
def P18060063223454928168.Spec : Prop :=
  ∀ n, P18060063223454928168.a n = (A183426 (n + 1) : ℚ)

end A183426

/-!
# A183427: Half the number of nX4 0..2 arrays with no element equal its row sum plus its column sum mod 3.

The programs for A183427, there is no canonical definition to state claims against.
-/

/-! ## A183427.P14042824352322655319

`A183429(∑[n+3]+7)`
-/

namespace A183427.P14042824352322655319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183429 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A183427.P14042824352322655319

/-!
# A183428: Half the number of nX5 0..2 arrays with no element equal its row sum plus its column sum mod 3.

The programs for A183428, there is no canonical definition to state claims against.
-/

/-! ## A183428.P4497962680378231325

`A183429(Δ[A264443(n)])`
-/

namespace A183428.P4497962680378231325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183429 (f1 (n + 1) - f1 n).toNat

end

end A183428.P4497962680378231325

/-!
# A183429: T(n,k)=Half the number of nXk 0..2 arrays with no element equal its row sum plus its column sum mod 3.

The programs for A183429, there is no canonical definition to state claims against.
-/

/-! ## A183429.P7919425774201718593

`A229163(A008300(n))+A098355(n)`
-/

namespace A183429.P7919425774201718593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229163 (A008300 n).toNat + A098355 n

end

end A183429.P7919425774201718593

/-! ## A183429.P8728269311758401277

`A157235(A168517(n))+A098355(n)`
-/

namespace A183429.P8728269311758401277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157235 (A168517 n).toNat + A098355 n

end

end A183429.P8728269311758401277

/-! ## A183429.P11750471196982343995

`A342720(A176204(n))+A098355(n)`
-/

namespace A183429.P11750471196982343995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342720 (A176204 n).toNat + A098355 n

end

end A183429.P11750471196982343995

/-! ## A183429.P17109466552819651767

`A098355(n)+A007036(A008292(n+1))`
-/

namespace A183429.P17109466552819651767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098355 n + A007036 (A008292 (n + 1)).toNat

end

end A183429.P17109466552819651767

/-!
# A183430: One third the number of n X 2 0..3 arrays with no element equal to its row sum plus its column sum mod 4.

The programs for A183430, the canonical program `A183430.P3757247350152759363` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183430 has offset 1).

The definition of A183430 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183430.P5314630215443062502

`ogf((4-9x-3x^2)/(1-9x-x^2+9x^3))`
-/

namespace A183430.P5314630215443062502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -9, -3] [1, -9, -1, 9] n

end

end A183430.P5314630215443062502

namespace A183430

/-- `ogf((4-9x-3x^2)/(1-9x-x^2+9x^3))` -/
def P5314630215443062502.Spec : Prop :=
  ∀ n, P5314630215443062502.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P16474218854407090760

`9*a(n-1)+a(n-2)-9*a(n-3)` with `a(0)=4, a(1)=27, a(2)=244`
-/

namespace A183430.P16474218854407090760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 27, 244] fun n a =>
  9 * a (n - 1) + a (n - 2) - 9 * a (n - 3)

end

end A183430.P16474218854407090760

namespace A183430

/-- `9*a(n-1)+a(n-2)-9*a(n-3)` -/
def P16474218854407090760.Spec : Prop :=
  ∀ n, P16474218854407090760.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P11968389141127260201

`∑[ogf((-4+9x+3x^2)/(-1+8x+9x^2))]`
-/

namespace A183430.P11968389141127260201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -9, -3] [1, -8, -9] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183430.P11968389141127260201

namespace A183430

/-- `∑[ogf((-4+9x+3x^2)/(-1+8x+9x^2))]` -/
def P11968389141127260201.Spec : Prop :=
  ∀ n, P11968389141127260201.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P3751199753918484259

`char[2*n]+3*9^n`
-/

namespace A183430.P3751199753918484259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + 3 * 9 ^ n

end

end A183430.P3751199753918484259

namespace A183430

/-- `char[2*n]+3*9^n` -/
def P3751199753918484259.Spec : Prop :=
  ∀ n, (P3751199753918484259.a n : ℤ) = A183430 (n + 1)

end A183430

/-! ## A183430.P3757247350152759363

`ceil(and(1, n+1)/2+3*9^n)`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183430

/-- `ceil(and(1, n+1)/2+3*9^n)` -/
def P3757247350152759363.Spec : Prop :=
  ∀ n, P3757247350152759363.a n = A183430 (n + 1)

theorem P3757247350152759363.correct : P3757247350152759363.Spec := by
  intro n
  simp only [A183430, Nat.add_sub_cancel]

end A183430

/-! ## A183430.P3060485797952441519

`and(1, a(n-1))+3^(2*n+1)` with `a(0)=4`
-/

namespace A183430.P3060485797952441519
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  Nat.land 1 (a (n - 1)) + 3 ^ (2 * n + 1)

end

end A183430.P3060485797952441519

namespace A183430

/-- `and(1, a(n-1))+3^(2*n+1)` -/
def P3060485797952441519.Spec : Prop :=
  ∀ n, (P3060485797952441519.a n : ℤ) = A183430 (n + 1)

end A183430

/-! ## A183430.P16606906527704302301

`∑[-a(n-1)]+3^(2*n+1)` with `a(0)=1`
-/

namespace A183430.P16606906527704302301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (3 ^ (2 * n + 1) : ℤ)

end

end A183430.P16606906527704302301

namespace A183430

/-- `∑[-a(n-1)]+3^(2*n+1)` -/
def P16606906527704302301.Spec : Prop :=
  ∀ n, P16606906527704302301.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P4401139842917962420

`abs(n%2-A199561(n))`
-/

namespace A183430.P4401139842917962420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((n % 2 : ℕ) : ℤ) - A199561 n|

end

end A183430.P4401139842917962420

namespace A183430

/-- `abs(n%2-A199561(n))` -/
def P4401139842917962420.Spec : Prop :=
  ∀ n, P4401139842917962420.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P13111070188697487378

`Δ[A039306(n)+round(n/2)]`
-/

namespace A183430.P13111070188697487378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039306 n + SequenceMachineLib.roundAway ((n : ℚ) / 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183430.P13111070188697487378

namespace A183430

/-- `Δ[A039306(n)+round(n/2)]` -/
def P13111070188697487378.Spec : Prop :=
  ∀ n, P13111070188697487378.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P5315061562621977441

`Δ[A039300(2*n)+ceil(n/2)]`
-/

namespace A183430.P5315061562621977441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039300 (2 * n) + ⌈(n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183430.P5315061562621977441

namespace A183430

/-- `Δ[A039300(2*n)+ceil(n/2)]` -/
def P5315061562621977441.Spec : Prop :=
  ∀ n, P5315061562621977441.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P11945053725457525868

`Δ[A110654(n)+A039306(n)]`
-/

namespace A183430.P11945053725457525868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n + A039306 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183430.P11945053725457525868

namespace A183430

/-- `Δ[A110654(n)+A039306(n)]` -/
def P11945053725457525868.Spec : Prop :=
  ∀ n, P11945053725457525868.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P14527263893654575750

`Δ[A325153(n+1)-A004526(n)]`
-/

namespace A183430.P14527263893654575750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325153 (n + 1) - A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183430.P14527263893654575750

namespace A183430

/-- `Δ[A325153(n+1)-A004526(n)]` -/
def P14527263893654575750.Spec : Prop :=
  ∀ n, P14527263893654575750.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P3689871020858531672

`Δ[A325153(n+1)-A008619(n)]`
-/

namespace A183430.P3689871020858531672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325153 (n + 1) - A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183430.P3689871020858531672

namespace A183430

/-- `Δ[A325153(n+1)-A008619(n)]` -/
def P3689871020858531672.Spec : Prop :=
  ∀ n, P3689871020858531672.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P9586900307218156737

`Δ[A110654(n)+A006342(2*n)]`
-/

namespace A183430.P9586900307218156737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n + A006342 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183430.P9586900307218156737

namespace A183430

/-- `Δ[A110654(n)+A006342(2*n)]` -/
def P9586900307218156737.Spec : Prop :=
  ∀ n, P9586900307218156737.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P5176687500544892175

`Δ[A110654(n)+A039300(2*n)]`
-/

namespace A183430.P5176687500544892175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n + A039300 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183430.P5176687500544892175

namespace A183430

/-- `Δ[A110654(n)+A039300(2*n)]` -/
def P5176687500544892175.Spec : Prop :=
  ∀ n, P5176687500544892175.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P14457360430207448462

`Δ[A183119(2*n)-A004526(n)]`
-/

namespace A183430.P14457360430207448462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183119 (2 * n) - A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183430.P14457360430207448462

namespace A183430

/-- `Δ[A183119(2*n)-A004526(n)]` -/
def P14457360430207448462.Spec : Prop :=
  ∀ n, P14457360430207448462.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P2284006085744914043

`Δ[A183119(2*n)-A008619(n)]`
-/

namespace A183430.P2284006085744914043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183119 (2 * n) - A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183430.P2284006085744914043

namespace A183430

/-- `Δ[A183119(2*n)-A008619(n)]` -/
def P2284006085744914043.Spec : Prop :=
  ∀ n, P2284006085744914043.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P43089881749473992

`xor(A010678(n), A034472(2*n+1))`
-/

namespace A183430.P43089881749473992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010678 n) (A034472 (2 * n + 1))

end

end A183430.P43089881749473992

namespace A183430

/-- `xor(A010678(n), A034472(2*n+1))` -/
def P43089881749473992.Spec : Prop :=
  ∀ n, P43089881749473992.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P8754674106994295000

`xor(A010687(n), A168607(2*n+1))`
-/

namespace A183430.P8754674106994295000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010687 n) (A168607 (2 * n + 1))

end

end A183430.P8754674106994295000

namespace A183430

/-- `xor(A010687(n), A168607(2*n+1))` -/
def P8754674106994295000.Spec : Prop :=
  ∀ n, P8754674106994295000.a n = A183430 (n + 1)

end A183430

/-! ## A183430.P7728016647056521019

`Δ[A008619(n+1)+A006342(2*n)]`
-/

namespace A183430.P7728016647056521019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (n + 1) + A006342 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183430.P7728016647056521019

namespace A183430

/-- `Δ[A008619(n+1)+A006342(2*n)]` -/
def P7728016647056521019.Spec : Prop :=
  ∀ n, P7728016647056521019.a n = A183430 (n + 1)

end A183430

/-!
# A183431: One third the number of nX3 0..3 arrays with no element equal to its row sum plus its column sum mod 4.

The programs for A183431, there is no canonical definition to state claims against.
-/

/-! ## A183431.P7522187898167399270

`A183433(∑[n+2]+4)`
-/

namespace A183431.P7522187898167399270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183433 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183431.P7522187898167399270

/-!
# A183432: One third the number of nX4 0..3 arrays with no element equal to its row sum plus its column sum mod 4.

The programs for A183432, there is no canonical definition to state claims against.
-/

/-! ## A183432.P13153846439664517090

`A183433(C(n+5, 2)-n)`
-/

namespace A183432.P13153846439664517090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183433 (Nat.choose (n + 5) 2 - n)

end

end A183432.P13153846439664517090

/-!
# A183434: Number of n X n binary arrays with every 1 having exactly one king-move neighbor equal to 1.

The programs for A183434, there is no canonical definition to state claims against.
-/

/-! ## A183434.P1815578240657086265

`A183442((n+1)²+n²)`
-/

namespace A183434.P1815578240657086265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183442 ((n + 1) ^ 2 + n ^ 2)

end

end A183434.P1815578240657086265

/-! ## A183434.P11327504212375646033

`record[gcd(A003987(n), A183442(n+1))]`
-/

namespace A183434.P11327504212375646033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A183442 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183434.P11327504212375646033

/-!
# A183435: Number of n X 2 binary arrays with every 1 having exactly one king-move neighbor equal to 1.

The programs for A183435, the canonical program `A183435.P3144148003250862390` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183435 has offset 1).

The definition of A183435 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 285 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183435.P8967076752983558463

`ogf((2+5x+4x^2)/(1-x-x^2-4x^3))`
-/

namespace A183435.P8967076752983558463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 5, 4] [1, -1, -1, -4] n

end

end A183435.P8967076752983558463

namespace A183435

/-- `ogf((2+5x+4x^2)/(1-x-x^2-4x^3))` -/
def P8967076752983558463.Spec : Prop :=
  ∀ n, P8967076752983558463.a n = A183435 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8967076752983558463.correct : P8967076752983558463.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183435, Nat.add_sub_cancel, A183435.P8967076752983558463.a, A183435.P3144148003250862390.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A183435

/-! ## A183435.P8912763668088184052

`a(n-1)+a(n-2)+4*a(n-3)` with `a(0)=2, a(1)=7, a(2)=13`
-/

namespace A183435.P8912763668088184052
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 7, 13] fun n a =>
  a (n - 1) + a (n - 2) + 4 * a (n - 3)

end

end A183435.P8912763668088184052

namespace A183435

/-- `a(n-1)+a(n-2)+4*a(n-3)` -/
def P8912763668088184052.Spec : Prop :=
  ∀ n, (P8912763668088184052.a n : ℤ) = A183435 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P8912763668088184052.correct : P8912763668088184052.Spec := by
  intro n
  simp only [A183435, Nat.add_sub_cancel, A183435.P8912763668088184052.a, A183435.P3144148003250862390.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A183435

/-! ## A183435.P3144148003250862390

`a(n-1)+a(n-2)+4*a(n-3)` with `a(0)=2, a(1)=7, a(2)=13`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183435

/-- `a(n-1)+a(n-2)+4*a(n-3)` -/
def P3144148003250862390.Spec : Prop :=
  ∀ n, (P3144148003250862390.a n : ℤ) = A183435 (n + 1)

theorem P3144148003250862390.correct : P3144148003250862390.Spec := by
  intro n
  simp only [A183435, Nat.add_sub_cancel]

end A183435

/-! ## A183435.P8631607607342694488

`A183442(∑[n+1]+2)`
-/

namespace A183435.P8631607607342694488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183442 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183435.P8631607607342694488

namespace A183435

/-- `A183442(∑[n+1]+2)` -/
def P8631607607342694488.Spec : Prop :=
  ∀ n, P8631607607342694488.a n = A183435 (n + 1)

end A183435

/-! ## A183435.P8322041941097230239

`record[A183442(A117142(n+2))]`
-/

namespace A183435.P8322041941097230239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183442 (A117142 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183435.P8322041941097230239

namespace A183435

/-- `record[A183442(A117142(n+2))]` -/
def P8322041941097230239.Spec : Prop :=
  ∀ n, P8322041941097230239.a n = A183435 (n + 1)

end A183435

/-!
# A183436: Number of n X 3 binary arrays with every 1 having exactly one king-move neighbor equal to 1.

The programs for A183436, the canonical program `A183436.P1231781934162138897` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183436 has offset 1).

The definition of A183436 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 215 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183436.P1231781934162138897

`ogf((3+10x+7x^2-3x^3-4x^4-2x^5)/(1-x-3x^2-8x^3+x^4+2x^5+2x^6))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183436

/-- `ogf((3+10x+7x^2-3x^3-4x^4-2x^5)/(1-x-3x^2-8x^3+x^4+2x^5+2x^6))` -/
def P1231781934162138897.Spec : Prop :=
  ∀ n, P1231781934162138897.a n = A183436 (n + 1)

theorem P1231781934162138897.correct : P1231781934162138897.Spec := by
  intro n
  simp only [A183436, Nat.add_sub_cancel]

end A183436

/-! ## A183436.P17047505418714818390

`A183442(∑[n+2]+4)`
-/

namespace A183436.P17047505418714818390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183442 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183436.P17047505418714818390

namespace A183436

/-- `A183442(∑[n+2]+4)` -/
def P17047505418714818390.Spec : Prop :=
  ∀ n, P17047505418714818390.a n = A183436 (n + 1)

end A183436

/-!
# A183437: Number of n X 4 binary arrays with every 1 having exactly one king-move neighbor equal to 1.

The programs for A183437, the canonical program `A183437.P6350156654670878718` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183437 has offset 1).

The definition of A183437 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 161 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183437.P6350156654670878718

`ogf((4+24x+37x^2-63x^4-80x^5-46x^6-11x^7+7x^8)/(1-x-6x^2-26x^3-15x^4+12x^5+52x^6+28x^7+18x^8-7x^9))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183437

/-- `ogf((4+24x+37x^2-63x^4-80x^5-46x^6-11x^7+7x^8)/(1-x-6x^2-26x^3-15x^4+12x^5+52x^6+28x^7+18x^8-7x^9))` -/
def P6350156654670878718.Spec : Prop :=
  ∀ n, P6350156654670878718.a n = A183437 (n + 1)

theorem P6350156654670878718.correct : P6350156654670878718.Spec := by
  intro n
  simp only [A183437, Nat.add_sub_cancel]

end A183437

/-! ## A183437.P13424292348874657392

`A183442(A374004(n+1))`
-/

namespace A183437.P13424292348874657392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183442 (A374004 (n + 1)).toNat

end

end A183437.P13424292348874657392

namespace A183437

/-- `A183442(A374004(n+1))` -/
def P13424292348874657392.Spec : Prop :=
  ∀ n, P13424292348874657392.a n = A183437 (n + 1)

end A183437

/-! ## A183437.P17419335548478288798

`A183442(A141214(n+1))`
-/

namespace A183437.P17419335548478288798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183442 (A141214 (n + 1)).toNat

end

end A183437.P17419335548478288798

namespace A183437

/-- `A183442(A141214(n+1))` -/
def P17419335548478288798.Spec : Prop :=
  ∀ n, P17419335548478288798.a n = A183437 (n + 1)

end A183437

/-!
# A183438: Number of nX5 binary arrays with every 1 having exactly one king-move neighbor equal to 1.

The programs for A183438, there is no canonical definition to state claims against.
-/

/-! ## A183438.P8062178973258385840

`A183442(A374005(n+1))`
-/

namespace A183438.P8062178973258385840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183442 (A374005 (n + 1)).toNat

end

end A183438.P8062178973258385840

/-!
# A183439: Number of nX6 binary arrays with every 1 having exactly one king-move neighbor equal to 1.

The programs for A183439, there is no canonical definition to state claims against.
-/

/-! ## A183439.P3651412671341460078

`A183442(A374007(n+1))`
-/

namespace A183439.P3651412671341460078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183442 (A374007 (n + 1)).toNat

end

end A183439.P3651412671341460078

/-!
# A183440: Number of nX7 binary arrays with every 1 having exactly one king-move neighbor equal to 1.

The programs for A183440, there is no canonical definition to state claims against.
-/

/-! ## A183440.P4502014831601082791

`A183442(A374008(n+1))`
-/

namespace A183440.P4502014831601082791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183442 (A374008 (n + 1)).toNat

end

end A183440.P4502014831601082791

/-!
# A183441: Number of nX8 binary arrays with every 1 having exactly one king-move neighbor equal to 1.

The programs for A183441, there is no canonical definition to state claims against.
-/

/-! ## A183441.P13770175737472201802

`A183442(A374009(n+1))`
-/

namespace A183441.P13770175737472201802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183442 (A374009 (n + 1)).toNat

end

end A183441.P13770175737472201802

/-!
# A183442: T(n,k)=Number of nXk binary arrays with every 1 having exactly one king-move neighbor equal to 1.

The programs for A183442, there is no canonical definition to state claims against.
-/

/-! ## A183442.P15670516043707077972

`A296019(n+1)-A184159(A099594(n))`
-/

namespace A183442.P15670516043707077972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296019 (n + 1) - A184159 (A099594 n).toNat

end

end A183442.P15670516043707077972

/-! ## A183442.P967374711249316000

`A296019(n+1)-A037800(A189111(n+1))`
-/

namespace A183442.P967374711249316000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296019 (n + 1) - A037800 (A189111 (n + 1)).toNat

end

end A183442.P967374711249316000

/-! ## A183442.P17723676553072875519

`A296019(n+1)-A326291(A036561(n))`
-/

namespace A183442.P17723676553072875519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296019 (n + 1) - A326291 (A036561 n).toNat

end

end A183442.P17723676553072875519

/-! ## A183442.P11628367856109301956

`A296019(n+1)-A324417(A000010(n+1))`
-/

namespace A183442.P11628367856109301956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296019 (n + 1) - A324417 (A000010 (n + 1)).toNat

end

end A183442.P11628367856109301956

/-! ## A183442.P6919079037820410150

`A296019(n+1)-A324417(A293484(n+1))`
-/

namespace A183442.P6919079037820410150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296019 (n + 1) - A324417 (A293484 (n + 1)).toNat

end

end A183442.P6919079037820410150

/-!
# A183443: Number of n X n binary arrays with every 1 having exactly two king-move neighbors equal to 1.

The programs for A183443, there is no canonical definition to state claims against.
-/

/-! ## A183443.P7132338094566052685

`A183450(∑[4*n]+1)`
-/

namespace A183443.P7132338094566052685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183450 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183443.P7132338094566052685

/-! ## A183443.P7908264891912365256

`record[A003982(n)*A183450(n+1)]`
-/

namespace A183443.P7908264891912365256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183443.P7908264891912365256

/-! ## A183443.P11385184598936753984

`record[gcd(A114327(n), A183450(n+1))]`
-/

namespace A183443.P11385184598936753984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A183450 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183443.P11385184598936753984

/-! ## A183443.P14657468913664629471

`record[root(A183450(n+1), A341458(n+1))]`
-/

namespace A183443.P14657468913664629471
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A183450 (n + 1) : ℝ) ^ (1 / (A341458 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183443.P14657468913664629471

/-!
# A183444: Number of n X 3 binary arrays with every 1 having exactly two king-move neighbors equal to 1.

The programs for A183444, the canonical program `A183444.P8164685705778460166` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183444 has offset 1).

The definition of A183444 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 254 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183444.P8164685705778460166

`ogf((1+7x+x^2-5x^3-2x^5)/(1-2x+x^2-8x^3+7x^4-2x^5+2x^6))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183444

/-- `ogf((1+7x+x^2-5x^3-2x^5)/(1-2x+x^2-8x^3+7x^4-2x^5+2x^6))` -/
def P8164685705778460166.Spec : Prop :=
  ∀ n, P8164685705778460166.a n = A183444 (n + 1)

theorem P8164685705778460166.correct : P8164685705778460166.Spec := by
  intro n
  simp only [A183444, Nat.add_sub_cancel]

end A183444

/-! ## A183444.P8486920041128079714

`A183450(∑[n+2]+4)`
-/

namespace A183444.P8486920041128079714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183450 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183444.P8486920041128079714

namespace A183444

/-- `A183450(∑[n+2]+4)` -/
def P8486920041128079714.Spec : Prop :=
  ∀ n, P8486920041128079714.a n = A183444 (n + 1)

end A183444

/-! ## A183444.P4445023718686898105

`record[A183450(A347633(n+1))]`
-/

namespace A183444.P4445023718686898105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183450 (A347633 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183444.P4445023718686898105

namespace A183444

/-- `record[A183450(A347633(n+1))]` -/
def P4445023718686898105.Spec : Prop :=
  ∀ n, P4445023718686898105.a n = A183444 (n + 1)

end A183444

/-!
# A183445: Number of n X 4 binary arrays with every 1 having exactly two king-move neighbors equal to 1.

The programs for A183445, the canonical program `A183445.P13034831145038507873` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183445 has offset 1).

The definition of A183445 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 203 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183445.P13034831145038507873

`ogf((1+10x-10x^2-36x^3-10x^4+10x^5+4x^6-x^8)/(1-3x-x^2-5x^3+18x^4+16x^5-7x^6-3x^7-x^8+x^9))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183445

/-- `ogf((1+10x-10x^2-36x^3-10x^4+10x^5+4x^6-x^8)/(1-3x-x^2-5x^3+18x^4+16x^5-7x^6-3x^7-x^8+x^9))` -/
def P13034831145038507873.Spec : Prop :=
  ∀ n, P13034831145038507873.a n = A183445 (n + 1)

theorem P13034831145038507873.correct : P13034831145038507873.Spec := by
  intro n
  simp only [A183445, Nat.add_sub_cancel]

end A183445

/-! ## A183445.P8585596793121487121

`A183450(A374004(n+1))`
-/

namespace A183445.P8585596793121487121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183450 (A374004 (n + 1)).toNat

end

end A183445.P8585596793121487121

namespace A183445

/-- `A183450(A374004(n+1))` -/
def P8585596793121487121.Spec : Prop :=
  ∀ n, P8585596793121487121.a n = A183445 (n + 1)

end A183445

/-! ## A183445.P9485946900188153825

`A183450(A141214(n+1))`
-/

namespace A183445.P9485946900188153825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183450 (A141214 (n + 1)).toNat

end

end A183445.P9485946900188153825

namespace A183445

/-- `A183450(A141214(n+1))` -/
def P9485946900188153825.Spec : Prop :=
  ∀ n, P9485946900188153825.a n = A183445 (n + 1)

end A183445

/-!
# A183446: Number of nX5 binary arrays with every 1 having exactly two king-move neighbors equal to 1.

The programs for A183446, there is no canonical definition to state claims against.
-/

/-! ## A183446.P5828991783312303105

`A183450(A374005(n+1))`
-/

namespace A183446.P5828991783312303105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183450 (A374005 (n + 1)).toNat

end

end A183446.P5828991783312303105

/-!
# A183447: Number of nX6 binary arrays with every 1 having exactly two king-move neighbors equal to 1.

The programs for A183447, there is no canonical definition to state claims against.
-/

/-! ## A183447.P17552849832138181778

`A183450(A374007(n+1))`
-/

namespace A183447.P17552849832138181778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183450 (A374007 (n + 1)).toNat

end

end A183447.P17552849832138181778

/-!
# A183448: Number of nX7 binary arrays with every 1 having exactly two king-move neighbors equal to 1.

The programs for A183448, there is no canonical definition to state claims against.
-/

/-! ## A183448.P9568684489854524447

`A183450(A374008(n+1))`
-/

namespace A183448.P9568684489854524447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183450 (A374008 (n + 1)).toNat

end

end A183448.P9568684489854524447

/-!
# A183449: Number of nX8 binary arrays with every 1 having exactly two king-move neighbors equal to 1.

The programs for A183449, there is no canonical definition to state claims against.
-/

/-! ## A183449.P11244430172272546419

`A183450(A374009(n+1))`
-/

namespace A183449.P11244430172272546419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183450 (A374009 (n + 1)).toNat

end

end A183449.P11244430172272546419

/-!
# A183450: T(n,k)=Number of nXk binary arrays with every 1 having exactly two king-move neighbors equal to 1.

The programs for A183450, there is no canonical definition to state claims against.
-/

/-! ## A183450.P11522744047099383706

`A296128(n+1)-A092575(A056940(n))`
-/

namespace A183450.P11522744047099383706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296128 (n + 1) - A092575 (A056940 n).toNat

end

end A183450.P11522744047099383706

/-! ## A183450.P452549627625365040

`A296128(n+1)-A000038(A274068(n+1))`
-/

namespace A183450.P452549627625365040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296128 (n + 1) - A000038 (A274068 (n + 1)).toNat

end

end A183450.P452549627625365040

/-!
# A183451: Number of n X n binary arrays with every 1 having exactly three king-move neighbors equal to 1.

The programs for A183451, there is no canonical definition to state claims against.
-/

/-! ## A183451.P5890338692176230082

`A183456(∑[4*n]+1)`
-/

namespace A183451.P5890338692176230082
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183456 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183451.P5890338692176230082

/-! ## A183451.P4912408002626399239

`record[A183456(A370980(n))]`
-/

namespace A183451.P4912408002626399239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183456 (A370980 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183451.P4912408002626399239

/-! ## A183451.P1538729805986537430

`record[A183456(Δ[A235355(n)])]`
-/

namespace A183451.P1538729805986537430
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183456 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183451.P1538729805986537430

/-! ## A183451.P8061484849615903393

`record[A183456(A330613(n+1))]`
-/

namespace A183451.P8061484849615903393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183456 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183451.P8061484849615903393

/-! ## A183451.P6252479077869305213

`record[A003982(n)*A183456(n+1)]`
-/

namespace A183451.P6252479077869305213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183456 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183451.P6252479077869305213

/-!
# A183452: Number of n X 5 binary arrays with every 1 having exactly three king-move neighbors equal to 1.

The programs for A183452, there is no canonical definition to state claims against.
-/

/-! ## A183452.P16179698889861529680

`A183456(∑[n+4]+11)`
-/

namespace A183452.P16179698889861529680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183456 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A183452.P16179698889861529680

/-!
# A183453: Number of nX6 binary arrays with every 1 having exactly three king-move neighbors equal to 1.

The programs for A183453, there is no canonical definition to state claims against.
-/

/-! ## A183453.P4051518794291411786

`A183456(∑[n+5]+16)`
-/

namespace A183453.P4051518794291411786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183456 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A183453.P4051518794291411786

/-!
# A183454: Number of nX7 binary arrays with every 1 having exactly three king-move neighbors equal to 1.

The programs for A183454, there is no canonical definition to state claims against.
-/

/-! ## A183454.P1681307681590863373

`A183456(A000124(n+6)+6)`
-/

namespace A183454.P1681307681590863373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183456 (A000124 (n + 6) + 6).toNat

end

end A183454.P1681307681590863373

/-! ## A183454.P8123212999331128081

`A183456(A374008(n+1))`
-/

namespace A183454.P8123212999331128081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183456 (A374008 (n + 1)).toNat

end

end A183454.P8123212999331128081

/-!
# A183455: Number of n X 8 binary arrays with every 1 having exactly three king-move neighbors equal to 1.

The programs for A183455, there is no canonical definition to state claims against.
-/

/-! ## A183455.P12068832570761050271

`A183456(A166136(n+6)+2)`
-/

namespace A183455.P12068832570761050271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183456 (A166136 (n + 6) + 2).toNat

end

end A183455.P12068832570761050271

/-! ## A183455.P7018635794147258522

`A183456(A374009(n+1))`
-/

namespace A183455.P7018635794147258522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183456 (A374009 (n + 1)).toNat

end

end A183455.P7018635794147258522

/-!
# A183456: T(n,k) = Number of n X k binary arrays with every 1 having exactly three king-move neighbors equal to 1.

The programs for A183456, there is no canonical definition to state claims against.
-/

/-! ## A183456.P12390660120918040346

`A296313(n+1)-A025469(A189610(n+1))`
-/

namespace A183456.P12390660120918040346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296313 (n + 1) - A025469 (A189610 (n + 1)).toNat

end

end A183456.P12390660120918040346

/-! ## A183456.P9082354333234426515

`A296313(n+1)-A085982(A219217(n+1))`
-/

namespace A183456.P9082354333234426515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296313 (n + 1) - A085982 (A219217 (n + 1)).toNat

end

end A183456.P9082354333234426515

/-! ## A183456.P15766548320569618446

`A296313(n+1)-A316869(8^A326292(n))`
-/

namespace A183456.P15766548320569618446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296313 (n + 1) - A316869 (SequenceMachineLib.roundAway ((8 : ℚ) ^ (A326292 n : ℤ))).toNat

end

end A183456.P15766548320569618446

/-! ## A183456.P12668152225214531543

`A296313(n+1)-A326292(n*A326292(n))`
-/

namespace A183456.P12668152225214531543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296313 (n + 1) - A326292 ((n : ℤ) * A326292 n).toNat

end

end A183456.P12668152225214531543

/-! ## A183456.P5677760385025666003

`A296313(n+1)-A121373(A263094(2*(n+1)))`
-/

namespace A183456.P5677760385025666003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296313 (n + 1) - A121373 (A263094 (2 * (n + 1))).toNat

end

end A183456.P5677760385025666003

/-!
# A183457: Number of (n+4)X(n+4) binary arrays with every 1 having exactly three king-move neighbors equal to 1 but with no 2X2 blocks of 1s.

The programs for A183457, there is no canonical definition to state claims against.
-/

/-! ## A183457.P14600104105955501391

`A183465(∑[4*n]+1)`
-/

namespace A183457.P14600104105955501391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183465 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183457.P14600104105955501391

/-! ## A183457.P11723064518205230863

`record[A183465(∑[A266981(n)])]`
-/

namespace A183457.P11723064518205230863
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266981 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183465 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183457.P11723064518205230863

/-! ## A183457.P1536158148861284677

`record[A003982(n)*A183465(n+1)]`
-/

namespace A183457.P1536158148861284677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183465 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183457.P1536158148861284677

/-!
# A183458: Number of (n+4)X5 binary arrays with every 1 having exactly three king-move neighbors equal to 1 but with no 2X2 blocks of 1s.

The programs for A183458, there is no canonical definition to state claims against.
-/

/-! ## A183458.P14764967818280707447

`A183465(∑[n]+1)`
-/

namespace A183458.P14764967818280707447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183465 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183458.P14764967818280707447

/-!
# A183459: Number of (n+4)X6 binary arrays with every 1 having exactly three king-move neighbors equal to 1 but with no 2X2 blocks of 1s.

The programs for A183459, there is no canonical definition to state claims against.
-/

/-! ## A183459.P15547754790614378572

`A183465(∑[n+1]+2)`
-/

namespace A183459.P15547754790614378572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183465 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183459.P15547754790614378572

/-! ## A183459.P330117906071279552

`record[A183465(A286157(n+1)+2)]`
-/

namespace A183459.P330117906071279552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183465 (A286157 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183459.P330117906071279552

/-! ## A183459.P10809161518065893397

`record[A183465(n+1)/A119825(n)]`
-/

namespace A183459.P10809161518065893397
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183465 (n + 1) : ℚ) / (A119825 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183459.P10809161518065893397

/-! ## A183459.P754189837761394505

`record[gcd(A183465(n+2), A360099(n))]`
-/

namespace A183459.P754189837761394505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A183465 (n + 2)) (A360099 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183459.P754189837761394505

/-!
# A183460: Number of (n+4)X7 binary arrays with every 1 having exactly three king-move neighbors equal to 1 but with no 2X2 blocks of 1s.

The programs for A183460, there is no canonical definition to state claims against.
-/

/-! ## A183460.P2739484924371778718

`A183465(∑[n+2]+4)`
-/

namespace A183460.P2739484924371778718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183465 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183460.P2739484924371778718

/-!
# A183461: Number of (n+4)X8 binary arrays with every 1 having exactly three king-move neighbors equal to 1 but with no 2X2 blocks of 1s.

The programs for A183461, there is no canonical definition to state claims against.
-/

/-! ## A183461.P13603076590158454875

`A183465(∑[n+3]+7)`
-/

namespace A183461.P13603076590158454875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183465 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A183461.P13603076590158454875

/-!
# A183462: Number of (n+4) X 9 binary arrays with every 1 having exactly three king-move neighbors equal to 1 but with no 2 X 2 blocks of 1's.

The programs for A183462, there is no canonical definition to state claims against.
-/

/-! ## A183462.P16748906503433903962

`A183465(∑[n+4]+11)`
-/

namespace A183462.P16748906503433903962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183465 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A183462.P16748906503433903962

/-!
# A183463: Number of (n+4)X10 binary arrays with every 1 having exactly three king-move neighbors equal to 1 but with no 2X2 blocks of 1s.

The programs for A183463, there is no canonical definition to state claims against.
-/

/-! ## A183463.P7591868237687851256

`A183465(A374007(n+1))`
-/

namespace A183463.P7591868237687851256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183465 (A374007 (n + 1)).toNat

end

end A183463.P7591868237687851256

/-!
# A183464: Number of (n+4)X11 binary arrays with every 1 having exactly three king-move neighbors equal to 1 but with no 2X2 blocks of 1s.

The programs for A183464, there is no canonical definition to state claims against.
-/

/-! ## A183464.P16956097921029817131

`A183465(A374008(n+1))`
-/

namespace A183464.P16956097921029817131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183465 (A374008 (n + 1)).toNat

end

end A183464.P16956097921029817131

/-!
# A183466: Number of n X n binary arrays with every element equal to either the sum mod 2 of its vertical neighbors or the sum mod 2 of its horizontal neighbors.

The programs for A183466, there is no canonical definition to state claims against.
-/

/-! ## A183466.P2198435343157574539

`A183474(∑[4*n]+1)`
-/

namespace A183466.P2198435343157574539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183466.P2198435343157574539

/-! ## A183466.P4629507606486061543

`record[A003982(n)*A183474(n+1)]`
-/

namespace A183466.P4629507606486061543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183474 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183466.P4629507606486061543

/-! ## A183466.P4937887741658207352

`record[gcd(A114327(n), A183474(n+1))]`
-/

namespace A183466.P4937887741658207352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A183474 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183466.P4937887741658207352

/-!
# A183467: Number of n X 2 binary arrays with every element equal to either the sum mod 2 of its vertical neighbors or the sum mod 2 of its horizontal neighbors.

The programs for A183467, the canonical program `A183467.P4445125462386225376` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183467 has offset 1).

The definition of A183467 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 268 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183467.P5586913032800156778

`ogf((2+2x-4x^3-4x^4-4x^5)/(1-2x-4x^3+4x^4+4x^6))`
-/

namespace A183467.P5586913032800156778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, 0, -4, -4, -4] [1, -2, 0, -4, 4, 0, 4] n

end

end A183467.P5586913032800156778

namespace A183467

/-- `ogf((2+2x-4x^3-4x^4-4x^5)/(1-2x-4x^3+4x^4+4x^6))` -/
def P5586913032800156778.Spec : Prop :=
  ∀ n, P5586913032800156778.a n = A183467 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5586913032800156778.correct : P5586913032800156778.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183467, Nat.add_sub_cancel, A183467.P5586913032800156778.a, A183467.P4445125462386225376.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A183467

/-! ## A183467.P4445125462386225376

`2*a(n-1)+4*a(n-3)-4*a(n-4)-4*a(n-6)` with `a(0)=2, a(1)=6, a(2)=12, a(3)=28, a(4)=68, a(5)=156`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183467

/-- `2*a(n-1)+4*a(n-3)-4*a(n-4)-4*a(n-6)` -/
def P4445125462386225376.Spec : Prop :=
  ∀ n, P4445125462386225376.a n = A183467 (n + 1)

theorem P4445125462386225376.correct : P4445125462386225376.Spec := by
  intro n
  simp only [A183467, Nat.add_sub_cancel]

end A183467

/-! ## A183467.P635512808648073700

`A183474(∑[n+1]+2)`
-/

namespace A183467.P635512808648073700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183467.P635512808648073700

namespace A183467

/-- `A183474(∑[n+1]+2)` -/
def P635512808648073700.Spec : Prop :=
  ∀ n, P635512808648073700.a n = A183467 (n + 1)

end A183467

/-! ## A183467.P4324760118451371097

`record[A010054(n)*A183474(n+2)]`
-/

namespace A183467.P4324760118451371097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A183474 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183467.P4324760118451371097

namespace A183467

/-- `record[A010054(n)*A183474(n+2)]` -/
def P4324760118451371097.Spec : Prop :=
  ∀ n, P4324760118451371097.a n = A183467 (n + 1)

end A183467

/-! ## A183467.P9836517157855410846

`record[gcd(A002262(n), A183474(n+2))]`
-/

namespace A183467.P9836517157855410846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A183474 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183467.P9836517157855410846

namespace A183467

/-- `record[gcd(A002262(n), A183474(n+2))]` -/
def P9836517157855410846.Spec : Prop :=
  ∀ n, (P9836517157855410846.a n : ℤ) = A183467 (n + 1)

end A183467

/-!
# A183468: Number of nX3 binary arrays with every element equal to either the sum mod 2 of its vertical neighbors or the sum mod 2 of its horizontal neighbors.

The programs for A183468, there is no canonical definition to state claims against.
-/

/-! ## A183468.P2480302878975246796

`A183474(∑[n+2]+4)`
-/

namespace A183468.P2480302878975246796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183468.P2480302878975246796

/-!
# A183469: Number of nX4 binary arrays with every element equal to either the sum mod 2 of its vertical neighbors or the sum mod 2 of its horizontal neighbors.

The programs for A183469, there is no canonical definition to state claims against.
-/

/-! ## A183469.P18212764374878317060

`A183474(A141214(n)+7)`
-/

namespace A183469.P18212764374878317060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (A141214 n + 7).toNat

end

end A183469.P18212764374878317060

/-! ## A183469.P4556310852520165122

`A183474(A141214(n+1))`
-/

namespace A183469.P4556310852520165122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (A141214 (n + 1)).toNat

end

end A183469.P4556310852520165122

/-!
# A183470: Number of nX5 binary arrays with every element equal to either the sum mod 2 of its vertical neighbors or the sum mod 2 of its horizontal neighbors.

The programs for A183470, there is no canonical definition to state claims against.
-/

/-! ## A183470.P18151472408261271474

`A183474(A167499(n+3))`
-/

namespace A183470.P18151472408261271474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (A167499 (n + 3)).toNat

end

end A183470.P18151472408261271474

/-! ## A183470.P9155655538696126591

`A183474(A374005(n+1))`
-/

namespace A183470.P9155655538696126591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (A374005 (n + 1)).toNat

end

end A183470.P9155655538696126591

/-!
# A183471: Number of nX6 binary arrays with every element equal to either the sum mod 2 of its vertical neighbors or the sum mod 2 of its horizontal neighbors.

The programs for A183471, there is no canonical definition to state claims against.
-/

/-! ## A183471.P2169145703539723424

`A183474(eq[7, A131818(n+1)])`
-/

namespace A183471.P2169145703539723424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A183471.P2169145703539723424

/-! ## A183471.P11410740097939852078

`A183474(A374007(n+1))`
-/

namespace A183471.P11410740097939852078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (A374007 (n + 1)).toNat

end

end A183471.P11410740097939852078

/-!
# A183472: Number of nX7 binary arrays with every element equal to either the sum mod 2 of its vertical neighbors or the sum mod 2 of its horizontal neighbors.

The programs for A183472, there is no canonical definition to state claims against.
-/

/-! ## A183472.P13601035781246716436

`A183474(eq[11, A066657(n)])`
-/

namespace A183472.P13601035781246716436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A183472.P13601035781246716436

/-! ## A183472.P6202976470577968369

`A183474(A374008(n+1))`
-/

namespace A183472.P6202976470577968369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (A374008 (n + 1)).toNat

end

end A183472.P6202976470577968369

/-!
# A183473: Number of nX8 binary arrays with every element equal to either the sum mod 2 of its vertical neighbors or the sum mod 2 of its horizontal neighbors.

The programs for A183473, there is no canonical definition to state claims against.
-/

/-! ## A183473.P6200439476560562888

`A183474(eq[13, A066657(n)])`
-/

namespace A183473.P6200439476560562888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A183473.P6200439476560562888

/-! ## A183473.P16013765464566678465

`A183474(A374009(n+1))`
-/

namespace A183473.P16013765464566678465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183474 (A374009 (n + 1)).toNat

end

end A183473.P16013765464566678465

/-!
# A183474: T(n,k)=Number of nXk binary arrays with every element equal to either the sum mod 2 of its vertical neighbors or the sum mod 2 of its horizontal neighbors.

The programs for A183474, there is no canonical definition to state claims against.
-/

/-! ## A183474.P18207571765761550826

`A296320(n+1)+A153246(A054125(n)!)`
-/

namespace A183474.P18207571765761550826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296320 (n + 1) + A153246 (Nat.factorial (A054125 n).toNat)

end

end A183474.P18207571765761550826

/-! ## A183474.P9626333039788455484

`A296320(n+1)+A003849(A185497(n+1))`
-/

namespace A183474.P9626333039788455484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296320 (n + 1) + A003849 (A185497 (n + 1)).toNat

end

end A183474.P9626333039788455484

/-! ## A183474.P12756746803061849758

`A295097(n+1)+A185894(A298834(n+1))`
-/

namespace A183474.P12756746803061849758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295097 (n + 1) + A185894 (A298834 (n + 1)).toNat

end

end A183474.P12756746803061849758

/-! ## A183474.P5037767020486748609

`A185894(A298834(n+1))+A065640(A295551(n+1))`
-/

namespace A183474.P5037767020486748609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185894 (A298834 (n + 1)).toNat + A065640 (A295551 (n + 1)).toNat

end

end A183474.P5037767020486748609

/-! ## A183474.P1071995883210115661

`A331162(A296320(n+1)%A053926(n+1))`
-/

namespace A183474.P1071995883210115661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331162 (Int.tmod (A296320 (n + 1)) (A053926 (n + 1))).toNat

end

end A183474.P1071995883210115661

/-!
# A183475: Number of n X n 0..2 arrays with every element equal to either the sum mod 3 of its vertical neighbors or the sum mod 3 of its horizontal neighbors.

The programs for A183475, there is no canonical definition to state claims against.
-/

/-! ## A183475.P8813103465363921450

`A183483(∑[4*n]+1)`
-/

namespace A183475.P8813103465363921450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183475.P8813103465363921450

/-! ## A183475.P3498220746928379872

`record[A183483(Δ[A235355(n)])]`
-/

namespace A183475.P3498220746928379872
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183475.P3498220746928379872

/-!
# A183476: Number of n X 2 0..2 arrays with every element equal to either the sum mod 3 of its vertical neighbors or the sum mod 3 of its horizontal neighbors.

The programs for A183476, the canonical program `A183476.P14257802660311757528` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183476 has offset 1).

The definition of A183476 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 183 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183476.P14257802660311757528

`ogf((3+6x-6x^2-18x^3-36x^4-36x^5)/(1-3x-12x^3+18x^4+36x^6))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183476

/-- `ogf((3+6x-6x^2-18x^3-36x^4-36x^5)/(1-3x-12x^3+18x^4+36x^6))` -/
def P14257802660311757528.Spec : Prop :=
  ∀ n, P14257802660311757528.a n = A183476 (n + 1)

theorem P14257802660311757528.correct : P14257802660311757528.Spec := by
  intro n
  simp only [A183476, Nat.add_sub_cancel]

end A183476

/-! ## A183476.P10474153274086192052

`A183483(∑[n+1]+2)`
-/

namespace A183476.P10474153274086192052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183476.P10474153274086192052

namespace A183476

/-- `A183483(∑[n+1]+2)` -/
def P10474153274086192052.Spec : Prop :=
  ∀ n, P10474153274086192052.a n = A183476 (n + 1)

end A183476

/-! ## A183476.P12275635414476502829

`record[A010054(n)*A183483(n+2)]`
-/

namespace A183476.P12275635414476502829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A183483 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183476.P12275635414476502829

namespace A183476

/-- `record[A010054(n)*A183483(n+2)]` -/
def P12275635414476502829.Spec : Prop :=
  ∀ n, P12275635414476502829.a n = A183476 (n + 1)

end A183476

/-! ## A183476.P8842479916310623038

`record[A183483(A133263(∑[(-1)^(n%3)]))]`
-/

namespace A183476.P8842479916310623038
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n % 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (A133263 (∑ j ∈ Finset.range (n + 1), f2 j).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183476.P8842479916310623038

namespace A183476

/-- `record[A183483(A133263(∑[(-1)^(n%3)]))]` -/
def P8842479916310623038.Spec : Prop :=
  ∀ n, P8842479916310623038.a n = A183476 (n + 1)

end A183476

/-!
# A183477: Number of nX3 0..2 arrays with every element equal to either the sum mod 3 of its vertical neighbors or the sum mod 3 of its horizontal neighbors.

The programs for A183477, there is no canonical definition to state claims against.
-/

/-! ## A183477.P7373031912275873419

`A183483(∑[n+2]+4)`
-/

namespace A183477.P7373031912275873419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183477.P7373031912275873419

/-! ## A183477.P17191329120924896437

`record[gcd(A122204(n), A183483(n+4))]`
-/

namespace A183477.P17191329120924896437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A122204 n) (A183483 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183477.P17191329120924896437

/-!
# A183478: Number of nX4 0..2 arrays with every element equal to either the sum mod 3 of its vertical neighbors or the sum mod 3 of its horizontal neighbors.

The programs for A183478, there is no canonical definition to state claims against.
-/

/-! ## A183478.P8581291584188792721

`A183483(∑[n+3]+7)`
-/

namespace A183478.P8581291584188792721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A183478.P8581291584188792721

/-! ## A183478.P2372411398685568938

`record[A183483(A141214(∑{e}[n+1, #]+1))]`
-/

namespace A183478.P2372411398685568938
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (A141214 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183478.P2372411398685568938

/-!
# A183479: Number of nX5 0..2 arrays with every element equal to either the sum mod 3 of its vertical neighbors or the sum mod 3 of its horizontal neighbors.

The programs for A183479, there is no canonical definition to state claims against.
-/

/-! ## A183479.P10896654075029947367

`A183483(A167499(3+n))`
-/

namespace A183479.P10896654075029947367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (A167499 (3 + n)).toNat

end

end A183479.P10896654075029947367

/-! ## A183479.P13254668716929855983

`A183483(A374005(n+1))`
-/

namespace A183479.P13254668716929855983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (A374005 (n + 1)).toNat

end

end A183479.P13254668716929855983

/-!
# A183480: Number of nX6 0..2 arrays with every element equal to either the sum mod 3 of its vertical neighbors or the sum mod 3 of its horizontal neighbors.

The programs for A183480, there is no canonical definition to state claims against.
-/

/-! ## A183480.P12235554486963107097

`A183483(A166136(n+4))`
-/

namespace A183480.P12235554486963107097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (A166136 (n + 4)).toNat

end

end A183480.P12235554486963107097

/-! ## A183480.P4978251486424806810

`A183483(A374007(n+1))`
-/

namespace A183480.P4978251486424806810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (A374007 (n + 1)).toNat

end

end A183480.P4978251486424806810

/-!
# A183481: Number of nX7 0..2 arrays with every element equal to either the sum mod 3 of its vertical neighbors or the sum mod 3 of its horizontal neighbors.

The programs for A183481, there is no canonical definition to state claims against.
-/

/-! ## A183481.P244977184080793134

`A183483(A374008(n+1))`
-/

namespace A183481.P244977184080793134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (A374008 (n + 1)).toNat

end

end A183481.P244977184080793134

/-!
# A183482: Number of nX8 0..2 arrays with every element equal to either the sum mod 3 of its vertical neighbors or the sum mod 3 of its horizontal neighbors.

The programs for A183482, there is no canonical definition to state claims against.
-/

/-! ## A183482.P3061848035053677810

`A183483(A374009(n+1))`
-/

namespace A183482.P3061848035053677810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183483 (A374009 (n + 1)).toNat

end

end A183482.P3061848035053677810

/-!
# A183483: T(n,k)=Number of nXk 0..2 arrays with every element equal to either the sum mod 3 of its vertical neighbors or the sum mod 3 of its horizontal neighbors.

The programs for A183483, there is no canonical definition to state claims against.
-/

/-! ## A183483.P559643950643642752

`or(A220259(n+1), A327041(A168293(n)))`
-/

namespace A183483.P559643950643642752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A220259 (n + 1)) (A327041 (A168293 n).toNat)

end

end A183483.P559643950643642752

/-! ## A183483.P14367266186677810986

`or(A220259(n+1), A351835(A220242(n+1)))`
-/

namespace A183483.P14367266186677810986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A220259 (n + 1)) (A351835 (A220242 (n + 1)).toNat)

end

end A183483.P14367266186677810986

/-! ## A183483.P5350658421662555026

`or(A168293(n), A232615(A014206(n)))`
-/

namespace A183483.P5350658421662555026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A168293 n) (A232615 (A014206 n).toNat)

end

end A183483.P5350658421662555026

/-! ## A183483.P4739001805589697431

`or(A001222(A150848(n)), A196856(n+1))`
-/

namespace A183483.P4739001805589697431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001222 (A150848 n).toNat) (A196856 (n + 1))

end

end A183483.P4739001805589697431

/-! ## A183483.P6268623996404072818

`or(A001222(A150848(n)), A296599(n+1))`
-/

namespace A183483.P6268623996404072818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001222 (A150848 n).toNat) (A296599 (n + 1))

end

end A183483.P6268623996404072818

/-!
# A183484: Number of n X n 0..3 arrays with every element equal to either the sum mod 4 of its vertical neighbors or the sum mod 4 of its horizontal neighbors.

The programs for A183484, there is no canonical definition to state claims against.
-/

/-! ## A183484.P8245382011870930293

`A183492(∑[4*n]+1)`
-/

namespace A183484.P8245382011870930293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183492 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183484.P8245382011870930293

/-!
# A183485: Number of n X 2 0..3 arrays with every element equal to either the sum mod 4 of its vertical neighbors or the sum mod 4 of its horizontal neighbors.

The programs for A183485, the canonical program `A183485.P13169977342976492377` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183485 has offset 1).

The definition of A183485 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 150 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183485.P13169977342976492377

`ogf((4+12x-24x^2-48x^3-144x^4-144x^5)/(1-4x-24x^3+48x^4+144x^6))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183485

/-- `ogf((4+12x-24x^2-48x^3-144x^4-144x^5)/(1-4x-24x^3+48x^4+144x^6))` -/
def P13169977342976492377.Spec : Prop :=
  ∀ n, P13169977342976492377.a n = A183485 (n + 1)

theorem P13169977342976492377.correct : P13169977342976492377.Spec := by
  intro n
  simp only [A183485, Nat.add_sub_cancel]

end A183485

/-! ## A183485.P11562084356356008855

`A183492(∑[n+1]+2)`
-/

namespace A183485.P11562084356356008855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183492 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183485.P11562084356356008855

namespace A183485

/-- `A183492(∑[n+1]+2)` -/
def P11562084356356008855.Spec : Prop :=
  ∀ n, P11562084356356008855.a n = A183485 (n + 1)

end A183485

/-! ## A183485.P3808749124740114454

`record[A183492(A061857(n+1)+2)]`
-/

namespace A183485.P3808749124740114454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183492 (A061857 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183485.P3808749124740114454

namespace A183485

/-- `record[A183492(A061857(n+1)+2)]` -/
def P3808749124740114454.Spec : Prop :=
  ∀ n, P3808749124740114454.a n = A183485 (n + 1)

end A183485

/-! ## A183485.P18425314871532461139

`record[A010054(n)*A183492(n+2)]`
-/

namespace A183485.P18425314871532461139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A183492 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183485.P18425314871532461139

namespace A183485

/-- `record[A010054(n)*A183492(n+2)]` -/
def P18425314871532461139.Spec : Prop :=
  ∀ n, P18425314871532461139.a n = A183485 (n + 1)

end A183485

/-!
# A183486: Number of n X 3 0..3 arrays with every element equal to either the sum mod 4 of its vertical neighbors or the sum mod 4 of its horizontal neighbors.

The programs for A183486, there is no canonical definition to state claims against.
-/

/-! ## A183486.P11074738741607186046

`A183492(∑[n+2]+4)`
-/

namespace A183486.P11074738741607186046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183492 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183486.P11074738741607186046

/-!
# A183487: Number of nX4 0..3 arrays with every element equal to either the sum mod 4 of its vertical neighbors or the sum mod 4 of its horizontal neighbors.

The programs for A183487, there is no canonical definition to state claims against.
-/

/-! ## A183487.P18115699657599085313

`A183492(A374004(n+1))`
-/

namespace A183487.P18115699657599085313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183492 (A374004 (n + 1)).toNat

end

end A183487.P18115699657599085313

/-! ## A183487.P16695845057413013219

`A183492(A141214(n+1))`
-/

namespace A183487.P16695845057413013219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183492 (A141214 (n + 1)).toNat

end

end A183487.P16695845057413013219

/-!
# A183488: Number of nX5 0..3 arrays with every element equal to either the sum mod 4 of its vertical neighbors or the sum mod 4 of its horizontal neighbors.

The programs for A183488, there is no canonical definition to state claims against.
-/

/-! ## A183488.P2151827440546811005

`A183492(A374005(n+1))`
-/

namespace A183488.P2151827440546811005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183492 (A374005 (n + 1)).toNat

end

end A183488.P2151827440546811005

/-!
# A183489: Number of n X 6 0..3 arrays with every element equal to either the sum mod 4 of its vertical neighbors or the sum mod 4 of its horizontal neighbors.

The programs for A183489, there is no canonical definition to state claims against.
-/

/-! ## A183489.P7074191116962452763

`A183492(A374007(n+1))`
-/

namespace A183489.P7074191116962452763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183492 (A374007 (n + 1)).toNat

end

end A183489.P7074191116962452763

/-!
# A183490: Number of nX7 0..3 arrays with every element equal to either the sum mod 4 of its vertical neighbors or the sum mod 4 of its horizontal neighbors.

The programs for A183490, there is no canonical definition to state claims against.
-/

/-! ## A183490.P15070314723690086339

`A183492(A374008(n+1))`
-/

namespace A183490.P15070314723690086339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183492 (A374008 (n + 1)).toNat

end

end A183490.P15070314723690086339

/-!
# A183491: Number of nX8 0..3 arrays with every element equal to either the sum mod 4 of its vertical neighbors or the sum mod 4 of its horizontal neighbors.

The programs for A183491, there is no canonical definition to state claims against.
-/

/-! ## A183491.P3054355240069128459

`A183492(A374009(n+1))`
-/

namespace A183491.P3054355240069128459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183492 (A374009 (n + 1)).toNat

end

end A183491.P3054355240069128459

/-!
# A183493: Half the number of n X n 0..2 arrays with no element equal to the sum mod 3 of its horizontal and vertical neighbors.

The programs for A183493, there is no canonical definition to state claims against.
-/

/-! ## A183493.P5522524498959664974

`A183501(∑[4*n]+1)`
-/

namespace A183493.P5522524498959664974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183501 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183493.P5522524498959664974

/-!
# A183494: Half the number of nX1 0..2 arrays with no element equal to the sum mod 3 of its horizontal and vertical neighbors.

The programs for A183494, the canonical program `A183494.P3190851867238133307` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183494 has offset 1).

The definition of A183494 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183494.P400204928586928028

`ogf((1+x-2x^2-2x^3)/(1-2x-2x^3+4x^4))`
-/

namespace A183494.P400204928586928028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -2, -2] [1, -2, 0, -2, 4] n

end

end A183494.P400204928586928028

namespace A183494

/-- `ogf((1+x-2x^2-2x^3)/(1-2x-2x^3+4x^4))` -/
def P400204928586928028.Spec : Prop :=
  ∀ n, P400204928586928028.a n = A183494 (n + 1)

end A183494

/-! ## A183494.P16942478053364928542

`2*a(n-1)+2*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=8`
-/

namespace A183494.P16942478053364928542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 4, 8] fun n a =>
  2 * a (n - 1) + 2 * a (n - 3) - 4 * a (n - 4)

end

end A183494.P16942478053364928542

namespace A183494

/-- `2*a(n-1)+2*a(n-3)-4*a(n-4)` -/
def P16942478053364928542.Spec : Prop :=
  ∀ n, P16942478053364928542.a n = A183494 (n + 1)

end A183494

/-! ## A183494.P12613840953527263952

`2^n+A077957(A005131(n))`
-/

namespace A183494.P12613840953527263952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) + A077957 (A005131 n).toNat

end

end A183494.P12613840953527263952

namespace A183494

/-- `2^n+A077957(A005131(n))` -/
def P12613840953527263952.Spec : Prop :=
  ∀ n, P12613840953527263952.a n = A183494 (n + 1)

end A183494

/-! ## A183494.P3190851867238133307

`A106624(A005131(n))+A000079(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A183494

/-- `A106624(A005131(n))+A000079(n)` -/
def P3190851867238133307.Spec : Prop :=
  ∀ n, P3190851867238133307.a n = A183494 (n + 1)

theorem P3190851867238133307.correct : P3190851867238133307.Spec := by
  intro n
  simp only [A183494, Nat.add_sub_cancel]

end A183494

/-! ## A183494.P11521810921662319466

`A106624(2*n)+A106624(A005131(n))`
-/

namespace A183494.P11521810921662319466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106624 (2 * n) + A106624 (A005131 n).toNat

end

end A183494.P11521810921662319466

namespace A183494

/-- `A106624(2*n)+A106624(A005131(n))` -/
def P11521810921662319466.Spec : Prop :=
  ∀ n, P11521810921662319466.a n = A183494 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11521810921662319466.correct : P11521810921662319466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183494] [A183494.P11521810921662319466.a, A183494.P3190851867238133307.a] [A000079, A000079.P10855139691139572931.a, A005131, A005131.P14294973501855526929.a, A106624, A106624.P14898792505523328215.a]

end A183494

/-! ## A183494.P14894626937096633396

`A060546(2*n)+A140426(2*n)-A140426(2*n+1)`
-/

namespace A183494.P14894626937096633396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060546 (2 * n) + (A140426 (2 * n) - A140426 (2 * n + 1))

end

end A183494.P14894626937096633396

namespace A183494

/-- `A060546(2*n)+A140426(2*n)-A140426(2*n+1)` -/
def P14894626937096633396.Spec : Prop :=
  ∀ n, P14894626937096633396.a n = A183494 (n + 1)

end A183494

/-! ## A183494.P14230105132133351525

`A068010(n+2)-A068010(n)`
-/

namespace A183494.P14230105132133351525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068010 (n + 2) - A068010 n

end

end A183494.P14230105132133351525

namespace A183494

/-- `A068010(n+2)-A068010(n)` -/
def P14230105132133351525.Spec : Prop :=
  ∀ n, P14230105132133351525.a n = A183494 (n + 1)

end A183494

/-! ## A183494.P14200696168136273548

`Δ[A068010(n+1)+A068010(n)]`
-/

namespace A183494.P14200696168136273548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068010 (n + 1) + A068010 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183494.P14200696168136273548

namespace A183494

/-- `Δ[A068010(n+1)+A068010(n)]` -/
def P14200696168136273548.Spec : Prop :=
  ∀ n, P14200696168136273548.a n = A183494 (n + 1)

end A183494

/-! ## A183494.P6323992100140004568

`Δ[A173862(3*(n+1))+A173862(n+2)]`
-/

namespace A183494.P6323992100140004568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173862 (3 * (n + 1)) + A173862 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183494.P6323992100140004568

namespace A183494

/-- `Δ[A173862(3*(n+1))+A173862(n+2)]` -/
def P6323992100140004568.Spec : Prop :=
  ∀ n, P6323992100140004568.a n = A183494 (n + 1)

end A183494

/-! ## A183494.P13553998541082596937

`Δ[A000079(A002264(n+1))+A000079(n)]`
-/

namespace A183494.P13553998541082596937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002264 (n + 1)).toNat + A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183494.P13553998541082596937

namespace A183494

/-- `Δ[A000079(A002264(n+1))+A000079(n)]` -/
def P13553998541082596937.Spec : Prop :=
  ∀ n, P13553998541082596937.a n = A183494 (n + 1)

end A183494

/-! ## A183494.P18186538666031479714

`Δ[A000225(A002264(n+1))+A000225(n)]`
-/

namespace A183494.P18186538666031479714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A002264 (n + 1)).toNat + A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183494.P18186538666031479714

namespace A183494

/-- `Δ[A000225(A002264(n+1))+A000225(n)]` -/
def P18186538666031479714.Spec : Prop :=
  ∀ n, P18186538666031479714.a n = A183494 (n + 1)

end A183494

/-! ## A183494.P5184317917598602844

`Δ[A094373(A008620(n+1))+A094373(n+1)]`
-/

namespace A183494.P5184317917598602844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 (A008620 (n + 1)).toNat + A094373 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183494.P5184317917598602844

namespace A183494

/-- `Δ[A094373(A008620(n+1))+A094373(n+1)]` -/
def P5184317917598602844.Spec : Prop :=
  ∀ n, P5184317917598602844.a n = A183494 (n + 1)

end A183494

/-! ## A183494.P15923044601623227844

`Δ[Δ[A200672(n+1)+2^n]]`
-/

namespace A183494.P15923044601623227844
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200672 (n + 1) + (2 ^ n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183494.P15923044601623227844

namespace A183494

/-- `Δ[Δ[A200672(n+1)+2^n]]` -/
def P15923044601623227844.Spec : Prop :=
  ∀ n, P15923044601623227844.a n = A183494 (n + 1)

end A183494

/-! ## A183494.P1701919226689790770

`(A133851(2*n+1)+2*A000079(n)²)/A000079(n+1)`
-/

namespace A183494.P1701919226689790770
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133851 (2 * n + 1) + 2 * A000079 n ^ 2 : ℚ) / (A000079 (n + 1) : ℚ)

end

end A183494.P1701919226689790770

namespace A183494

/-- `(A133851(2*n+1)+2*A000079(n)²)/A000079(n+1)` -/
def P1701919226689790770.Spec : Prop :=
  ∀ n, P1701919226689790770.a n = (A183494 (n + 1) : ℚ)

end A183494

/-! ## A183494.P4226282843520865666

`(A133851(2*n+1)+A000079(2*n+1))/A000079(n+1)`
-/

namespace A183494.P4226282843520865666
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133851 (2 * n + 1) + A000079 (2 * n + 1) : ℚ) / (A000079 (n + 1) : ℚ)

end

end A183494.P4226282843520865666

namespace A183494

/-- `(A133851(2*n+1)+A000079(2*n+1))/A000079(n+1)` -/
def P4226282843520865666.Spec : Prop :=
  ∀ n, P4226282843520865666.a n = (A183494 (n + 1) : ℚ)

end A183494

/-!
# A183495: Half the number of n X 2 0..2 arrays with no element equal to the sum mod 3 of its horizontal and vertical neighbors.

The programs for A183495, the canonical program `A183495.P11678933357200344259` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183495 has offset 1).

The definition of A183495 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 164 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183495.P11678933357200344259

`ogf((3-3x-12x^2-4x^3+28x^4-48x^5-96x^6+256x^7+128x^8)/(1-4x-4x^2+16x^3-16x^6+64x^7+64x^8-256x^9))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183495

/-- `ogf((3-3x-12x^2-4x^3+28x^4-48x^5-96x^6+256x^7+128x^8)/(1-4x-4x^2+16x^3-16x^6+64x^7+64x^8-256x^9))` -/
def P11678933357200344259.Spec : Prop :=
  ∀ n, P11678933357200344259.a n = A183495 (n + 1)

theorem P11678933357200344259.correct : P11678933357200344259.Spec := by
  intro n
  simp only [A183495, Nat.add_sub_cancel]

end A183495

/-! ## A183495.P8598436149036923016

`A183501(2+∑[n+1])`
-/

namespace A183495.P8598436149036923016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183501 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A183495.P8598436149036923016

namespace A183495

/-- `A183501(2+∑[n+1])` -/
def P8598436149036923016.Spec : Prop :=
  ∀ n, P8598436149036923016.a n = A183495 (n + 1)

end A183495

/-! ## A183495.P14796459823868062230

`record[A183501(n+2)/A060538(n+1)]`
-/

namespace A183495.P14796459823868062230
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183501 (n + 2) : ℚ) / (A060538 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183495.P14796459823868062230

namespace A183495

/-- `record[A183501(n+2)/A060538(n+1)]` -/
def P14796459823868062230.Spec : Prop :=
  ∀ n, P14796459823868062230.a n = (A183495 (n + 1) : ℚ)

end A183495

/-! ## A183495.P13095991076343697922

`record[A183501(Δ[A003453(n+5)])]`
-/

namespace A183495.P13095991076343697922
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183501 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183495.P13095991076343697922

namespace A183495

/-- `record[A183501(Δ[A003453(n+5)])]` -/
def P13095991076343697922.Spec : Prop :=
  ∀ n, P13095991076343697922.a n = A183495 (n + 1)

end A183495

/-!
# A183496: Half the number of nX3 0..2 arrays with no element equal to the sum mod 3 of its horizontal and vertical neighbors.

The programs for A183496, there is no canonical definition to state claims against.
-/

/-! ## A183496.P5890056426087042739

`A183501(∑[n+2]+4)`
-/

namespace A183496.P5890056426087042739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183501 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183496.P5890056426087042739

/-!
# A183497: Half the number of nX4 0..2 arrays with no element equal to the sum mod 3 of its horizontal and vertical neighbors.

The programs for A183497, there is no canonical definition to state claims against.
-/

/-! ## A183497.P8136543127351293493

`A183501(A374004(n+1))`
-/

namespace A183497.P8136543127351293493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183501 (A374004 (n + 1)).toNat

end

end A183497.P8136543127351293493

/-! ## A183497.P16253597335870433943

`A183501(A141214(n+1))`
-/

namespace A183497.P16253597335870433943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183501 (A141214 (n + 1)).toNat

end

end A183497.P16253597335870433943

/-!
# A183498: Half the number of nX5 0..2 arrays with no element equal to the sum mod 3 of its horizontal and vertical neighbors.

The programs for A183498, there is no canonical definition to state claims against.
-/

/-! ## A183498.P13236272330688511499

`A183501(∑[n+4]+11)`
-/

namespace A183498.P13236272330688511499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183501 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A183498.P13236272330688511499

/-!
# A183499: Half the number of nX7 0..2 arrays with no element equal to the sum mod 3 of its horizontal and vertical neighbors.

The programs for A183499, there is no canonical definition to state claims against.
-/

/-! ## A183499.P9149996723211958558

`A183501(A374008(n+1))`
-/

namespace A183499.P9149996723211958558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183501 (A374008 (n + 1)).toNat

end

end A183499.P9149996723211958558

