import SequenceMachineLib.Basic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C007
import Seq.B000.C010
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C021
import Seq.B000.C050
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C013
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C006
import Seq.B002.C008
import Seq.B004.C002
import Seq.B004.C003
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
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
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024

/-!
# A403107: Number of length n words over the alphabet [3] such that any prefix satisfies c(1) >= c(2), c(2) >= c(3), and c(1) != c(3), where c(i) is the number of occurrences of the letter i.

The programs for A403107, there is no canonical definition to state claims against.
-/

/-! ## A403107.P13673524040722205795

`A106432(A076883(n+1))`
-/

namespace A403107.P13673524040722205795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106432 (A076883 (n + 1)).toNat

end

end A403107.P13673524040722205795

/-!
# A403111: Numbers that are area - hypotenuse of a primitive Pythagorean triple.

The programs for A403111, there is no canonical definition to state claims against.
-/

/-! ## A403111.P15755012491698975725

`A123340(A070020(n+2))`
-/

namespace A403111.P15755012491698975725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123340 (A070020 (n + 2)).toNat

end

end A403111.P15755012491698975725

/-!
# A403112: Least positive integer m that has exactly n two-digit Brazilian representations of the form aa_b, with 1 < a < b < m-1.

The programs for A403112, there is no canonical definition to state claims against.
-/

/-! ## A403112.P10883170084393899449

`fo[A402680(n+1)]+1`
-/

namespace A403112.P10883170084393899449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402680 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A403112.P10883170084393899449

/-!
# A403113: a(n) is the number of permutations (x_1,x_2,...,x_{2n}) of the set {1,2,...,2n}, n > 0 such that |x_i - x_{i+1}| = n for at least one i in {1,2,...,2n-1}. Such a sequence is said to have property P.

The programs for A403113, the canonical program `A403113.P13912785628232656635` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403113 has offset 1).

The definition of A403113 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403113.P13912785628232656635

`(2*(n+1))!-∑{#}[n+1, (-1)^#*C(n+1, #)*2^#*(2*(n+1)-#)!]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403113

/-- `(2*(n+1))!-∑{#}[n+1, (-1)^#*C(n+1, #)*2^#*(2*(n+1)-#)!]` -/
def P13912785628232656635.Spec : Prop :=
  ∀ n, P13912785628232656635.a n = A403113 (n + 1)

theorem P13912785628232656635.correct : P13912785628232656635.Spec := by
  intro n
  simp only [A403113, Nat.add_sub_cancel]

end A403113

/-! ## A403113.P16330902063421417684

`(2*(n+1))!-A007060(n+1)`
-/

namespace A403113.P16330902063421417684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * (n + 1)) : ℤ) - A007060 (n + 1)

end

end A403113.P16330902063421417684

namespace A403113

/-- `(2*(n+1))!-A007060(n+1)` -/
def P16330902063421417684.Spec : Prop :=
  ∀ n, P16330902063421417684.a n = A403113 (n + 1)

end A403113

/-!
# A403121: Number of solutions to +-1 +-2 +-3 +- ... +-4*n = 0 with exactly 2*n sign changes when the signs are considered cyclically.

The programs for A403121, there is no canonical definition to state claims against.
-/

/-! ## A403121.P5463783591300951103

`A136034(A002532(n))`
-/

namespace A403121.P5463783591300951103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136034 (A002532 n).toNat

end

end A403121.P5463783591300951103

/-!
# A403124: Zero forcing number of the generalized Petersen graph P(n,3).

The programs for A403124, the canonical program `A403124.P8318252770470383854` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403124 has offset 7).

The definition of A403124 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403124.P8318252770470383854

`a(n-1)` with `a(0)=6, a(1)=6, a(2)=6, a(3)=8, a(4)=7, a(5)=7, a(6)=8`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403124

/-- `a(n-1)` -/
def P8318252770470383854.Spec : Prop :=
  ∀ n, (P8318252770470383854.a n : ℤ) = A403124 (n + 7)

theorem P8318252770470383854.correct : P8318252770470383854.Spec := by
  intro n
  simp only [A403124, Nat.add_sub_cancel]

end A403124

/-!
# A403125: a(1) = a(2) = a(3) = 1; for n >= 4, a(n) = 1 + floor(5*(a(n-a(n-1)) + a(n-a(n-2)) + a(n-a(n-3)))/12).

The programs for A403125, the canonical program `A403125.P2951566526411331954` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403125 has offset 1).

The definition of A403125 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+floor(5*(a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3)))/12)` (program `A403125.P2951566526411331954`, by `A403125.P2951566526411331954.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A403125.P2951566526411331954

`1+floor(5*(a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3)))/12)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=3, a(5)=3, a(6)=3, a(7)=4`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403125

/-- `1+floor(5*(a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3)))/12)` -/
def P2951566526411331954.Spec : Prop :=
  ∀ n, P2951566526411331954.a n = A403125 (n + 1)

theorem P2951566526411331954.correct : P2951566526411331954.Spec := by
  intro n
  simp only [A403125, Nat.add_sub_cancel]

end A403125

/-!
# A403128: Expansion of f(-x, -x^7)/Product_{k>=1} (1 + x^(2*k)), where f(a, b) is Ramanujan's general theta function.

The programs for A403128, there is no canonical definition to state claims against.
-/

/-! ## A403128.P10184953886311535638

`A229343(A056411(n+1))`
-/

namespace A403128.P10184953886311535638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229343 (A056411 (n + 1)).toNat

end

end A403128.P10184953886311535638

/-! ## A403128.P3034395114342865028

`A015140(A188381(n+2))`
-/

namespace A403128.P3034395114342865028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015140 (A188381 (n + 2)).toNat

end

end A403128.P3034395114342865028

/-! ## A403128.P9320953349427474239

`A015560(A344459(n+2))`
-/

namespace A403128.P9320953349427474239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015560 (A344459 (n + 2)).toNat

end

end A403128.P9320953349427474239

/-! ## A403128.P3615902166469524411

`A203827(A033440(n+1))`
-/

namespace A403128.P3615902166469524411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203827 (A033440 (n + 1)).toNat

end

end A403128.P3615902166469524411

/-! ## A403128.P15125537940685128854

`A306453(A315085(n+1))`
-/

namespace A403128.P15125537940685128854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306453 (A315085 (n + 1)).toNat

end

end A403128.P15125537940685128854

/-!
# A403131: Indices k such that prime(k) + 5 is a square.

The programs for A403131, there is no canonical definition to state claims against.
-/

/-! ## A403131.P912798747754587314

`A000720(A028877(n+1))`
-/

namespace A403131.P912798747754587314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A028877 (n + 1)).toNat

end

end A403131.P912798747754587314

/-!
# A403136: Number of unlabeled rooted series-parallel (N-free) n-element posets with Hasse in-degree in {1,2} off the unique minimum and Hasse out-degree at most 2.

The programs for A403136, there is no canonical definition to state claims against.
-/

/-! ## A403136.P17022439148018092173

`A062108(A392274(n))`
-/

namespace A403136.P17022439148018092173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062108 (A392274 n).toNat

end

end A403136.P17022439148018092173

/-! ## A403136.P16890898660897334863

`A023193(A052156(n))`
-/

namespace A403136.P16890898660897334863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (A052156 n).toNat

end

end A403136.P16890898660897334863

/-! ## A403136.P169833702846725585

`A403183(A048285(n))`
-/

namespace A403136.P169833702846725585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403183 (A048285 n).toNat

end

end A403136.P169833702846725585

/-!
# A403147: Number of primes of the form 24k + 19 less than 10^n.

The programs for A403147, there is no canonical definition to state claims against.
-/

/-! ## A403147.P14669343014960314001

`∩[A121984(n+1), A191849(n+1)]`
-/

namespace A403147.P14669343014960314001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121984 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191849 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403147.P14669343014960314001

/-!
# A403149: Number of primes of the form 24k + 1 less than 2^n.

The programs for A403149, there is no canonical definition to state claims against.
-/

/-! ## A403149.P17966281816079393586

`A133924(A261478(n))`
-/

namespace A403149.P17966281816079393586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133924 (A261478 n).toNat

end

end A403149.P17966281816079393586

/-!
# A403150: Number of primes of the form 24k + 5 less than 2^n.

The programs for A403150, there is no canonical definition to state claims against.
-/

/-! ## A403150.P7203774446739093678

`A085141(A373353(n))`
-/

namespace A403150.P7203774446739093678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085141 (A373353 n).toNat

end

end A403150.P7203774446739093678

/-! ## A403150.P16601639422330961448

`A084359(A148124(n))`
-/

namespace A403150.P16601639422330961448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084359 (A148124 n).toNat

end

end A403150.P16601639422330961448

/-! ## A403150.P5050878797342679468

`A391618(A148121(n))`
-/

namespace A403150.P5050878797342679468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391618 (A148121 n).toNat

end

end A403150.P5050878797342679468

/-! ## A403150.P5055462191650223166

`A327036(A025049(n+1))`
-/

namespace A403150.P5055462191650223166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327036 (A025049 (n + 1)).toNat

end

end A403150.P5055462191650223166

/-!
# A403152: Number of primes of the form 24k + 11 less than 2^n.

The programs for A403152, there is no canonical definition to state claims against.
-/

/-! ## A403152.P9923706177625253811

`A071804(A153955(n))`
-/

namespace A403152.P9923706177625253811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071804 (A153955 n).toNat

end

end A403152.P9923706177625253811

/-! ## A403152.P13864125537657483738

`A213202(A229066(n+1))`
-/

namespace A403152.P13864125537657483738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213202 (A229066 (n + 1)).toNat

end

end A403152.P13864125537657483738

/-!
# A403153: Number of primes of the form 24k + 13 less than 2^n.

The programs for A403153, there is no canonical definition to state claims against.
-/

/-! ## A403153.P4255659228494281793

`A367193(A361223(n+1))`
-/

namespace A403153.P4255659228494281793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367193 (A361223 (n + 1)).toNat

end

end A403153.P4255659228494281793

/-!
# A403164: Number of permutations of [n] that avoid the pattern 123 and have all cycles increasing.

The programs for A403164, there is no canonical definition to state claims against.
-/

/-! ## A403164.P9176776800387397582

`A067086(A128720(n))`
-/

namespace A403164.P9176776800387397582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067086 (A128720 n).toNat

end

end A403164.P9176776800387397582

/-! ## A403164.P13668344311641408764

`A184967(A043328(n))`
-/

namespace A403164.P13668344311641408764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184967 (A043328 n).toNat

end

end A403164.P13668344311641408764

/-! ## A403164.P2821319872281209366

`A100795(A149210(n))`
-/

namespace A403164.P2821319872281209366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100795 (A149210 n).toNat

end

end A403164.P2821319872281209366

/-! ## A403164.P8923675744127035370

`A194323(A084781(n))`
-/

namespace A403164.P8923675744127035370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194323 (A084781 n).toNat

end

end A403164.P8923675744127035370

/-! ## A403164.P7817160441240869352

`A400220(A099098(n))`
-/

namespace A403164.P7817160441240869352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400220 (A099098 n).toNat

end

end A403164.P7817160441240869352

/-!
# A403173: Maximum number of consecutive composite integers in the n-th prime gap whose product is prime-complete, or 0 if no such product exists.

The programs for A403173, there is no canonical definition to state claims against.
-/

/-! ## A403173.P1922225083387141069

`A268387(A353244(n+1))`
-/

namespace A403173.P1922225083387141069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268387 (A353244 (n + 1)).toNat

end

end A403173.P1922225083387141069

/-!
# A403176: Number of partitions of n in which the sum of the parts occurring exactly once equals the number of parts occurring more than once (counted with multiplicity).

The programs for A403176, there is no canonical definition to state claims against.
-/

/-! ## A403176.P11552691552312175878

`A178692(A401562(n))`
-/

namespace A403176.P11552691552312175878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178692 (A401562 n).toNat

end

end A403176.P11552691552312175878

/-! ## A403176.P12625789931824627029

`A211225(A277933(n+1))`
-/

namespace A403176.P12625789931824627029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211225 (A277933 (n + 1)).toNat

end

end A403176.P12625789931824627029

/-!
# A403177: Number of permutations of [n] in which every cycle has an equal number of cyclic ascents and cyclic descents.

The programs for A403177, there is no canonical definition to state claims against.
-/

/-! ## A403177.P13887040592081158785

`A325132(A153263(n))`
-/

namespace A403177.P13887040592081158785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325132 (A153263 n).toNat

end

end A403177.P13887040592081158785

/-! ## A403177.P2819344538222299542

`A088044(A018156(n+1))`
-/

namespace A403177.P2819344538222299542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088044 (A018156 (n + 1)).toNat

end

end A403177.P2819344538222299542

/-!
# A403179: Number of permutations of [n] in which the smallest and largest elements of every cycle are at maximal cyclic distance from each other.

The programs for A403179, there is no canonical definition to state claims against.
-/

/-! ## A403179.P8794339183123441809

`A049317(A112806(n+1))`
-/

namespace A403179.P8794339183123441809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049317 (A112806 (n + 1)).toNat

end

end A403179.P8794339183123441809

/-!
# A403180: Number of partitions of [n] into alternating lists of length 1 or even length.

The programs for A403180, there is no canonical definition to state claims against.
-/

/-! ## A403180.P3461033929515422472

`A256935(a(n-1)+1)` with `a(0)=1, a(1)=1`
-/

namespace A403180.P3461033929515422472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A256935 (a (n - 1) + 1).toNat

end

end A403180.P3461033929515422472

/-! ## A403180.P1280058948410863513

`A081522(A148186(n))`
-/

namespace A403180.P1280058948410863513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081522 (A148186 n).toNat

end

end A403180.P1280058948410863513

/-!
# A403184: Least prime factor of (5^n - 2^n)/3.

The programs for A403184, the canonical program `A403184.P14287592739045839085` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403184 has offset 2).

The definition of A403184 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403184.P14287592739045839085

`A020639(A016127(n+1))`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A403184

/-- `A020639(A016127(n+1))` -/
def P14287592739045839085.Spec : Prop :=
  ∀ n, P14287592739045839085.a n = A403184 (n + 2)

theorem P14287592739045839085.correct : P14287592739045839085.Spec := by
  intro n
  simp only [A403184, Nat.add_sub_cancel]

end A403184

/-!
# A403185: Greatest prime factor of (5^n - 2^n)/3.

The programs for A403185, the canonical program `A403185.P9162186632471280871` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403185 has offset 2).

The definition of A403185 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403185.P9162186632471280871

`A006530(A016127(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A403185

/-- `A006530(A016127(n+1))` -/
def P9162186632471280871.Spec : Prop :=
  ∀ n, P9162186632471280871.a n = A403185 (n + 2)

theorem P9162186632471280871.correct : P9162186632471280871.Spec := by
  intro n
  simp only [A403185, Nat.add_sub_cancel]

end A403185

/-! ## A403185.P5231224794029609079

`A109291(A082743(n+1))`
-/

namespace A403185.P5231224794029609079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109291 (A082743 (n + 1)).toNat

end

end A403185.P5231224794029609079

namespace A403185

/-- `A109291(A082743(n+1))` -/
def P5231224794029609079.Spec : Prop :=
  ∀ n, P5231224794029609079.a n = A403185 (n + 2)

end A403185

/-!
# A403187: Numbers k such that (5^k - 3^k)/2 is squarefree.

The programs for A403187, the canonical program `A403187.P12463010895233790164` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403187 has offset 1).

The definition of A403187 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 135 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403187.P12463010895233790164

`filter[2*n+1, A069226(#)]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A403187

/-- `filter[2*n+1, A069226(#)]` -/
def P12463010895233790164.Spec : Prop :=
  ∀ n, (P12463010895233790164.a n : ℤ) = A403187 (n + 1)

theorem P12463010895233790164.correct : P12463010895233790164.Spec := by
  intro n
  simp only [A403187, Nat.add_sub_cancel]

end A403187

/-! ## A403187.P16769294664324595225

`filter[2*n+1, A087968(#)]`
-/

namespace A403187.P16769294664324595225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087968 (f1 j) = 1) n)

end

end A403187.P16769294664324595225

namespace A403187

/-- `filter[2*n+1, A087968(#)]` -/
def P16769294664324595225.Spec : Prop :=
  ∀ n, (P16769294664324595225.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P5252048990850346790

`∩[2*n+1, A049095(n+1)]`
-/

namespace A403187.P5252048990850346790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049095 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403187.P5252048990850346790

namespace A403187

/-- `∩[2*n+1, A049095(n+1)]` -/
def P5252048990850346790.Spec : Prop :=
  ∀ n, (P5252048990850346790.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P5298345286529375438

`eq[A000035(n), A069226(n)]`
-/

namespace A403187.P5298345286529375438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P5298345286529375438

namespace A403187

/-- `eq[A000035(n), A069226(n)]` -/
def P5298345286529375438.Spec : Prop :=
  ∀ n, (P5298345286529375438.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P13637644243524793529

`eq[A007877(n), A069226(n)]`
-/

namespace A403187.P13637644243524793529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007877 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P13637644243524793529

namespace A403187

/-- `eq[A007877(n), A069226(n)]` -/
def P13637644243524793529.Spec : Prop :=
  ∀ n, (P13637644243524793529.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P2466269695129805165

`eq[A010123(n), A069226(n)]`
-/

namespace A403187.P2466269695129805165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010123 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P2466269695129805165

namespace A403187

/-- `eq[A010123(n), A069226(n)]` -/
def P2466269695129805165.Spec : Prop :=
  ∀ n, (P2466269695129805165.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P4814543863783308535

`eq[A010126(n), A069226(n)]`
-/

namespace A403187.P4814543863783308535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010126 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P4814543863783308535

namespace A403187

/-- `eq[A010126(n), A069226(n)]` -/
def P4814543863783308535.Spec : Prop :=
  ∀ n, (P4814543863783308535.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P1942497867302939769

`eq[A010127(n), A069226(n)]`
-/

namespace A403187.P1942497867302939769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010127 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P1942497867302939769

namespace A403187

/-- `eq[A010127(n), A069226(n)]` -/
def P1942497867302939769.Spec : Prop :=
  ∀ n, (P1942497867302939769.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P15034667284373276765

`eq[A010131(n), A069226(n)]`
-/

namespace A403187.P15034667284373276765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010131 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P15034667284373276765

namespace A403187

/-- `eq[A010131(n), A069226(n)]` -/
def P15034667284373276765.Spec : Prop :=
  ∀ n, (P15034667284373276765.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P926199257980883556

`eq[A010132(n), A069226(n)]`
-/

namespace A403187.P926199257980883556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010132 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P926199257980883556

namespace A403187

/-- `eq[A010132(n), A069226(n)]` -/
def P926199257980883556.Spec : Prop :=
  ∀ n, (P926199257980883556.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P6693779641407336240

`eq[A010135(n), A069226(n)]`
-/

namespace A403187.P6693779641407336240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010135 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P6693779641407336240

namespace A403187

/-- `eq[A010135(n), A069226(n)]` -/
def P6693779641407336240.Spec : Prop :=
  ∀ n, (P6693779641407336240.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P17169845895712581730

`eq[A010144(n), A069226(n)]`
-/

namespace A403187.P17169845895712581730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010144 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P17169845895712581730

namespace A403187

/-- `eq[A010144(n), A069226(n)]` -/
def P17169845895712581730.Spec : Prop :=
  ∀ n, (P17169845895712581730.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P17732710390721309916

`eq[A010146(n), A069226(n)]`
-/

namespace A403187.P17732710390721309916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010146 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P17732710390721309916

namespace A403187

/-- `eq[A010146(n), A069226(n)]` -/
def P17732710390721309916.Spec : Prop :=
  ∀ n, (P17732710390721309916.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P17637711536168388986

`eq[A010155(n), A069226(n)]`
-/

namespace A403187.P17637711536168388986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010155 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P17637711536168388986

namespace A403187

/-- `eq[A010155(n), A069226(n)]` -/
def P17637711536168388986.Spec : Prop :=
  ∀ n, (P17637711536168388986.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P5722773591995230258

`eq[A010156(n), A069226(n)]`
-/

namespace A403187.P5722773591995230258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010156 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P5722773591995230258

namespace A403187

/-- `eq[A010156(n), A069226(n)]` -/
def P5722773591995230258.Spec : Prop :=
  ∀ n, (P5722773591995230258.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P4618738669633669555

`eq[A010157(n), A069226(n)]`
-/

namespace A403187.P4618738669633669555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010157 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P4618738669633669555

namespace A403187

/-- `eq[A010157(n), A069226(n)]` -/
def P4618738669633669555.Spec : Prop :=
  ∀ n, (P4618738669633669555.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P18011545278309400332

`eq[A010166(n), A069226(n)]`
-/

namespace A403187.P18011545278309400332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010166 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P18011545278309400332

namespace A403187

/-- `eq[A010166(n), A069226(n)]` -/
def P18011545278309400332.Spec : Prop :=
  ∀ n, (P18011545278309400332.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P39936246526037175

`eq[A010167(n), A069226(n)]`
-/

namespace A403187.P39936246526037175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010167 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P39936246526037175

namespace A403187

/-- `eq[A010167(n), A069226(n)]` -/
def P39936246526037175.Spec : Prop :=
  ∀ n, (P39936246526037175.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P15915209123234330151

`eq[A010169(n), A069226(n)]`
-/

namespace A403187.P15915209123234330151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010169 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P15915209123234330151

namespace A403187

/-- `eq[A010169(n), A069226(n)]` -/
def P15915209123234330151.Spec : Prop :=
  ∀ n, (P15915209123234330151.a n : ℤ) = A403187 (n + 1)

end A403187

/-! ## A403187.P6050853912642944271

`eq[A010170(n), A069226(n)]`
-/

namespace A403187.P6050853912642944271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010170 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403187.P6050853912642944271

namespace A403187

/-- `eq[A010170(n), A069226(n)]` -/
def P6050853912642944271.Spec : Prop :=
  ∀ n, (P6050853912642944271.a n : ℤ) = A403187 (n + 1)

end A403187

/-!
# A403189: Greatest prime factor of (5^n - 3^n)/2.

The programs for A403189, the canonical program `A403189.P5352511277199585069` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403189 has offset 2).

The definition of A403189 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403189.P5352511277199585069

`A006530(A005059(n+2))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A403189

/-- `A006530(A005059(n+2))` -/
def P5352511277199585069.Spec : Prop :=
  ∀ n, P5352511277199585069.a n = A403189 (n + 2)

theorem P5352511277199585069.correct : P5352511277199585069.Spec := by
  intro n
  simp only [A403189, Nat.add_sub_cancel]

end A403189

/-!
# A403191: Numbers of the form 2^m * (2^(m_1)-1) * ... * (2^(m_k)-1) with m >= 0, k >= 0 and all m_i >= 2; equivalently, numbers k such that some topological space has exactly k dense subsets.

The programs for A403191, there is no canonical definition to state claims against.
-/

/-! ## A403191.P4004707387022537382

`∪[A097273(n+1), A219174(n+1)]`
-/

namespace A403191.P4004707387022537382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219174 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A403191.P4004707387022537382

/-!
# A403195: Number of nonisomorphic disconnected simple graphs G such that G is word-representable by a word of length n.

The programs for A403195, there is no canonical definition to state claims against.
-/

/-! ## A403195.P14029077759048555014

`A307707(A148973(n))`
-/

namespace A403195.P14029077759048555014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307707 (A148973 n).toNat

end

end A403195.P14029077759048555014

/-! ## A403195.P699809375041271843

`A240708(A396473(n))`
-/

namespace A403195.P699809375041271843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240708 (A396473 n).toNat

end

end A403195.P699809375041271843

/-! ## A403195.P3342803635967316977

`A343779(A265581(n+1))`
-/

namespace A403195.P3342803635967316977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343779 (A265581 (n + 1)).toNat

end

end A403195.P3342803635967316977

/-! ## A403195.P5190829149110126419

`A357758(A291896(n+1))`
-/

namespace A403195.P5190829149110126419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357758 (A291896 (n + 1)).toNat

end

end A403195.P5190829149110126419

/-!
# A403196: Number of nonisomorphic disconnected simple graphs G such that G is word-representable by a word of length n with no two adjacent letters equal.

The programs for A403196, there is no canonical definition to state claims against.
-/

/-! ## A403196.P6768986064177258266

`A035063(A023426(n))`
-/

namespace A403196.P6768986064177258266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035063 (A023426 n).toNat

end

end A403196.P6768986064177258266

/-! ## A403196.P9517914710876574608

`A010423(A157134(n))`
-/

namespace A403196.P9517914710876574608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010423 (A157134 n).toNat

end

end A403196.P9517914710876574608

/-! ## A403196.P6313461803470024742

`A097087(A103295(n))`
-/

namespace A403196.P6313461803470024742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097087 (A103295 n).toNat

end

end A403196.P6313461803470024742

/-! ## A403196.P2264663470626745907

`A105022(A098576(n))`
-/

namespace A403196.P2264663470626745907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105022 (A098576 n).toNat

end

end A403196.P2264663470626745907

/-! ## A403196.P15798697466121132718

`A121902(A097138(n))`
-/

namespace A403196.P15798697466121132718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121902 (A097138 n).toNat

end

end A403196.P15798697466121132718

