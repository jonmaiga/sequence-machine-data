import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C006
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C013
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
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
import Seq.Opaque.C012
import Seq.Opaque.C013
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
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A400404: Number of free polymarquises with n cells.

The programs for A400404, there is no canonical definition to state claims against.
-/

/-! ## A400404.P7667138465333919987

`A106371(A367100(n))`
-/

namespace A400404.P7667138465333919987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106371 (A367100 n).toNat

end

end A400404.P7667138465333919987

/-!
# A400406: Number of ways of tiling a strip of length n with squares (length 1) and dominos (length 2) such that the number of dominos used is prime.

The programs for A400406, there is no canonical definition to state claims against.
-/

/-! ## A400406.P6306106345244964725

`∑{p}[n!, C(n-#, #)]`
-/

namespace A400406.P6306106345244964725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.choose ((n : ℤ) - (p : ℤ)).toNat p

end

end A400406.P6306106345244964725

/-! ## A400406.P12131151083265158478

`∑[A250002(∑[n+3])]`
-/

namespace A400406.P12131151083265158478
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250002 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400406.P12131151083265158478

/-! ## A400406.P435628227060354845

`A180613(A004149(n))`
-/

namespace A400406.P435628227060354845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180613 (A004149 n).toNat

end

end A400406.P435628227060354845

/-! ## A400406.P3603082644820401570

`A064817(A060168(n+1))`
-/

namespace A400406.P3603082644820401570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064817 (A060168 (n + 1)).toNat

end

end A400406.P3603082644820401570

/-!
# A400411: Number of deals of n cards numbered 1 to n between two players for which the card game War never ends.

The programs for A400411, there is no canonical definition to state claims against.
-/

/-! ## A400411.P15078626505088773638

`A143714(A047112(n+1))`
-/

namespace A400411.P15078626505088773638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143714 (A047112 (n + 1)).toNat

end

end A400411.P15078626505088773638

/-! ## A400411.P2277009066419408798

`A155603(n)%A005451(A000670(n))`
-/

namespace A400411.P2277009066419408798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A155603 n) (A005451 (A000670 n).toNat)

end

end A400411.P2277009066419408798

/-! ## A400411.P8980459869607497707

`A319341(A214159(n)+A100787(n+1))`
-/

namespace A400411.P8980459869607497707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319341 (A214159 n + A100787 (n + 1)).toNat

end

end A400411.P8980459869607497707

/-!
# A400412: Triangle read by rows: T(n, k) = v is the smallest number which has n odd divisors and whose symmetric representation of sigma, SRS(v), consists of k parts, or 0 if no such number exists, 1 <= k <= n.

The programs for A400412, there is no canonical definition to state claims against.
-/

/-! ## A400412.P996336871551715652

`row(∑{#}[A384704(n+1), #])`
-/

namespace A400412.P996336871551715652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384704 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∑ k ∈ Finset.range (f1 n + 1).toNat, k)

end

end A400412.P996336871551715652

/-! ## A400412.P15285810664591686491

`A384667(A153699(n+4))*A384704(n+1)`
-/

namespace A400412.P15285810664591686491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384667 (A153699 (n + 4)).toNat * A384704 (n + 1)

end

end A400412.P15285810664591686491

/-!
# A400413: a(n) = Sum_{k=1..n} (2^A007814(floor(n/k)) - 1).

The programs for A400413, the canonical program `A400413.P13849645286402086857` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400413 has offset 1).

The definition of A400413 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400413.P13849645286402086857

`∑{#}[n, 2^A007814(floor((n+1)/(#+1)))-1]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A400413

/-- `∑{#}[n, 2^A007814(floor((n+1)/(#+1)))-1]` -/
def P13849645286402086857.Spec : Prop :=
  ∀ n, P13849645286402086857.a n = (A400413 (n + 1) : ℚ)

end A400413

/-!
# A400415: a(n) = (2*n-sigma(n))/gcd(tau(n), 2*n-sigma(n)), tau = A000005, sigma = A000203.

The programs for A400415, the canonical program `A400415.P10373400726085747654` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400415 has offset 1).

The definition of A400415 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400415.P10373400726085747654

`(2*(n+1)-A000203(n+1))/gcd(A000005(n+1), 2*(n+1)-A000203(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A400415

/-- `(2*(n+1)-A000203(n+1))/gcd(A000005(n+1), 2*(n+1)-A000203(n+1))` -/
def P10373400726085747654.Spec : Prop :=
  ∀ n, P10373400726085747654.a n = (A400415 (n + 1) : ℚ)

end A400415

/-!
# A400418: a(n) = Sum_{k=1..n} A007947(floor(n/k)).

The programs for A400418, the canonical program `A400418.P16782049149117832626` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400418 has offset 1).

The definition of A400418 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, A007947(floor((n+1)/(#+1)))]` (program `A400418.P16782049149117832626`, by `A400418.P16782049149117832626.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A400418.P16782049149117832626

`∑{#}[n, A007947(floor((n+1)/(#+1)))]`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A400418

/-- `∑{#}[n, A007947(floor((n+1)/(#+1)))]` -/
def P16782049149117832626.Spec : Prop :=
  ∀ n, P16782049149117832626.a n = A400418 (n + 1)

theorem P16782049149117832626.correct : P16782049149117832626.Spec := by
  intro n
  simp only [A400418, Nat.add_sub_cancel]

end A400418

/-!
# A400419: Number of endofunctions on [n] whose connected components have the same size.

The programs for A400419, there is no canonical definition to state claims against.
-/

/-! ## A400419.P3788097813702600829

`A397953(n²-(n-2))`
-/

namespace A400419.P3788097813702600829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397953 ((n ^ 2 : ℤ) - ((n : ℤ) - 2)).toNat

end

end A400419.P3788097813702600829

/-!
# A400421: Triangle T(n,k) read by rows: number of permutations of [n] in which every occurring cycle length has multiplicity k, n >= 0, 0 <= k <= n.

The programs for A400421, there is no canonical definition to state claims against.
-/

/-! ## A400421.P7527426046571728038

`A106451(A277031(n))`
-/

namespace A400421.P7527426046571728038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106451 (A277031 n).toNat

end

end A400421.P7527426046571728038

/-! ## A400421.P4693035968040369960

`A058176(A327244(n+1))`
-/

namespace A400421.P4693035968040369960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058176 (A327244 (n + 1)).toNat

end

end A400421.P4693035968040369960

/-!
# A400423: a(n) is the least positive integer that can be expressed as +- 1^2 +- 2^2 +- 3^2 +- ... +- n^2 in exactly n ways, or -1 if no such integer exists.

The programs for A400423, there is no canonical definition to state claims against.
-/

/-! ## A400423.P8437751943797920976

`A368735(A045417(n+1))`
-/

namespace A400423.P8437751943797920976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368735 (A045417 (n + 1)).toNat

end

end A400423.P8437751943797920976

/-!
# A400425: Number of permutations of [n] whose distinct cycle lengths have equal multiplicities.

The programs for A400425, there is no canonical definition to state claims against.
-/

/-! ## A400425.P13836947660027047297

`∑{#}[n, A400421(C(n+1, 2)+#)]`
-/

namespace A400425.P13836947660027047297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A400421 (Nat.choose (n + 1) 2 + k)

end

end A400425.P13836947660027047297

/-!
# A400427: 3rd least distinct prime factor of numbers with 3 or more distinct prime factors.

The programs for A400427, the canonical program `A400427.P4217021055050402070` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400427 has offset 1).

The definition of A400427 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4622 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A400427.P4217021055050402070

`A119288(A028234(A000977(n+1)))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A400427

/-- `A119288(A028234(A000977(n+1)))` -/
def P4217021055050402070.Spec : Prop :=
  ∀ n, P4217021055050402070.a n = A400427 (n + 1)

theorem P4217021055050402070.correct : P4217021055050402070.Spec := by
  intro n
  simp only [A400427, Nat.add_sub_cancel]

end A400427

/-! ## A400427.P18062359967240012789

`A006530(A003586(n+1)*A033992(n+1))`
-/

namespace A400427.P18062359967240012789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A003586 (n + 1) * A033992 (n + 1)).toNat

end

end A400427.P18062359967240012789

namespace A400427

/-- `A006530(A003586(n+1)*A033992(n+1))` -/
def P18062359967240012789.Spec : Prop :=
  ∀ n, P18062359967240012789.a n = A400427 (n + 1)

end A400427

/-! ## A400427.P16917994391832926974

`A085392(lcm(A010048(n), A033992(n+1)))`
-/

namespace A400427.P16917994391832926974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085392 (Int.lcm (A010048 n) (A033992 (n + 1)))

end

end A400427.P16917994391832926974

namespace A400427

/-- `A085392(lcm(A010048(n), A033992(n+1)))` -/
def P16917994391832926974.Spec : Prop :=
  ∀ n, P16917994391832926974.a n = A400427 (n + 1)

end A400427

/-!
# A400428: Number of set partitions of [n] such that all distinct block sizes have the same multiplicity.

The programs for A400428, there is no canonical definition to state claims against.
-/

/-! ## A400428.P14077406937557633053

`∑{#}[n, A398142(C(n+1, 2)+#)]`
-/

namespace A400428.P14077406937557633053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A398142 (Nat.choose (n + 1) 2 + k)

end

end A400428.P14077406937557633053

/-! ## A400428.P105217329543985041

`A222730(A000699(n))+A006882(n)`
-/

namespace A400428.P105217329543985041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222730 (A000699 n).toNat + A006882 n

end

end A400428.P105217329543985041

/-! ## A400428.P4288229033002884952

`A061395(A029497(n+1)*A102127(n))`
-/

namespace A400428.P4288229033002884952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A029497 (n + 1) * A102127 n).toNat

end

end A400428.P4288229033002884952

/-!
# A400430: a(n) = max_{1 <= k < n} (k + omega(k)) - n, where omega(k) is the number of distinct prime divisors of k.

The programs for A400430, there is no canonical definition to state claims against.
-/

/-! ## A400430.P10765395654043496884

`A001221(n+1)-A071040(A319149(2*n+3))`
-/

namespace A400430.P10765395654043496884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) - A071040 (A319149 (2 * n + 3)).toNat

end

end A400430.P10765395654043496884

/-! ## A400430.P12507722789456913220

`∑{p}[n+1, ceil(1/#)]-A079979(A185255(n))`
-/

namespace A400430.P12507722789456913220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (p : ℚ)⌉ - A079979 (A185255 n).toNat

end

end A400430.P12507722789456913220

/-! ## A400430.P8461573705759685942

`A001221(n+1)-A001221(A172290(n+1))`
-/

namespace A400430.P8461573705759685942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) - A001221 (A172290 (n + 1)).toNat

end

end A400430.P8461573705759685942

/-! ## A400430.P14007568407891170409

`A001221(n+1)-A143731(A096366(n+1))`
-/

namespace A400430.P14007568407891170409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) - A143731 (A096366 (n + 1)).toNat

end

end A400430.P14007568407891170409

/-! ## A400430.P4890164913939332770

`A001221(n+1)-A392858(A060735(n+1))`
-/

namespace A400430.P4890164913939332770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) - A392858 (A060735 (n + 1)).toNat

end

end A400430.P4890164913939332770

/-!
# A400431: G.f. A(x) satisfies A(x) = 1 + 2*x*A(2*x)^(1/2).

The programs for A400431, there is no canonical definition to state claims against.
-/

/-! ## A400431.P483493946775560641

`A064527(A110181(n))`
-/

namespace A400431.P483493946775560641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064527 (A110181 n).toNat

end

end A400431.P483493946775560641

/-! ## A400431.P14752963707902488557

`A096865(∑[A167018(n)])`
-/

namespace A400431.P14752963707902488557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167018 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096865 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A400431.P14752963707902488557

/-!
# A400432: G.f. A(x) satisfies A(x) = 1 + 3*x*A(3*x)^(1/3).

The programs for A400432, there is no canonical definition to state claims against.
-/

/-! ## A400432.P14847413268171631414

`∑[A332577(∑[A335457(n)])]`
-/

namespace A400432.P14847413268171631414
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335457 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332577 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400432.P14847413268171631414

/-!
# A400433: Numbers k of the form rad(k) * lpf(k)^m, m > 1, where rad = A007947 and lpf(k) is the least prime factor of k.

The programs for A400433, the canonical program `A400433.P121471542447752140` is in `Seq.B008.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400433 has offset 1).

The definition of A400433 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8255 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A400433.P11032041278397441946

`filter[A371601(n+1), A359466(#)]`
-/

namespace A400433.P11032041278397441946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A400433.P11032041278397441946

namespace A400433

/-- `filter[A371601(n+1), A359466(#)]` -/
def P11032041278397441946.Spec : Prop :=
  ∀ n, P11032041278397441946.a n = A400433 (n + 1)

end A400433

/-! ## A400433.P7609558935938336032

`filter[A283050(n+1), A359466(#)]`
-/

namespace A400433.P7609558935938336032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283050 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A400433.P7609558935938336032

namespace A400433

/-- `filter[A283050(n+1), A359466(#)]` -/
def P7609558935938336032.Spec : Prop :=
  ∀ n, P7609558935938336032.a n = A400433 (n + 1)

end A400433

/-! ## A400433.P121471542447752140

`filter[A190641(n+1), A319710(#)]`

The canonical program, it is in `Seq.B008.C001`.
-/

namespace A400433

/-- `filter[A190641(n+1), A319710(#)]` -/
def P121471542447752140.Spec : Prop :=
  ∀ n, P121471542447752140.a n = A400433 (n + 1)

theorem P121471542447752140.correct : P121471542447752140.Spec := by
  intro n
  simp only [A400433, Nat.add_sub_cancel]

end A400433

/-! ## A400433.P10510184411523978412

`∩[A190641(n+1), A283050(n+1)]`
-/

namespace A400433.P10510184411523978412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400433.P10510184411523978412

namespace A400433

/-- `∩[A190641(n+1), A283050(n+1)]` -/
def P10510184411523978412.Spec : Prop :=
  ∀ n, (P10510184411523978412.a n : ℤ) = A400433 (n + 1)

end A400433

/-! ## A400433.P6487557471803496813

`∩[A190641(n+1), A371601(n+1)]`
-/

namespace A400433.P6487557471803496813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371601 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400433.P6487557471803496813

namespace A400433

/-- `∩[A190641(n+1), A371601(n+1)]` -/
def P6487557471803496813.Spec : Prop :=
  ∀ n, (P6487557471803496813.a n : ℤ) = A400433 (n + 1)

end A400433

/-! ## A400433.P9062402617752796219

`filter[A364160(n+1), A359466(#)]`
-/

namespace A400433.P9062402617752796219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364160 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A400433.P9062402617752796219

namespace A400433

/-- `filter[A364160(n+1), A359466(#)]` -/
def P9062402617752796219.Spec : Prop :=
  ∀ n, P9062402617752796219.a n = A400433 (n + 1)

end A400433

/-! ## A400433.P2243242513902902808

`∩[A190641(n+1), A364160(n+1)]`
-/

namespace A400433.P2243242513902902808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364160 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400433.P2243242513902902808

namespace A400433

/-- `∩[A190641(n+1), A364160(n+1)]` -/
def P2243242513902902808.Spec : Prop :=
  ∀ n, (P2243242513902902808.a n : ℤ) = A400433 (n + 1)

end A400433

/-! ## A400433.P14847061665739088500

`filter[A375396(n+1), A319710(#)]`
-/

namespace A400433.P14847061665739088500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319710 (f1 j).toNat = 1) n)

end

end A400433.P14847061665739088500

namespace A400433

/-- `filter[A375396(n+1), A319710(#)]` -/
def P14847061665739088500.Spec : Prop :=
  ∀ n, P14847061665739088500.a n = A400433 (n + 1)

end A400433

/-! ## A400433.P13005897361149308948

`filter[A375396(n+1), A359466(#)]`
-/

namespace A400433.P13005897361149308948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A400433.P13005897361149308948

namespace A400433

/-- `filter[A375396(n+1), A359466(#)]` -/
def P13005897361149308948.Spec : Prop :=
  ∀ n, P13005897361149308948.a n = A400433 (n + 1)

end A400433

/-! ## A400433.P10408641918660908758

`filter[A375396(n+1), A359467(#)]`
-/

namespace A400433.P10408641918660908758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359467 (f1 j).toNat = 1) n)

end

end A400433.P10408641918660908758

namespace A400433

/-- `filter[A375396(n+1), A359467(#)]` -/
def P10408641918660908758.Spec : Prop :=
  ∀ n, P10408641918660908758.a n = A400433 (n + 1)

end A400433

/-! ## A400433.P13829717861786684685

`filter[A375396(n+1), A359469(#)]`
-/

namespace A400433.P13829717861786684685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375396 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359469 (f1 j).toNat = 1) n)

end

end A400433.P13829717861786684685

namespace A400433

/-- `filter[A375396(n+1), A359469(#)]` -/
def P13829717861786684685.Spec : Prop :=
  ∀ n, P13829717861786684685.a n = A400433 (n + 1)

end A400433

/-! ## A400433.P1184485878841553941

`filter[A375396(n+2), A087049(#)]`
-/

namespace A400433.P1184485878841553941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375396 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A400433.P1184485878841553941

namespace A400433

/-- `filter[A375396(n+2), A087049(#)]` -/
def P1184485878841553941.Spec : Prop :=
  ∀ n, P1184485878841553941.a n = A400433 (n + 1)

end A400433

/-! ## A400433.P2157348455777546019

`∩[A013929(n+1), A375396(n+1)]`
-/

namespace A400433.P2157348455777546019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400433.P2157348455777546019

namespace A400433

/-- `∩[A013929(n+1), A375396(n+1)]` -/
def P2157348455777546019.Spec : Prop :=
  ∀ n, (P2157348455777546019.a n : ℤ) = A400433 (n + 1)

end A400433

/-! ## A400433.P8848450428118664592

`∩[A190641(n+1), A375396(n+1)]`
-/

namespace A400433.P8848450428118664592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400433.P8848450428118664592

namespace A400433

/-- `∩[A190641(n+1), A375396(n+1)]` -/
def P8848450428118664592.Spec : Prop :=
  ∀ n, (P8848450428118664592.a n : ℤ) = A400433 (n + 1)

end A400433

/-! ## A400433.P5093249616289987371

`∩[A283050(n+1), A375396(n+1)]`
-/

namespace A400433.P5093249616289987371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400433.P5093249616289987371

namespace A400433

/-- `∩[A283050(n+1), A375396(n+1)]` -/
def P5093249616289987371.Spec : Prop :=
  ∀ n, (P5093249616289987371.a n : ℤ) = A400433 (n + 1)

end A400433

/-! ## A400433.P5040634211497056691

`∩[A327877(n+1), A375396(n+1)]`
-/

namespace A400433.P5040634211497056691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327877 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400433.P5040634211497056691

namespace A400433

/-- `∩[A327877(n+1), A375396(n+1)]` -/
def P5040634211497056691.Spec : Prop :=
  ∀ n, (P5040634211497056691.a n : ℤ) = A400433 (n + 1)

end A400433

/-! ## A400433.P4375996806942241516

`filter[A317257(n+1), A359466(#)]`
-/

namespace A400433.P4375996806942241516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317257 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A400433.P4375996806942241516

namespace A400433

/-- `filter[A317257(n+1), A359466(#)]` -/
def P4375996806942241516.Spec : Prop :=
  ∀ n, P4375996806942241516.a n = A400433 (n + 1)

end A400433

/-! ## A400433.P2709085662145191971

`∩[A190641(n+1), A317257(n+1)]`
-/

namespace A400433.P2709085662145191971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317257 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400433.P2709085662145191971

namespace A400433

/-- `∩[A190641(n+1), A317257(n+1)]` -/
def P2709085662145191971.Spec : Prop :=
  ∀ n, (P2709085662145191971.a n : ℤ) = A400433 (n + 1)

end A400433

/-! ## A400433.P9916215823429375021

`filter[A242031(n+1), A359466(#)]`
-/

namespace A400433.P9916215823429375021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242031 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A400433.P9916215823429375021

namespace A400433

/-- `filter[A242031(n+1), A359466(#)]` -/
def P9916215823429375021.Spec : Prop :=
  ∀ n, P9916215823429375021.a n = A400433 (n + 1)

end A400433

/-! ## A400433.P1186820153460726162

`∩[A190641(n+1), A242031(n+1)]`
-/

namespace A400433.P1186820153460726162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242031 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400433.P1186820153460726162

namespace A400433

/-- `∩[A190641(n+1), A242031(n+1)]` -/
def P1186820153460726162.Spec : Prop :=
  ∀ n, (P1186820153460726162.a n : ℤ) = A400433 (n + 1)

end A400433

/-!
# A400434: Sizes of the successive clusters of the hexagonal close-packed (HCP) lattice, centered on a lattice point.

The programs for A400434, there is no canonical definition to state claims against.
-/

/-! ## A400434.P5751683613901160441

`∑[A401221(n)]`
-/

namespace A400434.P5751683613901160441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401221 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400434.P5751683613901160441

/-!
# A400435: Integers that can be expressed as the sum of 3 factorials.

The programs for A400435, the canonical program `A400435.P2332655486521523531` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400435 has offset 1).

The definition of A400435 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 286 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A400435.P2332655486521523531

`A277011(eq[4, a(and(n, n-1))+1])` with `a(0)=1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A400435

/-- `A277011(eq[4, a(and(n, n-1))+1])` -/
def P2332655486521523531.Spec : Prop :=
  ∀ n, P2332655486521523531.a n = A400435 (n + 1)

theorem P2332655486521523531.correct : P2332655486521523531.Spec := by
  intro n
  simp only [A400435, Nat.add_sub_cancel]

end A400435

/-! ## A400435.P18006758015615629825

`lt[0, A071692(n)]`
-/

namespace A400435.P18006758015615629825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071692 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A400435.P18006758015615629825

namespace A400435

/-- `lt[0, A071692(n)]` -/
def P18006758015615629825.Spec : Prop :=
  ∀ n, (P18006758015615629825.a n : ℤ) = A400435 (n + 1)

end A400435

/-! ## A400435.P10532845020501956782

`lt[1, A071691(n+1)]`
-/

namespace A400435.P10532845020501956782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071691 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A400435.P10532845020501956782

namespace A400435

/-- `lt[1, A071691(n+1)]` -/
def P10532845020501956782.Spec : Prop :=
  ∀ n, (P10532845020501956782.a n : ℤ) = A400435 (n + 1)

end A400435

/-! ## A400435.P71969178987288157

`eq[1, A071692(n)-A071692(n+1)]`
-/

namespace A400435.P71969178987288157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071692 n - A071692 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A400435.P71969178987288157

namespace A400435

/-- `eq[1, A071692(n)-A071692(n+1)]` -/
def P71969178987288157.Spec : Prop :=
  ∀ n, (P71969178987288157.a n : ℤ) = A400435 (n + 1)

end A400435

/-! ## A400435.P13845089732443704144

`eq[1, gcd(A071692(n), A081634(n+1))]`
-/

namespace A400435.P13845089732443704144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A071692 n) (A081634 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A400435.P13845089732443704144

namespace A400435

/-- `eq[1, gcd(A071692(n), A081634(n+1))]` -/
def P13845089732443704144.Spec : Prop :=
  ∀ n, (P13845089732443704144.a n : ℤ) = A400435 (n + 1)

end A400435

/-!
# A400436: Integers that can be expressed as the sum of 5 factorials.

The programs for A400436, there is no canonical definition to state claims against.
-/

/-! ## A400436.P6270395053449676911

`lt[A360002(n), A088153(A000041(n))]`
-/

namespace A400436.P6270395053449676911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360002 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088153 (A000041 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A400436.P6270395053449676911

/-!
# A400443: Numbers k such that k is an automorphic number in at least one base b in the range [2, k-2].

The programs for A400443, there is no canonical definition to state claims against.
-/

/-! ## A400443.P10848759542519971619

`∩[A396314(n+1)+1, A013929(n+1)]`
-/

namespace A400443.P10848759542519971619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396314 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400443.P10848759542519971619

/-! ## A400443.P9083797498775489445

`filter[A373410(n+2), A225181(#)]`
-/

namespace A400443.P9083797498775489445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373410 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A225181 (f1 j).toNat = 1) n)

end

end A400443.P9083797498775489445

/-!
# A400445: a(n) = (n-1)*(2*a(n-1) + 15*a(n-2))/(n+1) with a(0)=1, a(1)=0.

The programs for A400445, the canonical program `A400445.P7356954288380415145` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400445 has offset 0).

The definition of A400445 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400445.P7356954288380415145

`(n-1)/(n+1)*(2*a(n-1)+15*a(n-2))` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A400445

/-- `(n-1)/(n+1)*(2*a(n-1)+15*a(n-2))` -/
def P7356954288380415145.Spec : Prop :=
  ∀ n, P7356954288380415145.a n = (A400445 n : ℚ)

end A400445

/-! ## A400445.P6742447237979438279

`(n-1)*(2*a(n-1)+15*a(n-2))/(n+1)` with `a(0)=1, a(1)=0`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A400445.P6742447237979438279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n a =>
  ((n : ℤ) - 1 : ℚ) * (2 * a (n - 1) + 15 * a (n - 2)) / (n + 1 : ℚ)

end

end A400445.P6742447237979438279

namespace A400445

/-- `(n-1)*(2*a(n-1)+15*a(n-2))/(n+1)` -/
def P6742447237979438279.Spec : Prop :=
  ∀ n, P6742447237979438279.a n = (A400445 n : ℚ)

end A400445

/-! ## A400445.P10742097095110203432

`A401811(∑[n+1]+1)`
-/

namespace A400445.P10742097095110203432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401811 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A400445.P10742097095110203432

namespace A400445

/-- `A401811(∑[n+1]+1)` -/
def P10742097095110203432.Spec : Prop :=
  ∀ n, P10742097095110203432.a n = A400445 n

end A400445

/-!
# A400447: Maximum difference between successive terms in the subsequence of integers which are divisible by exactly one of the first n primes.

The programs for A400447, there is no canonical definition to state claims against.
-/

/-! ## A400447.P13155480892516082721

`A400135(A108853(n+2))`
-/

namespace A400447.P13155480892516082721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400135 (A108853 (n + 2)).toNat

end

end A400447.P13155480892516082721

/-! ## A400447.P18115048033386270234

`eq[A082023(n), A220645(n)]`
-/

namespace A400447.P18115048033386270234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082023 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220645 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A400447.P18115048033386270234

/-! ## A400447.P9538827095230334882

`A402548(n+2)+A042988(n)`
-/

namespace A400447.P9538827095230334882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402548 (n + 2) + A042988 n

end

end A400447.P9538827095230334882

/-! ## A400447.P9502407544730367700

`∪[A092059(n), A164265(n+1)]`
-/

namespace A400447.P9502407544730367700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092059 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164265 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A400447.P9502407544730367700

/-! ## A400447.P12677790446139205280

`∪[A024824(n+2), A092059(n)]`
-/

namespace A400447.P12677790446139205280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024824 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092059 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A400447.P12677790446139205280

/-!
# A400450: The number of divisors d of n such that gcd(d, n/d) is prime.

The programs for A400450, the canonical program `A400450.P6566241445451218318` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400450 has offset 1).

The definition of A400450 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A400450.P17928789063723288676

`val(A294897(1+n), 2)`
-/

namespace A400450.P17928789063723288676
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A294897 (1 + n)).toNat 2

end

end A400450.P17928789063723288676

namespace A400450

/-- `val(A294897(1+n), 2)` -/
def P17928789063723288676.Spec : Prop :=
  ∀ n, (P17928789063723288676.a n : ℤ) = A400450 (n + 1)

end A400450

/-! ## A400450.P17410147040180054058

`A400452(A058035(1+n))`
-/

namespace A400450.P17410147040180054058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400452 (A058035 (1 + n)).toNat

end

end A400450.P17410147040180054058

namespace A400450

/-- `A400452(A058035(1+n))` -/
def P17410147040180054058.Spec : Prop :=
  ∀ n, P17410147040180054058.a n = A400450 (n + 1)

end A400450

/-! ## A400450.P6566241445451218318

`∑{d}[n+1, A008966(#)*A056170((n+1)/#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A400450

/-- `∑{d}[n+1, A008966(#)*A056170((n+1)/#)]` -/
def P6566241445451218318.Spec : Prop :=
  ∀ n, P6566241445451218318.a n = A400450 (n + 1)

theorem P6566241445451218318.correct : P6566241445451218318.Spec := by
  intro n
  simp only [A400450, Nat.add_sub_cancel]

end A400450

/-! ## A400450.P13465854814971945446

`∑{e}[A295666(n+1), #]`
-/

namespace A400450.P13465854814971945446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295666 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A400450.P13465854814971945446

namespace A400450

/-- `∑{e}[A295666(n+1), #]` -/
def P13465854814971945446.Spec : Prop :=
  ∀ n, (P13465854814971945446.a n : ℤ) = A400450 (n + 1)

end A400450

/-! ## A400450.P13840248765954783243

`A001222(A295666(n+1))`
-/

namespace A400450.P13840248765954783243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A295666 (n + 1)).toNat

end

end A400450.P13840248765954783243

namespace A400450

/-- `A001222(A295666(n+1))` -/
def P13840248765954783243.Spec : Prop :=
  ∀ n, P13840248765954783243.a n = A400450 (n + 1)

end A400450

/-! ## A400450.P9324686235655129677

`A007814(A294897(n+1))`
-/

namespace A400450.P9324686235655129677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A294897 (n + 1)).toNat

end

end A400450.P9324686235655129677

namespace A400450

/-- `A007814(A294897(n+1))` -/
def P9324686235655129677.Spec : Prop :=
  ∀ n, P9324686235655129677.a n = A400450 (n + 1)

end A400450

/-! ## A400450.P10815414854330173416

`A284257(A294895(n+1))`
-/

namespace A400450.P10815414854330173416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284257 (A294895 (n + 1)).toNat

end

end A400450.P10815414854330173416

namespace A400450

/-- `A284257(A294895(n+1))` -/
def P10815414854330173416.Spec : Prop :=
  ∀ n, P10815414854330173416.a n = A400450 (n + 1)

end A400450

/-!
# A400451: Distinct values of A400450 in increasing order.

The programs for A400451, the canonical program `A400451.P13155712066239824629` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400451 has offset 1).

The definition of A400451 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A400451.P7082807872680016041

`∑[floor(2^(row(n)-1))]`
-/

namespace A400451.P7082807872680016041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400451.P7082807872680016041

namespace A400451

/-- `∑[floor(2^(row(n)-1))]` -/
def P7082807872680016041.Spec : Prop :=
  ∀ n, P7082807872680016041.a n = A400451 (n + 1)

end A400451

/-! ## A400451.P16945906112304081619

`∑[floor(2^row(n)/2)]`
-/

namespace A400451.P16945906112304081619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 ^ SequenceMachineLib.triRow n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400451.P16945906112304081619

namespace A400451

/-- `∑[floor(2^row(n)/2)]` -/
def P16945906112304081619.Spec : Prop :=
  ∀ n, P16945906112304081619.a n = A400451 (n + 1)

end A400451

/-! ## A400451.P8349412715617236778

`∑[gcd(T(n-1,k), T(n,k-1))+T(n-1,k)]` with `a(0)=0, a(1)=1`
-/

namespace A400451.P8349412715617236778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  Nat.gcd (SequenceMachineLib.triUp f1 n) (SequenceMachineLib.triLeft f1 n) + SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400451.P8349412715617236778

namespace A400451

/-- `∑[gcd(T(n-1,k), T(n,k-1))+T(n-1,k)]` -/
def P8349412715617236778.Spec : Prop :=
  ∀ n, (P8349412715617236778.a n : ℤ) = A400451 (n + 1)

end A400451

/-! ## A400451.P1295636688042112466

`∑[∑[2*T(n-1,k)]]` with `a(0)=0, a(1)=1, a(2)=0, a(3)=1`
-/

namespace A400451.P1295636688042112466
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0, 1] fun n f2 =>
  2 * SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400451.P1295636688042112466

namespace A400451

/-- `∑[∑[2*T(n-1,k)]]` -/
def P1295636688042112466.Spec : Prop :=
  ∀ n, (P1295636688042112466.a n : ℤ) = A400451 (n + 1)

end A400451

/-! ## A400451.P17314569253524418118

`(∑[2^row(n)]-1)/2`
-/

namespace A400451.P17314569253524418118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triRow n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 : ℚ) / 2

end

end A400451.P17314569253524418118

namespace A400451

/-- `(∑[2^row(n)]-1)/2` -/
def P17314569253524418118.Spec : Prop :=
  ∀ n, P17314569253524418118.a n = (A400451 (n + 1) : ℚ)

end A400451

/-! ## A400451.P11202062146000939470

`xor(1, ∑[2^row(n)])/2`
-/

namespace A400451.P11202062146000939470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triRow n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 2

end

end A400451.P11202062146000939470

namespace A400451

/-- `xor(1, ∑[2^row(n)])/2` -/
def P11202062146000939470.Spec : Prop :=
  ∀ n, P11202062146000939470.a n = (A400451 (n + 1) : ℚ)

end A400451

/-! ## A400451.P5839893321559403488

`∑[and(2^row(n), -2)/2]`
-/

namespace A400451.P5839893321559403488
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (2 ^ SequenceMachineLib.triRow n : ℤ) (-2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400451.P5839893321559403488

namespace A400451

/-- `∑[and(2^row(n), -2)/2]` -/
def P5839893321559403488.Spec : Prop :=
  ∀ n, P5839893321559403488.a n = (A400451 (n + 1) : ℚ)

end A400451

/-! ## A400451.P5325620463478303626

`∑[ceil(2^(row(n)-1))]-1`
-/

namespace A400451.P5325620463478303626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A400451.P5325620463478303626

namespace A400451

/-- `∑[ceil(2^(row(n)-1))]-1` -/
def P5325620463478303626.Spec : Prop :=
  ∀ n, P5325620463478303626.a n = A400451 (n + 1)

end A400451

/-! ## A400451.P2582858255634982296

`(row(n)+col(n))*2^(row(n)-1)`
-/

namespace A400451.P2582858255634982296
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℚ) * (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - 1 : ℤ)

end

end A400451.P2582858255634982296

namespace A400451

/-- `(row(n)+col(n))*2^(row(n)-1)` -/
def P2582858255634982296.Spec : Prop :=
  ∀ n, P2582858255634982296.a n = (A400451 (n + 1) : ℚ)

end A400451

/-! ## A400451.P8151814179064559229

`(2*a(n-1)+2^row(n))/2` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A400451.P8151814179064559229
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  (2 * a (n - 1) + (2 ^ SequenceMachineLib.triRow n : ℚ)) / 2

end

end A400451.P8151814179064559229

namespace A400451

/-- `(2*a(n-1)+2^row(n))/2` -/
def P8151814179064559229.Spec : Prop :=
  ∀ n, P8151814179064559229.a n = (A400451 (n + 1) : ℚ)

end A400451

/-! ## A400451.P17056712499515772645

`∑[A131577(row(n))]`
-/

namespace A400451.P17056712499515772645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (SequenceMachineLib.triRow n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400451.P17056712499515772645

namespace A400451

/-- `∑[A131577(row(n))]` -/
def P17056712499515772645.Spec : Prop :=
  ∀ n, P17056712499515772645.a n = A400451 (n + 1)

end A400451

/-! ## A400451.P3916814986085354320

`∑[col(A081294(row(n)))]`
-/

namespace A400451.P3916814986085354320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A081294 (SequenceMachineLib.triRow n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400451.P3916814986085354320

namespace A400451

/-- `∑[col(A081294(row(n)))]` -/
def P3916814986085354320.Spec : Prop :=
  ∀ n, (P3916814986085354320.a n : ℤ) = A400451 (n + 1)

end A400451

/-! ## A400451.P5561080618457085746

`∑[A011782(row(n))]-1`
-/

namespace A400451.P5561080618457085746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (SequenceMachineLib.triRow n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A400451.P5561080618457085746

namespace A400451

/-- `∑[A011782(row(n))]-1` -/
def P5561080618457085746.Spec : Prop :=
  ∀ n, P5561080618457085746.a n = A400451 (n + 1)

end A400451

/-! ## A400451.P16382586296555730947

`floor(A007664(n+1)/2)`
-/

namespace A400451.P16382586296555730947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007664 (n + 1) : ℚ) / 2⌋

end

end A400451.P16382586296555730947

namespace A400451

/-- `floor(A007664(n+1)/2)` -/
def P16382586296555730947.Spec : Prop :=
  ∀ n, P16382586296555730947.a n = A400451 (n + 1)

end A400451

/-! ## A400451.P13155712066239824629

`A059268(n)*A062111(n)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A400451

/-- `A059268(n)*A062111(n)` -/
def P13155712066239824629.Spec : Prop :=
  ∀ n, P13155712066239824629.a n = A400451 (n + 1)

theorem P13155712066239824629.correct : P13155712066239824629.Spec := by
  intro n
  simp only [A400451, Nat.add_sub_cancel]

end A400451

/-! ## A400451.P15257939694013095857

`∑[A131577(col(A025581(n)+n))]`
-/

namespace A400451.P15257939694013095857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (SequenceMachineLib.triCol (A025581 n + (n : ℤ)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400451.P15257939694013095857

namespace A400451

/-- `∑[A131577(col(A025581(n)+n))]` -/
def P15257939694013095857.Spec : Prop :=
  ∀ n, P15257939694013095857.a n = A400451 (n + 1)

end A400451

/-!
# A400452: The number of divisors d of n such that gcd(d, n/d) is a prime power (A246655).

The programs for A400452, the canonical program `A400452.P2876507164572676616` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400452 has offset 1).

The definition of A400452 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A007875, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A400452.P2876507164572676616

`A007875(n+1)*A046660(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A400452

/-- `A007875(n+1)*A046660(n+1)` -/
def P2876507164572676616.Spec : Prop :=
  ∀ n, P2876507164572676616.a n = A400452 (n + 1)

theorem P2876507164572676616.correct : P2876507164572676616.Spec := by
  intro n
  simp only [A400452, Nat.add_sub_cancel]

end A400452

/-! ## A400452.P9818064217348356505

`∑{d}[1+n, A359466(#)]`
-/

namespace A400452.P9818064217348356505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A359466 d

end

end A400452.P9818064217348356505

namespace A400452

/-- `∑{d}[1+n, A359466(#)]` -/
def P9818064217348356505.Spec : Prop :=
  ∀ n, P9818064217348356505.a n = A400452 (n + 1)

end A400452

/-! ## A400452.P172558971905107697

`∑{e}[1+n, #-1]*A007875(n+1)`
-/

namespace A400452.P172558971905107697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - 1)) * A007875 (n + 1)

end

end A400452.P172558971905107697

namespace A400452

/-- `∑{e}[1+n, #-1]*A007875(n+1)` -/
def P172558971905107697.Spec : Prop :=
  ∀ n, P172558971905107697.a n = A400452 (n + 1)

end A400452

/-! ## A400452.P12817383291844947209

`∑{e}[1+n, #-1]*A011782(∑{p}[n+1, gcd(n, #)])`
-/

namespace A400452.P12817383291844947209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - 1)) * A011782 (∑ p ∈ Nat.primeFactors (f2 n), Nat.gcd n p)

end

end A400452.P12817383291844947209

namespace A400452

/-- `∑{e}[1+n, #-1]*A011782(∑{p}[n+1, gcd(n, #)])` -/
def P12817383291844947209.Spec : Prop :=
  ∀ n, P12817383291844947209.a n = A400452 (n + 1)

end A400452

/-! ## A400452.P13261392040815878045

`2^∑{p}[n+1, ceil(1/#)]/2*A046660(n+1)`
-/

namespace A400452.P13261392040815878045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (p : ℚ)⌉ : ℤ) / 2 * (A046660 (n + 1) : ℚ)

end

end A400452.P13261392040815878045

namespace A400452

/-- `2^∑{p}[n+1, ceil(1/#)]/2*A046660(n+1)` -/
def P13261392040815878045.Spec : Prop :=
  ∀ n, P13261392040815878045.a n = (A400452 (n + 1) : ℚ)

end A400452

/-! ## A400452.P1770426384569512584

`abs(∑{e}[2*n-(n-1), 1-#])/2*A034444(n+1)`
-/

namespace A400452.P1770426384569512584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - ((n : ℤ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((|∑ p ∈ Nat.primeFactors (f1 n).natAbs, (1 - (Nat.factorization (f1 n).natAbs p : ℤ))| : ℤ) : ℚ) / 2 * (A034444 (n + 1) : ℚ)

end

end A400452.P1770426384569512584

namespace A400452

/-- `abs(∑{e}[2*n-(n-1), 1-#])/2*A034444(n+1)` -/
def P1770426384569512584.Spec : Prop :=
  ∀ n, P1770426384569512584.a n = (A400452 (n + 1) : ℚ)

end A400452

/-! ## A400452.P9571925060681057152

`∑{d}[n+1, A008966(#)*A362412((n+1)/#)]`
-/

namespace A400452.P9571925060681057152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008966 d * A362412 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A400452.P9571925060681057152

namespace A400452

/-- `∑{d}[n+1, A008966(#)*A362412((n+1)/#)]` -/
def P9571925060681057152.Spec : Prop :=
  ∀ n, P9571925060681057152.a n = A400452 (n + 1)

end A400452

/-! ## A400452.P3154899193974567252

`A000010(A034444(n+1))*A046660(n+1)`
-/

namespace A400452.P3154899193974567252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A034444 (n + 1)).toNat * A046660 (n + 1)

end

end A400452.P3154899193974567252

namespace A400452

/-- `A000010(A034444(n+1))*A046660(n+1)` -/
def P3154899193974567252.Spec : Prop :=
  ∀ n, P3154899193974567252.a n = A400452 (n + 1)

end A400452

/-! ## A400452.P13026279774476370313

`A112778(A316978(n+1))`
-/

namespace A400452.P13026279774476370313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112778 (A316978 (n + 1)).toNat

end

end A400452.P13026279774476370313

namespace A400452

/-- `A112778(A316978(n+1))` -/
def P13026279774476370313.Spec : Prop :=
  ∀ n, P13026279774476370313.a n = A400452 (n + 1)

end A400452

/-! ## A400452.P16429481049222607687

`A048105(A094548(n+1))`
-/

namespace A400452.P16429481049222607687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048105 (A094548 (n + 1)).toNat

end

end A400452.P16429481049222607687

namespace A400452

/-- `A048105(A094548(n+1))` -/
def P16429481049222607687.Spec : Prop :=
  ∀ n, P16429481049222607687.a n = A400452 (n + 1)

end A400452

/-!
# A400455: Number of 3-dimensional vector partitions of (n, n, n) in which every part has at least one zero coordinate and at least one part has exactly two nonzero coordinates.

The programs for A400455, there is no canonical definition to state claims against.
-/

/-! ## A400455.P8586079622220376964

`A219678(n)-A000041(n)^3-A399611(n)`
-/

namespace A400455.P8586079622220376964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219678 n - A000041 n ^ 3 - A399611 n

end

end A400455.P8586079622220376964

/-!
# A400458: Number of one-sided polyforms with n cells in the honeycomb of the 11-faced Voronoi cell of the point (0, 0, 1/4) under space group I-43d (No. 220).

The programs for A400458, there is no canonical definition to state claims against.
-/

/-! ## A400458.P16836157746162084827

`A005843(A400459(n+1))-A000035(n)`
-/

namespace A400458.P16836157746162084827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A400459 (n + 1)).toNat - A000035 n

end

end A400458.P16836157746162084827

/-!
# A400459: Number of free polyforms with n cells in the honeycomb of the 11-faced Voronoi cell of the point (0, 0, 1/4) under space group I-43d (No. 220).

The programs for A400459, there is no canonical definition to state claims against.
-/

/-! ## A400459.P17638383695192192067

`A065033(A400458(n+1))`
-/

namespace A400459.P17638383695192192067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A400458 (n + 1)).toNat

end

end A400459.P17638383695192192067

/-!
# A400462: Numbers k such that the trajectory of k->ord(-2,k) reaches 1 before reaching a number not coprime to -2. Here ord(b,k) is the multiplicative order of b modulo k.

The programs for A400462, there is no canonical definition to state claims against.
-/

/-! ## A400462.P7088904369740810760

`∩[A004626(n+1), A306556(n+1)]`
-/

namespace A400462.P7088904369740810760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306556 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400462.P7088904369740810760

/-! ## A400462.P12403133295025970961

`∩[A306556(n+1), A392946(n+1)]`
-/

namespace A400462.P12403133295025970961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306556 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400462.P12403133295025970961

/-! ## A400462.P4268237111250802038

`∩[A004626(n+1), A235591(n+1)]`
-/

namespace A400462.P4268237111250802038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400462.P4268237111250802038

/-! ## A400462.P7074838564591960463

`∩[A004626(n+1), A351467(n+1)]`
-/

namespace A400462.P7074838564591960463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351467 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400462.P7074838564591960463

/-! ## A400462.P17273386412266560352

`∩[A047471(n+1), A351467(n+1)]`
-/

namespace A400462.P17273386412266560352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047471 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351467 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A400462.P17273386412266560352

/-!
# A400463: Numbers of the form abs(k - reversal of k in base 2) for at least one k (written in base 10).

The programs for A400463, there is no canonical definition to state claims against.
-/

/-! ## A400463.P10553244451485217243

`comp[A401906(n+1)]`
-/

namespace A400463.P10553244451485217243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401906 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A400463.P10553244451485217243

/-!
# A400465: Numbers k not divisible by lpf(k)^2 such that bigomega(k) = omega(k) + 1, where bigomega = A001222, omega = A001221, and lpf(k) is the smallest prime factor of k.

The programs for A400465, the canonical program `A400465.P7832564799069381676` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400465 has offset 1).

The definition of A400465 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4577 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A400465.P18436602311676634580

`filter[A071365(n+1), A359471(#)]`
-/

namespace A400465.P18436602311676634580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071365 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359471 (f1 j).toNat = 1) n)

end

end A400465.P18436602311676634580

namespace A400465

/-- `filter[A071365(n+1), A359471(#)]` -/
def P18436602311676634580.Spec : Prop :=
  ∀ n, P18436602311676634580.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P7280151711140318647

`filter[A071365(n+1), A359474(#)]`
-/

namespace A400465.P7280151711140318647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071365 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A400465.P7280151711140318647

namespace A400465

/-- `filter[A071365(n+1), A359474(#)]` -/
def P7280151711140318647.Spec : Prop :=
  ∀ n, P7280151711140318647.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P17735250858085369586

`filter[A071365(n+1), A359475(#)]`
-/

namespace A400465.P17735250858085369586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071365 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A400465.P17735250858085369586

namespace A400465

/-- `filter[A071365(n+1), A359475(#)]` -/
def P17735250858085369586.Spec : Prop :=
  ∀ n, P17735250858085369586.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P9379299939419160791

`filter[A093617(n+1), A359471(#)]`
-/

namespace A400465.P9379299939419160791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093617 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359471 (f1 j).toNat = 1) n)

end

end A400465.P9379299939419160791

namespace A400465

/-- `filter[A093617(n+1), A359471(#)]` -/
def P9379299939419160791.Spec : Prop :=
  ∀ n, P9379299939419160791.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P8688018054882554077

`filter[A093617(n+1), A359474(#)]`
-/

namespace A400465.P8688018054882554077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093617 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A400465.P8688018054882554077

namespace A400465

/-- `filter[A093617(n+1), A359474(#)]` -/
def P8688018054882554077.Spec : Prop :=
  ∀ n, P8688018054882554077.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P15190263908417172551

`filter[A093617(n+1), A359475(#)]`
-/

namespace A400465.P15190263908417172551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093617 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A400465.P15190263908417172551

namespace A400465

/-- `filter[A093617(n+1), A359475(#)]` -/
def P15190263908417172551.Spec : Prop :=
  ∀ n, P15190263908417172551.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P7654926359243090298

`filter[A317258(n+1), A359471(#)]`
-/

namespace A400465.P7654926359243090298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317258 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359471 (f1 j).toNat = 1) n)

end

end A400465.P7654926359243090298

namespace A400465

/-- `filter[A317258(n+1), A359471(#)]` -/
def P7654926359243090298.Spec : Prop :=
  ∀ n, P7654926359243090298.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P2950998794544952244

`filter[A317258(n+1), A359474(#)]`
-/

namespace A400465.P2950998794544952244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317258 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A400465.P2950998794544952244

namespace A400465

/-- `filter[A317258(n+1), A359474(#)]` -/
def P2950998794544952244.Spec : Prop :=
  ∀ n, P2950998794544952244.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P794439328206812401

`filter[A317258(n+1), A359475(#)]`
-/

namespace A400465.P794439328206812401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317258 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A400465.P794439328206812401

namespace A400465

/-- `filter[A317258(n+1), A359475(#)]` -/
def P794439328206812401.Spec : Prop :=
  ∀ n, P794439328206812401.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P7832564799069381676

`filter[A400801(n+1), A359471(#)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A400465

/-- `filter[A400801(n+1), A359471(#)]` -/
def P7832564799069381676.Spec : Prop :=
  ∀ n, P7832564799069381676.a n = A400465 (n + 1)

theorem P7832564799069381676.correct : P7832564799069381676.Spec := by
  intro n
  simp only [A400465, Nat.add_sub_cancel]

end A400465

/-! ## A400465.P14960119382761666569

`filter[A400801(n+1), A359474(#)]`
-/

namespace A400465.P14960119382761666569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A400465.P14960119382761666569

namespace A400465

/-- `filter[A400801(n+1), A359474(#)]` -/
def P14960119382761666569.Spec : Prop :=
  ∀ n, P14960119382761666569.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P9656009457267701815

`filter[A400801(n+1), A359475(#)]`
-/

namespace A400465.P9656009457267701815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A400465.P9656009457267701815

namespace A400465

/-- `filter[A400801(n+1), A359475(#)]` -/
def P9656009457267701815.Spec : Prop :=
  ∀ n, P9656009457267701815.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P11831459678751654819

`filter[A375397(n+1), A359471(#)]`
-/

namespace A400465.P11831459678751654819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375397 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359471 (f1 j).toNat = 1) n)

end

end A400465.P11831459678751654819

namespace A400465

/-- `filter[A375397(n+1), A359471(#)]` -/
def P11831459678751654819.Spec : Prop :=
  ∀ n, P11831459678751654819.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P10773602335449738561

`filter[A375397(n+1), A359474(#)]`
-/

namespace A400465.P10773602335449738561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375397 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A400465.P10773602335449738561

namespace A400465

/-- `filter[A375397(n+1), A359474(#)]` -/
def P10773602335449738561.Spec : Prop :=
  ∀ n, P10773602335449738561.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P3136108291024901419

`filter[A375397(n+1), A359475(#)]`
-/

namespace A400465.P3136108291024901419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375397 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A400465.P3136108291024901419

namespace A400465

/-- `filter[A375397(n+1), A359475(#)]` -/
def P3136108291024901419.Spec : Prop :=
  ∀ n, P3136108291024901419.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P531271745614634861

`filter[A360768(n+1), A359471(#)]`
-/

namespace A400465.P531271745614634861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360768 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359471 (f1 j).toNat = 1) n)

end

end A400465.P531271745614634861

namespace A400465

/-- `filter[A360768(n+1), A359471(#)]` -/
def P531271745614634861.Spec : Prop :=
  ∀ n, P531271745614634861.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P4975930834077328065

`filter[A360768(n+1), A359474(#)]`
-/

namespace A400465.P4975930834077328065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360768 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A400465.P4975930834077328065

namespace A400465

/-- `filter[A360768(n+1), A359474(#)]` -/
def P4975930834077328065.Spec : Prop :=
  ∀ n, P4975930834077328065.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P17857253696166533922

`filter[A360768(n+1), A359475(#)]`
-/

namespace A400465.P17857253696166533922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360768 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359475 (f1 j).toNat = 1) n)

end

end A400465.P17857253696166533922

namespace A400465

/-- `filter[A360768(n+1), A359475(#)]` -/
def P17857253696166533922.Spec : Prop :=
  ∀ n, P17857253696166533922.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P17326973690720230806

`filter[A072357(n+1), A402594(#)]`
-/

namespace A400465.P17326973690720230806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402594 (f1 j).toNat = 1) n)

end

end A400465.P17326973690720230806

namespace A400465

/-- `filter[A072357(n+1), A402594(#)]` -/
def P17326973690720230806.Spec : Prop :=
  ∀ n, P17326973690720230806.a n = A400465 (n + 1)

end A400465

/-! ## A400465.P18220935414198556515

`filter[A072357(n+1), A402596(#)]`
-/

namespace A400465.P18220935414198556515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072357 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A402596 (f1 j).toNat = 1) n)

end

end A400465.P18220935414198556515

namespace A400465

/-- `filter[A072357(n+1), A402596(#)]` -/
def P18220935414198556515.Spec : Prop :=
  ∀ n, P18220935414198556515.a n = A400465 (n + 1)

end A400465

/-!
# A400468: Numbers k such that k+1 divides phi(k)^2, where phi is Euler's totient function (A000010).

The programs for A400468, there is no canonical definition to state claims against.
-/

/-! ## A400468.P17466718605822846250

`eq[A231772(3*(n+1)), A400277(n+1)]+1`
-/

namespace A400468.P17466718605822846250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231772 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400277 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A400468.P17466718605822846250

/-!
# A400471: Write the positive squares 1, 4, 9, 16, ... in base 2 and juxtapose.

The programs for A400471, there is no canonical definition to state claims against.
-/

/-! ## A400471.P10498833866664177979

`floor(A010355(n+3)/A162229(n+1))%2`
-/

namespace A400471.P10498833866664177979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊(A010355 (n + 3) : ℚ) / (A162229 (n + 1) : ℚ)⌋ 2

end

end A400471.P10498833866664177979

/-! ## A400471.P10984310825280732071

`C(A284463(3*n+1), A063890(A359908(n+1)))`
-/

namespace A400471.P10984310825280732071
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A284463 (3 * n + 1)).toNat (A063890 (A359908 (n + 1)).toNat).toNat

end

end A400471.P10984310825280732071

/-! ## A400471.P7375847666999698054

`A076478(A344167(A344152((n+2)²)))`
-/

namespace A400471.P7375847666999698054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076478 (A344167 (A344152 ((n + 2) ^ 2)).toNat).toNat

end

end A400471.P7375847666999698054

/-! ## A400471.P16472997917846214075

`A008966(A007370(n+1)*A060383(n+1))`
-/

namespace A400471.P16472997917846214075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A007370 (n + 1) * A060383 (n + 1)).toNat

end

end A400471.P16472997917846214075

/-! ## A400471.P12049193681005968177

`A040051(A064608(n+1)*A156552(n+1))`
-/

namespace A400471.P12049193681005968177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040051 (A064608 (n + 1) * A156552 (n + 1)).toNat

end

end A400471.P12049193681005968177

/-!
# A400473: a(n) is the smallest divisor d of the n-th primorial such that prime(n)#/d + d or prime(n)#/d - d is prime.

The programs for A400473, there is no canonical definition to state claims against.
-/

/-! ## A400473.P6263905117941640034

`min(A295741(n+1), A400506(n+1))`
-/

namespace A400473.P6263905117941640034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A295741 (n + 1)) (A400506 (n + 1))

end

end A400473.P6263905117941640034

/-!
# A400478: a(1)=1, a(2)=2; thereafter a(n) = (a(n-1)-a(n-2))*sum of digits(a(n-1)+a(n-2)).

The programs for A400478, the canonical program `A400478.P8710240923367081991` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400478 has offset 1).

The definition of A400478 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400478.P8710240923367081991

`(a(n-1)-a(n-2))*A007953(a(n-1)+a(n-2))` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A400478

/-- `(a(n-1)-a(n-2))*A007953(a(n-1)+a(n-2))` -/
def P8710240923367081991.Spec : Prop :=
  ∀ n, P8710240923367081991.a n = A400478 (n + 1)

theorem P8710240923367081991.correct : P8710240923367081991.Spec := by
  intro n
  simp only [A400478, Nat.add_sub_cancel]

end A400478

/-! ## A400478.P13364445604174288081

`A284318(A076323(n+1))+A049240(n+1)`
-/

namespace A400478.P13364445604174288081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284318 (A076323 (n + 1)).toNat + A049240 (n + 1)

end

end A400478.P13364445604174288081

namespace A400478

/-- `A284318(A076323(n+1))+A049240(n+1)` -/
def P13364445604174288081.Spec : Prop :=
  ∀ n, P13364445604174288081.a n = A400478 (n + 1)

end A400478

/-!
# A400479: G.f. A(x) satisfies A(x) = (1 + x*A(x^3))^3.

The programs for A400479, there is no canonical definition to state claims against.
-/

/-! ## A400479.P5522935876192992622

`lcm(A049456(2*n+5), A113061(A002182(2*n+5)))`
-/

namespace A400479.P5522935876192992622
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A049456 (2 * n + 5)) (A113061 (A002182 (2 * n + 5)).toNat)

end

end A400479.P5522935876192992622

/-!
# A400481: Generalized hypericosahedral numbers: k*(145*k^3 - 280*k^2 + 179*k - 38)/6, k = 0, +-1, +-2, +-3, ...

The programs for A400481, the canonical program `A400481.P10761418245943351588` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400481 has offset 0).

The definition of A400481 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400481.P10761418245943351588

`ogf((x+106x^2+9x^3+348x^4+9x^5+106x^6+x^7)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A400481

/-- `ogf((x+106x^2+9x^3+348x^4+9x^5+106x^6+x^7)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))` -/
def P10761418245943351588.Spec : Prop :=
  ∀ n, P10761418245943351588.a n = A400481 n

theorem P10761418245943351588.correct : P10761418245943351588.Spec := by
  intro n
  simp only [A400481]

end A400481

/-! ## A400481.P15212582740962418931

`A001057(n)*(145*A001057(n)^3-280*A001057(n)²+179*A001057(n)-38)/6`
-/

namespace A400481.P15212582740962418931
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001057 n * (145 * A001057 n ^ 3 - 280 * A001057 n ^ 2 + 179 * A001057 n - 38) : ℚ) / 6

end

end A400481.P15212582740962418931

namespace A400481

/-- `A001057(n)*(145*A001057(n)^3-280*A001057(n)²+179*A001057(n)-38)/6` -/
def P15212582740962418931.Spec : Prop :=
  ∀ n, P15212582740962418931.a n = (A400481 n : ℚ)

end A400481

/-!
# A400483: Number T(n,k) of compositions of n whose sum of distinct multiplicities is k; triangle T(n,k), n>=0, 0<=k<=n, read by rows.

The programs for A400483, there is no canonical definition to state claims against.
-/

/-! ## A400483.P8270038944197965819

`A221170(A355282(n))`
-/

namespace A400483.P8270038944197965819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221170 (A355282 n).toNat

end

end A400483.P8270038944197965819

/-! ## A400483.P4921328809999112009

`A316827(A293881(n))`
-/

namespace A400483.P4921328809999112009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316827 (A293881 n).toNat

end

end A400483.P4921328809999112009

/-! ## A400483.P17868140718028537180

`A170980(A217883(n+2))`
-/

namespace A400483.P17868140718028537180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170980 (A217883 (n + 2)).toNat

end

end A400483.P17868140718028537180

/-! ## A400483.P307497252036219094

`A250205(A217954(n+2))`
-/

namespace A400483.P307497252036219094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250205 (A217954 (n + 2)).toNat

end

end A400483.P307497252036219094

/-! ## A400483.P12284299398342267741

`A387502(A082492(n+2))`
-/

namespace A400483.P12284299398342267741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387502 (A082492 (n + 2)).toNat

end

end A400483.P12284299398342267741

/-!
# A400485: a(1) = 1; for n > 1: if a(n-1) + n is odd, a(n) = a(n-1) + n else a(n) = (a(n-1) + n)/2.

The programs for A400485, the canonical program `A400485.P3529086219494941568` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400485 has offset 1).

The definition of A400485 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A400485.P18388907521385756214

`lcm(2, 1+a(n-1)+n)/2` with `a(0)=1`
-/

namespace A400485.P18388907521385756214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm 2 (SequenceMachineLib.roundAway (1 + (a (n - 1) + (n : ℚ)))) : ℚ) / 2

end

end A400485.P18388907521385756214

namespace A400485

/-- `lcm(2, 1+a(n-1)+n)/2` -/
def P18388907521385756214.Spec : Prop :=
  ∀ n, P18388907521385756214.a n = (A400485 (n + 1) : ℚ)

end A400485

/-! ## A400485.P3529086219494941568

`n+A135287(n)`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A400485

/-- `n+A135287(n)` -/
def P3529086219494941568.Spec : Prop :=
  ∀ n, P3529086219494941568.a n = A400485 (n + 1)

theorem P3529086219494941568.correct : P3529086219494941568.Spec := by
  intro n
  simp only [A400485, Nat.add_sub_cancel]

end A400485

/-! ## A400485.P10707087048082878328

`A135287(n)-A001489(n)`
-/

namespace A400485.P10707087048082878328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135287 n - A001489 n

end

end A400485.P10707087048082878328

namespace A400485

/-- `A135287(n)-A001489(n)` -/
def P10707087048082878328.Spec : Prop :=
  ∀ n, P10707087048082878328.a n = A400485 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10707087048082878328.correct : P10707087048082878328.Spec := by
  sequence_tactic Tactics.unfold_references [A400485] [A400485.P10707087048082878328.a, A400485.P3529086219494941568.a] [A001489, A001489.P15233530513763566776.a, A135287, A135287.P6099636221413021975.a] {features := []}

end A400485

/-! ## A400485.P17164365882713101813

`A138037(n+2)-(n+2)`
-/

namespace A400485.P17164365882713101813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138037 (n + 2) - (n + 2 : ℤ)

end

end A400485.P17164365882713101813

namespace A400485

/-- `A138037(n+2)-(n+2)` -/
def P17164365882713101813.Spec : Prop :=
  ∀ n, P17164365882713101813.a n = A400485 (n + 1)

end A400485

/-! ## A400485.P8797501316226481709

`A135287(n)-A001057(2*n)`
-/

namespace A400485.P8797501316226481709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135287 n - A001057 (2 * n)

end

end A400485.P8797501316226481709

namespace A400485

/-- `A135287(n)-A001057(2*n)` -/
def P8797501316226481709.Spec : Prop :=
  ∀ n, P8797501316226481709.a n = A400485 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8797501316226481709.correct : P8797501316226481709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A400485] [A400485.P8797501316226481709.a, A400485.P3529086219494941568.a] [A001057, A001057.P5698194758103254717.a, A135287, A135287.P6099636221413021975.a]

end A400485

/-! ## A400485.P7699820395456993894

`A145051(a(n-1)+n)` with `a(0)=1`
-/

namespace A400485.P7699820395456993894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A145051 (a (n - 1) + (n : ℤ)).toNat

end

end A400485.P7699820395456993894

namespace A400485

/-- `A145051(a(n-1)+n)` -/
def P7699820395456993894.Spec : Prop :=
  ∀ n, P7699820395456993894.a n = A400485 (n + 1)

end A400485

/-! ## A400485.P5566233678922092625

`abs(A030640(a(n-1)+n))` with `a(0)=1`
-/

namespace A400485.P5566233678922092625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |A030640 (a (n - 1) + (n : ℤ)).toNat|

end

end A400485.P5566233678922092625

namespace A400485

/-- `abs(A030640(a(n-1)+n))` -/
def P5566233678922092625.Spec : Prop :=
  ∀ n, P5566233678922092625.a n = A400485 (n + 1)

end A400485

/-! ## A400485.P1293854655215007502

`A026741(1+a(n-1)+n)` with `a(0)=1`
-/

namespace A400485.P1293854655215007502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A026741 (1 + (a (n - 1) + (n : ℤ))).toNat

end

end A400485.P1293854655215007502

namespace A400485

/-- `A026741(1+a(n-1)+n)` -/
def P1293854655215007502.Spec : Prop :=
  ∀ n, P1293854655215007502.a n = A400485 (n + 1)

end A400485

/-!
# A400495: G.f. A(x) satisfies A(x) = 1/(1 - x * A(x^2))^2.

The programs for A400495, there is no canonical definition to state claims against.
-/

/-! ## A400495.P10744274256475443121

`∑{#}[n, A217925(#)*A217925(n-#)]`
-/

namespace A400495.P10744274256475443121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A217925 k * A217925 (n - k)

end

end A400495.P10744274256475443121

/-! ## A400495.P18245530266196175660

`round(sqrt((A002145(A108521(n+1))+1)/2))`
-/

namespace A400495.P18245530266196175660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((A002145 (A108521 (n + 1)).toNat + 1 : ℚ) / 2 : ℝ))

end

end A400495.P18245530266196175660

/-! ## A400495.P6314682800513910268

`A111650(A319312(n+1)+A273468(n+1))-(n+3)`
-/

namespace A400495.P6314682800513910268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111650 (A319312 (n + 1) + A273468 (n + 1)).toNat - (n + 3 : ℤ)

end

end A400495.P6314682800513910268

/-!
# A400496: G.f. A(x) satisfies A(x) = 1/(1 - x * A(x^3))^2.

The programs for A400496, there is no canonical definition to state claims against.
-/

/-! ## A400496.P15004128358822006886

`∑{#}[n, A399159(#)*A399159(n-#)]`
-/

namespace A400496.P15004128358822006886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A399159 k * A399159 (n - k)

end

end A400496.P15004128358822006886

/-!
# A400497: G.f. A(x) satisfies A(x) = 1/(1 - x * A(x^4))^2.

The programs for A400497, there is no canonical definition to state claims against.
-/

/-! ## A400497.P487845695620156028

`∑{#}[n, A399166(#)*A399166(n-#)]`
-/

namespace A400497.P487845695620156028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A399166 k * A399166 (n - k)

end

end A400497.P487845695620156028

/-! ## A400497.P7733081521084062743

`∑[A000005(A023421(n)²²)]`
-/

namespace A400497.P7733081521084062743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ((A023421 n ^ 2) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400497.P7733081521084062743

/-! ## A400497.P13563168782765425098

`∑[A000005(4^A393082(n+3))]`
-/

namespace A400497.P13563168782765425098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((4 : ℚ) ^ (A393082 (n + 3) : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400497.P13563168782765425098

/-! ## A400497.P1081663414243064267

`A245092(n)+A083023(A356630(n))`
-/

namespace A400497.P1081663414243064267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 n + A083023 (A356630 n).toNat

end

end A400497.P1081663414243064267

/-! ## A400497.P11557876740902231408

`A400498(n+1)-A006519(A000244(n))`
-/

namespace A400497.P11557876740902231408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400498 (n + 1) - A006519 (A000244 n).toNat

end

end A400497.P11557876740902231408

/-!
# A400498: G.f. A(x) satisfies A(x) = 1/(1 - x * A(x^5))^2.

The programs for A400498, there is no canonical definition to state claims against.
-/

/-! ## A400498.P11997786667902630646

`∑{#}[n, A400494(#)*A400494(n-#)]`
-/

namespace A400498.P11997786667902630646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A400494 k * A400494 (n - k)

end

end A400498.P11997786667902630646

/-! ## A400498.P11420736857531326209

`∑[∑{e}[16*a(n-1), #]+1]` with `a(0)=0, a(1)=0, a(2)=0, a(3)=-1, a(4)=0, a(5)=1`
-/

namespace A400498.P11420736857531326209
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, -1, 0, 1] fun n f2 =>
  16 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400498.P11420736857531326209

/-! ## A400498.P12090067889364274752

`A381423(A245930(n))`
-/

namespace A400498.P12090067889364274752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381423 (A245930 n).toNat

end

end A400498.P12090067889364274752

/-! ## A400498.P4599538539155604469

`∑[A000005(A344493(n)²²)]`
-/

namespace A400498.P4599538539155604469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ((A344493 n ^ 2) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400498.P4599538539155604469

/-! ## A400498.P1193357795150233927

`record[A002262(A007318(3*n+1)+21)]`
-/

namespace A400498.P1193357795150233927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A007318 (3 * n + 1) + 21).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A400498.P1193357795150233927

