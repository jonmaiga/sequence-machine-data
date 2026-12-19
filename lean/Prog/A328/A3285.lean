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
import Seq.B000.C022
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A328500: Number of inversion sequences of length n avoiding the consecutive pattern 102.

The programs for A328500, there is no canonical definition to state claims against.
-/

/-! ## A328500.P13994837814711771942

`A067251(ceil(sqrt(A211194(n))))`
-/

namespace A328500.P13994837814711771942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067251 ⌈Real.sqrt (A211194 n : ℝ)⌉.toNat

end

end A328500.P13994837814711771942

/-!
# A328501: Number of inversion sequences of length n avoiding the consecutive pattern 201.

The programs for A328501, there is no canonical definition to state claims against.
-/

/-! ## A328501.P13746553113132815697

`xor(A185284((1-n)²), A328442(n))`
-/

namespace A328501.P13746553113132815697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A185284 ((1 - (n : ℤ)) ^ 2).toNat) (A328442 n)

end

end A328501.P13746553113132815697

/-! ## A328501.P9373243096311350136

`A328442(n)-A005882(A062339(n+1))`
-/

namespace A328501.P9373243096311350136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328442 n - A005882 (A062339 (n + 1)).toNat

end

end A328501.P9373243096311350136

/-!
# A328502: Dirichlet g.f.: zeta(s-1) / (zeta(s) * zeta(s-2)).

The programs for A328502, the canonical program `A328502.P1339959403988379941` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328502 has offset 1).

The definition of A328502 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A328502.P1339959403988379941

`∑{d}[n+1, A000010((n+1)/#)*A008683(#)*#²]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A328502

/-- `∑{d}[n+1, A000010((n+1)/#)*A008683(#)*#²]` -/
def P1339959403988379941.Spec : Prop :=
  ∀ n, P1339959403988379941.a n = A328502 (n + 1)

theorem P1339959403988379941.correct : P1339959403988379941.Spec := by
  intro n
  simp only [A328502, Nat.add_sub_cancel]

end A328502

/-! ## A328502.P3341819112109910862

`∑{#}[n, gcd(#+1, n+1)²*A008683(gcd(#+1, n+1))]`
-/

namespace A328502.P3341819112109910862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.gcd (k + 1) (n + 1) ^ 2 : ℤ) * A008683 (Nat.gcd (k + 1) (n + 1))

end

end A328502.P3341819112109910862

namespace A328502

/-- `∑{#}[n, gcd(#+1, n+1)²*A008683(gcd(#+1, n+1))]` -/
def P3341819112109910862.Spec : Prop :=
  ∀ n, P3341819112109910862.a n = A328502 (n + 1)

end A328502

/-! ## A328502.P16817917483068071657

`∑{d}[n+1, (n+1)/#*A053822(#)]`
-/

namespace A328502.P16817917483068071657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (n + 1 : ℚ) / (d : ℚ) * (A053822 d : ℚ)

end

end A328502.P16817917483068071657

namespace A328502

/-- `∑{d}[n+1, (n+1)/#*A053822(#)]` -/
def P16817917483068071657.Spec : Prop :=
  ∀ n, P16817917483068071657.a n = (A328502 (n + 1) : ℚ)

end A328502

/-! ## A328502.P3212337221889951917

`∑{d}[n+1, A007431(#)*A046970((n+1)/#)]`
-/

namespace A328502.P3212337221889951917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007431 d * A046970 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A328502.P3212337221889951917

namespace A328502

/-- `∑{d}[n+1, A007431(#)*A046970((n+1)/#)]` -/
def P3212337221889951917.Spec : Prop :=
  ∀ n, P3212337221889951917.a n = A328502 (n + 1)

end A328502

/-! ## A328502.P13815624849800080936

`∑{d}[n+1, A000010(#)*A334657((n+1)/#)]`
-/

namespace A328502.P13815624849800080936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A334657 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A328502.P13815624849800080936

namespace A328502

/-- `∑{d}[n+1, A000010(#)*A334657((n+1)/#)]` -/
def P13815624849800080936.Spec : Prop :=
  ∀ n, P13815624849800080936.a n = A328502 (n + 1)

end A328502

/-! ## A328502.P1797877873584579897

`∑{d}[n+1, A038040(#)*A328254((n+1)/#)]`
-/

namespace A328502.P1797877873584579897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A038040 d * A328254 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A328502.P1797877873584579897

namespace A328502

/-- `∑{d}[n+1, A038040(#)*A328254((n+1)/#)]` -/
def P1797877873584579897.Spec : Prop :=
  ∀ n, P1797877873584579897.a n = A328502 (n + 1)

end A328502

/-! ## A328502.P1197756649921844482

`∑{d}[n+1, A029935(#)*A351654((n+1)/#)]`
-/

namespace A328502.P1197756649921844482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A029935 d * A351654 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A328502.P1197756649921844482

namespace A328502

/-- `∑{d}[n+1, A029935(#)*A351654((n+1)/#)]` -/
def P1197756649921844482.Spec : Prop :=
  ∀ n, P1197756649921844482.a n = A328502 (n + 1)

end A328502

/-! ## A328502.P10959439851767311002

`∑{d}[n+1, A063659(#)*A328639((n+1)/#)]`
-/

namespace A328502.P10959439851767311002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A063659 d * A328639 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A328502.P10959439851767311002

namespace A328502

/-- `∑{d}[n+1, A063659(#)*A328639((n+1)/#)]` -/
def P10959439851767311002.Spec : Prop :=
  ∀ n, P10959439851767311002.a n = A328502 (n + 1)

end A328502

/-! ## A328502.P2528274333102570662

`∑{d}[n+1, A062570(#)*A359485((n+1)/#)]`
-/

namespace A328502.P2528274333102570662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A062570 d * A359485 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A328502.P2528274333102570662

namespace A328502

/-- `∑{d}[n+1, A062570(#)*A359485((n+1)/#)]` -/
def P2528274333102570662.Spec : Prop :=
  ∀ n, P2528274333102570662.a n = A328502 (n + 1)

end A328502

/-!
# A328504: Number of inversion sequences of length n avoiding the consecutive pattern 010.

The programs for A328504, there is no canonical definition to state claims against.
-/

/-! ## A328504.P3040520499886572090

`A074286(A047889(n)+A005470(n))`
-/

namespace A328504.P3040520499886572090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (A047889 n + A005470 n).toNat

end

end A328504.P3040520499886572090

/-! ## A328504.P6667269864189410842

`A033270(A323630(n)+3)`
-/

namespace A328504.P6667269864189410842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 (A323630 n + 3).toNat

end

end A328504.P6667269864189410842

/-!
# A328505: Numbers k such that there exist three rationals in arithmetic progression whose product is k.

The programs for A328505, there is no canonical definition to state claims against.
-/

/-! ## A328505.P9552140311194241520

`record[A025480(A020897(n+1))]`
-/

namespace A328505.P9552140311194241520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A020897 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328505.P9552140311194241520

/-! ## A328505.P11475832023733599779

`record[A032742(A020897(n+3))]`
-/

namespace A328505.P11475832023733599779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A020897 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328505.P11475832023733599779

/-! ## A328505.P11329758712663185434

`record[A003602(A020897(n+1)-1)]`
-/

namespace A328505.P11329758712663185434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A020897 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328505.P11329758712663185434

/-! ## A328505.P16004142356459137327

`A025480(∩[2*n, A020897(n+1)])`
-/

namespace A328505.P16004142356459137327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020897 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A328505.P16004142356459137327

/-! ## A328505.P4221231334482894473

`A056239(p?[A073846(A020897(n+1))])`
-/

namespace A328505.P4221231334482894473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (A020897 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A328505.P4221231334482894473

/-!
# A328506: Iteration of Abelian sandpile model where the n-th matrix expansions occurs. Begins with infinite sand in 1 X 1 matrix.

The programs for A328506, there is no canonical definition to state claims against.
-/

/-! ## A328506.P16159247636060327929

`xor((2*n)², A339088(A316245(n)))`
-/

namespace A328506.P16159247636060327929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((2 * n) ^ 2 : ℤ) (A339088 (A316245 n).toNat)

end

end A328506.P16159247636060327929

/-! ## A328506.P17734291315193597468

`A140206(A301165(n))`
-/

namespace A328506.P17734291315193597468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140206 (A301165 n).toNat

end

end A328506.P17734291315193597468

/-!
# A328507: Number of inversion sequences of length n avoiding the consecutive pattern 101.

The programs for A328507, there is no canonical definition to state claims against.
-/

/-! ## A328507.P2505862128791537045

`A356291(n)+A026741(A000142(n))`
-/

namespace A328507.P2505862128791537045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356291 n + A026741 (A000142 n).toNat

end

end A328507.P2505862128791537045

/-! ## A328507.P7090779939493400765

`A007494(A000142(n))-A003319(n)`
-/

namespace A328507.P7090779939493400765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 (A000142 n).toNat - A003319 n

end

end A328507.P7090779939493400765

/-! ## A328507.P7780830090560048529

`A020915(3*a(n-1)*n)/2` with `a(0)=1`
-/

namespace A328507.P7780830090560048529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A020915 (SequenceMachineLib.roundAway (3 * a (n - 1) * (n : ℚ))).toNat : ℚ) / 2

end

end A328507.P7780830090560048529

/-!
# A328509: Number of non-unimodal sequences of length n covering an initial interval of positive integers.

The programs for A328509, there is no canonical definition to state claims against.
-/

/-! ## A328509.P5880420287324734952

`A226513(∑[n]+n)-ceil((sqrt(2)+2)^n/4)`
-/

namespace A328509.P5880420287324734952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226513 (∑ j ∈ Finset.range (n + 1), f1 j + n) - ⌈(Real.sqrt (2 : ℝ) + 2) ^ n / 4⌉

end

end A328509.P5880420287324734952

/-! ## A328509.P3645435247694936261

`∑{d}[n+1, A006936(#)]-ceil((sqrt(2)+2)^n/4)`
-/

namespace A328509.P3645435247694936261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A006936 d - ⌈(Real.sqrt (2 : ℝ) + 2) ^ n / 4⌉

end

end A328509.P3645435247694936261

/-! ## A328509.P12492588529421868421

`(A000629(n)-A006012(n))/2`
-/

namespace A328509.P12492588529421868421
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000629 n - A006012 n : ℚ) / 2

end

end A328509.P12492588529421868421

/-! ## A328509.P2313795419984946472

`A000670(n)-A183170(A011782(n))`
-/

namespace A328509.P2313795419984946472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000670 n - A183170 (A011782 n).toNat

end

end A328509.P2313795419984946472

/-! ## A328509.P14567006925152000451

`A000670(n)-A332872(n)`
-/

namespace A328509.P14567006925152000451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000670 n - A332872 n

end

end A328509.P14567006925152000451

/-!
# A328510: Smallest number whose divisors have n non-singleton runs.

The programs for A328510, there is no canonical definition to state claims against.
-/

/-! ## A328510.P3450619334624062450

`A194712(A033440(2*n)+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])`
-/

namespace A328510.P3450619334624062450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194712 (SequenceMachineLib.roundAway ((A033440 (2 * n) : ℚ) + (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))).toNat

end

end A328510.P3450619334624062450

/-! ## A328510.P442592223076953810

`A020910(n)*A053166(A001715(n+3))`
-/

namespace A328510.P442592223076953810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020910 n * A053166 (A001715 (n + 3)).toNat

end

end A328510.P442592223076953810

/-!
# A328511: Number of non-singleton runs of divisors of 2n.

The programs for A328511, there is no canonical definition to state claims against.
-/

/-! ## A328511.P5306581356282442905

`A132747(2*(n+1))-A007862(n+1)`
-/

namespace A328511.P5306581356282442905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (2 * (n + 1)) - A007862 (n + 1)

end

end A328511.P5306581356282442905

/-! ## A328511.P9275449272149037327

`A132747(2*(n+1))-A129308(2*(n+1))`
-/

namespace A328511.P9275449272149037327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (2 * (n + 1)) - A129308 (2 * (n + 1))

end

end A328511.P9275449272149037327

/-! ## A328511.P17844725172411281415

`A157129(A134339(n+1))`
-/

namespace A328511.P17844725172411281415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157129 (A134339 (n + 1)).toNat

end

end A328511.P17844725172411281415

/-! ## A328511.P11130147650823259355

`gcd(A051836(n+4), A383814(A281871(n)))`
-/

namespace A328511.P11130147650823259355
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051836 (n + 4)) (A383814 (A281871 n).toNat)

end

end A328511.P11130147650823259355

/-!
# A328512: Number of distinct connected components of the multiset of multisets with MM-number n.

The programs for A328512, there is no canonical definition to state claims against.
-/

/-! ## A328512.P16405522000807259260

`A305079(∏{p}[1+n, #])`
-/

namespace A328512.P16405522000807259260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305079 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A328512.P16405522000807259260

/-! ## A328512.P1441944952302115015

`A305079(n+1)-log2(ceil(xor(n, n+1)/4))`
-/

namespace A328512.P1441944952302115015
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A305079 (n + 1) : ℝ) - Real.logb 2 (⌈(Nat.xor n (n + 1) : ℚ) / 4⌉ : ℝ)

end

end A328512.P1441944952302115015

/-! ## A328512.P810881031847170733

`A327406(n+1)+A000035(n²)`
-/

namespace A328512.P810881031847170733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327406 (n + 1) + A000035 (n ^ 2)

end

end A328512.P810881031847170733

/-! ## A328512.P7675191566230319629

`A001221(A327389(n+1))`
-/

namespace A328512.P7675191566230319629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A327389 (n + 1)).toNat

end

end A328512.P7675191566230319629

/-! ## A328512.P2079499847822241060

`gcd(A001221(n+1), A030046(n))`
-/

namespace A328512.P2079499847822241060
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001221 (n + 1)) (A030046 n)

end

end A328512.P2079499847822241060

/-!
# A328513: Connected squarefree numbers.

The programs for A328513, there is no canonical definition to state claims against.
-/

/-! ## A328513.P8752513014107426771

`record[A327398(1+n)]`
-/

namespace A328513.P8752513014107426771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327398 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328513.P8752513014107426771

/-! ## A328513.P8100371465026234778

`lt[n, A327398(n+1)]+1`
-/

namespace A328513.P8100371465026234778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327398 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A328513.P8100371465026234778

/-! ## A328513.P11357978728707358258

`∪[A318718(1+n), A370304(n)]`
-/

namespace A328513.P11357978728707358258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318718 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370304 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A328513.P11357978728707358258

/-! ## A328513.P11657186824246561152

`record[A007913(n+1)/A305079(n+1)!]`
-/

namespace A328513.P11657186824246561152
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007913 (n + 1) : ℚ) / (Nat.factorial (A305079 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328513.P11657186824246561152

/-! ## A328513.P15150809027169365737

`record[A325314(n+1)/A305079(n+1)!]`
-/

namespace A328513.P15150809027169365737
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325314 (n + 1) : ℚ) / (Nat.factorial (A305079 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328513.P15150809027169365737

/-! ## A328513.P6804531715005718537

`eq[A305079(n+1)!, A183104(n+1)]+1`
-/

namespace A328513.P6804531715005718537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A305079 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183104 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A328513.P6804531715005718537

/-! ## A328513.P16922257222124678787

`lt[(A000005(n+1)-1)/2, A290105(n+1)]+1`
-/

namespace A328513.P16922257222124678787
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) - 1 : ℚ) / 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290105 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A328513.P16922257222124678787

/-! ## A328513.P16602621201949579565

`A318719(n+1)-A000122(A031959(n+1))`
-/

namespace A328513.P16602621201949579565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318719 (n + 1) - A000122 (A031959 (n + 1)).toNat

end

end A328513.P16602621201949579565

/-! ## A328513.P10917905368089572871

`A318719(n+1)-A153587(A318715(n+1))`
-/

namespace A328513.P10917905368089572871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318719 (n + 1) - A153587 (A318715 (n + 1)).toNat

end

end A328513.P10917905368089572871

/-! ## A328513.P17610836510307869301

`∪[A318719(n+1), A164121(A077090(n+5))]`
-/

namespace A328513.P17610836510307869301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318719 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164121 (A077090 (n + 5)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A328513.P17610836510307869301

/-!
# A328514: MM-numbers of connected sets of sets.

The programs for A328514, there is no canonical definition to state claims against.
-/

/-! ## A328514.P15932086038356393161

`∩[A302478(n+1), A328513(n+1)]`
-/

namespace A328514.P15932086038356393161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302478 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328514.P15932086038356393161

/-! ## A328514.P850087494623059052

`∩[A302478(n+1), A318719(n+1)]`
-/

namespace A328514.P850087494623059052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302478 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318719 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328514.P850087494623059052

/-! ## A328514.P6591187372429869003

`∩[A302494(n+1), A318719(n+1)]`
-/

namespace A328514.P6591187372429869003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318719 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328514.P6591187372429869003

/-! ## A328514.P10597484640517026142

`∩[A302494(n+1), A328336(n+1)]`
-/

namespace A328514.P10597484640517026142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328336 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328514.P10597484640517026142

/-! ## A328514.P1909434264289878297

`∩[A302494(n+1), A328513(n+1)]`
-/

namespace A328514.P1909434264289878297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328514.P1909434264289878297

/-!
# A328515: Number of primes in permutations of digits per permutation class of the positive integers ordered by smallest member of this class excluding leading zeros.

The programs for A328515, there is no canonical definition to state claims against.
-/

/-! ## A328515.P12454700215757727314

`A046810(A179239(round(sqrt(n²+1))))`
-/

namespace A328515.P12454700215757727314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046810 (A179239 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat).toNat

end

end A328515.P12454700215757727314

/-! ## A328515.P8201402017650620627

`A065293(A317768(n+1))`
-/

namespace A328515.P8201402017650620627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065293 (A317768 (n + 1)).toNat

end

end A328515.P8201402017650620627

/-! ## A328515.P6669225121507653488

`A365167(A111705(n+1))`
-/

namespace A328515.P6669225121507653488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365167 (A111705 (n + 1)).toNat

end

end A328515.P6669225121507653488

/-! ## A328515.P4473166954213365326

`A387135(A372889(n))`
-/

namespace A328515.P4473166954213365326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387135 (A372889 n).toNat

end

end A328515.P4473166954213365326

/-! ## A328515.P7079744066344368983

`A024316(A144898(n+1))`
-/

namespace A328515.P7079744066344368983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024316 (A144898 (n + 1)).toNat

end

end A328515.P7079744066344368983

/-!
# A328516: a(n) = A039993(A179239(n)).

The programs for A328516, there is no canonical definition to state claims against.
-/

/-! ## A328516.P15501299133229128749

`A039993(A179239(floor(acot(n)+n)))`
-/

namespace A328516.P15501299133229128749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039993 (A179239 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat).toNat

end

end A328516.P15501299133229128749

/-!
# A328517: Primitive sequence underlying A075053.

The programs for A328517, there is no canonical definition to state claims against.
-/

/-! ## A328517.P17189421020696552500

`A075053(A179239(n))`
-/

namespace A328517.P17189421020696552500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075053 (A179239 n).toNat

end

end A328517.P17189421020696552500

/-!
# A328519: Terms in A002182 sorted by their Omega values (their number of prime factors counted with multiplicity).

The programs for A328519, there is no canonical definition to state claims against.
-/

/-! ## A328519.P951359942931026923

`filter[A036035(n), A322586(#)]`
-/

namespace A328519.P951359942931026923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322586 (f1 j).toNat = 1) n)

end

end A328519.P951359942931026923

/-! ## A328519.P13328932972503169336

`filter[A057335(n), A322586(#)]`
-/

namespace A328519.P13328932972503169336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057335 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322586 (f1 j).toNat = 1) n)

end

end A328519.P13328932972503169336

/-! ## A328519.P13321249168206012159

`filter[A059901(n), A322586(#)]`
-/

namespace A328519.P13321249168206012159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059901 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322586 (f1 j).toNat = 1) n)

end

end A328519.P13321249168206012159

/-! ## A328519.P12063690967071618754

`filter[A063008(n), A322586(#)]`
-/

namespace A328519.P12063690967071618754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322586 (f1 j).toNat = 1) n)

end

end A328519.P12063690967071618754

/-! ## A328519.P1011199033197972666

`filter[A087443(n), A322586(#)]`
-/

namespace A328519.P1011199033197972666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322586 (f1 j).toNat = 1) n)

end

end A328519.P1011199033197972666

/-!
# A328520: GCD of terms in A002182 that have n prime factors counted with multiplicity.

The programs for A328520, there is no canonical definition to state claims against.
-/

/-! ## A328520.P18041121805832873736

`A276528(∏[A112543(n+1)!])`
-/

namespace A328520.P18041121805832873736
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A112543 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276528 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A328520.P18041121805832873736

/-! ## A328520.P3818860477340790435

`gcd(A046523(A002805(n+1)), A052849(n))`
-/

namespace A328520.P3818860477340790435
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A046523 (A002805 (n + 1)).toNat) (A052849 n)

end

end A328520.P3818860477340790435

/-! ## A328520.P18260647733873410318

`lcm(A063886(n), A278235(A001791(n)))`
-/

namespace A328520.P18260647733873410318
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A063886 n) (A278235 (A001791 n).toNat)

end

end A328520.P18260647733873410318

/-!
# A328521: Smallest highly composite number that has n prime factors counted with multiplicity.

The programs for A328521, there is no canonical definition to state claims against.
-/

/-! ## A328521.P1455150027496186080

`A002182(A330748(n))`
-/

namespace A328521.P1455150027496186080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002182 (A330748 n).toNat

end

end A328521.P1455150027496186080

/-! ## A328521.P3604412055965581315

`A108951(A330743(n))`
-/

namespace A328521.P3604412055965581315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108951 (A330743 n).toNat

end

end A328521.P3604412055965581315

/-! ## A328521.P7731298903129365938

`or(A135372(A330748(n)), A319797(n+1))-1`
-/

namespace A328521.P7731298903129365938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A135372 (A330748 n).toNat) (A319797 (n + 1)) - 1

end

end A328521.P7731298903129365938

/-! ## A328521.P3112221539041035056

`A133411(A329900(A108951(n+1)))`
-/

namespace A328521.P3112221539041035056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133411 (A329900 (A108951 (n + 1)).toNat).toNat

end

end A328521.P3112221539041035056

/-!
# A328522: Largest highly composite number that has n prime factors counted with multiplicity.

The programs for A328522, there is no canonical definition to state claims against.
-/

/-! ## A328522.P1498427362762017401

`A328519(∑[A328518(n)])`
-/

namespace A328522.P1498427362762017401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328518 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328519 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A328522.P1498427362762017401

/-! ## A328522.P9649105213449582106

`∏[A006530(record[A309121(n+3)])]`
-/

namespace A328522.P9649105213449582106
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309121 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A328522.P9649105213449582106

/-! ## A328522.P4822838418695410324

`record[gcd(A339430(n), A351500(n+1))]`
-/

namespace A328522.P4822838418695410324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A339430 n) (A351500 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328522.P4822838418695410324

/-! ## A328522.P1226041130606295324

`record[A351500(A010054(3*(n+1))+n)]`
-/

namespace A328522.P1226041130606295324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351500 (A010054 (3 * (n + 1)) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328522.P1226041130606295324

/-! ## A328522.P1204168226005324432

`∏[A006530(record[A329288(n+1)])]`
-/

namespace A328522.P1204168226005324432
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329288 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A328522.P1204168226005324432

/-!
# A328523: a(n) = number of terms in A002182 that are of the form A002182(n)/p for some prime p|n.

The programs for A328523, there is no canonical definition to state claims against.
-/

/-! ## A328523.P13362672175033216593

`A001222(or(A099802(n+1), A129455(n)))`
-/

namespace A328523.P13362672175033216593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (Int.lor (A099802 (n + 1)) (A129455 n)).toNat

end

end A328523.P13362672175033216593

/-!
# A328524: T(n,k) is the k-th smallest least integer of prime signatures for partitions of n into distinct parts; triangle T(n,k), n>=0, 1<=k<=A000009(n), read by rows.

The programs for A328524, there is no canonical definition to state claims against.
-/

/-! ## A328524.P10643116578995333479

`filter[A036035(n), A351564(#)]`
-/

namespace A328524.P10643116578995333479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351564 (f1 j).toNat = 1) n)

end

end A328524.P10643116578995333479

/-! ## A328524.P7087374469022767554

`filter[A059901(n), A351564(#)]`
-/

namespace A328524.P7087374469022767554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059901 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351564 (f1 j).toNat = 1) n)

end

end A328524.P7087374469022767554

/-! ## A328524.P11368691677052900599

`filter[A063008(n), A351564(#)]`
-/

namespace A328524.P11368691677052900599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063008 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351564 (f1 j).toNat = 1) n)

end

end A328524.P11368691677052900599

/-! ## A328524.P8974964050783547216

`filter[A087443(n), A351564(#)]`
-/

namespace A328524.P8974964050783547216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351564 (f1 j).toNat = 1) n)

end

end A328524.P8974964050783547216

/-!
# A328525: Numbers k such that (k-1)*k*(k+1) = (k-1)*(1+u) = k*(1+v) = (k+1)*(1+w) with primes u, v, w.

The programs for A328525, there is no canonical definition to state claims against.
-/

/-! ## A328525.P15274732817607776788

`∩[A028870(n+1), A081944(n+1)]`
-/

namespace A328525.P15274732817607776788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028870 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081944 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328525.P15274732817607776788

/-! ## A328525.P10936287004035795781

`∩[A081944(n+1), A089623(n+1)+1]`
-/

namespace A328525.P10936287004035795781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081944 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089623 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328525.P10936287004035795781

/-! ## A328525.P5997152327021780369

`∩[A081944(n+1), record[A308085(n+1)+1+n]]`
-/

namespace A328525.P5997152327021780369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081944 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308085 (n + 1) + 1 + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328525.P5997152327021780369

/-! ## A328525.P17400579267440514173

`∩[A081944(n+1), A020725(A089623(n+1))]`
-/

namespace A328525.P17400579267440514173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081944 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A089623 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328525.P17400579267440514173

/-!
# A328526: Number of regions in an equilateral triangle "frame" of size n.

The programs for A328526, there is no canonical definition to state claims against.
-/

/-! ## A328526.P2536313349948243186

`A267415(A002559(2*n+1)+A002117(n+1))`
-/

namespace A328526.P2536313349948243186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267415 (A002559 (2 * n + 1) + A002117 (n + 1)).toNat

end

end A328526.P2536313349948243186

/-!
# A328527: G.f. = Phi^2, where Phi = g.f. for A028930.

The programs for A328527, there is no canonical definition to state claims against.
-/

/-! ## A328527.P6832634868635897344

`∑{#}[n, A028930(#)*A028930(n-#)]`
-/

namespace A328527.P6832634868635897344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A028930 k * A028930 (n - k)

end

end A328527.P6832634868635897344

/-!
# A328529: G.f. = Phi^4, where Phi = g.f. for A028930.

The programs for A328529, there is no canonical definition to state claims against.
-/

/-! ## A328529.P648804024068868741

`∑{#}[n, A328527(#)*A328527(n-#)]`
-/

namespace A328529.P648804024068868741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A328527 k * A328527 (n - k)

end

end A328529.P648804024068868741

/-! ## A328529.P4086476093942807966

`A014457(lcm(5, A002793(n)))`
-/

namespace A328529.P4086476093942807966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014457 (Int.lcm 5 (A002793 n))

end

end A328529.P4086476093942807966

/-! ## A328529.P1087549308586957879

`and(A160162((n+1)²), A299337(n))`
-/

namespace A328529.P1087549308586957879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A160162 ((n + 1) ^ 2)) (A299337 n)

end

end A328529.P1087549308586957879

/-!
# A328531: G.f. = Phi^6, where Phi = g.f. for A028930.

The programs for A328531, there is no canonical definition to state claims against.
-/

/-! ## A328531.P2963815269161380961

`∑{#}[n, A328528(#)*A328528(n-#)]`
-/

namespace A328531.P2963815269161380961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A328528 k * A328528 (n - k)

end

end A328531.P2963815269161380961

/-! ## A328531.P8245186133936084126

`abs((n-1)*A007733(A400339(n)))`
-/

namespace A328531.P8245186133936084126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((n : ℤ) - 1) * A007733 (A400339 n).toNat|

end

end A328531.P8245186133936084126

/-!
# A328532: G.f. = Phi^5*F, where Phi = g.f. for A028930, F = g.f. for A028959.

The programs for A328532, there is no canonical definition to state claims against.
-/

/-! ## A328532.P188046643124578052

`∏{e}[(n+22)*a(n-1), #+1]` with `a(0)=0, a(1)=2`
-/

namespace A328532.P188046643124578052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  (n + 22) * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)

end

end A328532.P188046643124578052

/-! ## A328532.P7896411710172424803

`A328514(2^n+1)-1`
-/

namespace A328532.P7896411710172424803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328514 (2 ^ n + 1) - 1

end

end A328532.P7896411710172424803

/-!
# A328533: G.f. = Phi^4*F^2, where Phi = g.f. for A028930, F = g.f. for A028959.

The programs for A328533, there is no canonical definition to state claims against.
-/

/-! ## A328533.P13700369025130110743

`A325795(floor(sqrt(A055582(n))))`
-/

namespace A328533.P13700369025130110743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325795 (Int.sqrt (A055582 n)).toNat

end

end A328533.P13700369025130110743

/-! ## A328533.P12990888963236092986

`(n+1)*A070319(A001339(n))`
-/

namespace A328533.P12990888963236092986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A070319 (A001339 n).toNat

end

end A328533.P12990888963236092986

/-!
# A328534: G.f. = Phi^3*F^3, where Phi = g.f. for A028930, F = g.f. for A028959.

The programs for A328534, there is no canonical definition to state claims against.
-/

/-! ## A328534.P12901876484895193618

`A176060(n)+A000005(A037541(n+1))`
-/

namespace A328534.P12901876484895193618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176060 n + A000005 (A037541 (n + 1)).toNat

end

end A328534.P12901876484895193618

/-! ## A328534.P13807788175765187559

`and(A220227(n+1), A220230(A029618(2*n)))`
-/

namespace A328534.P13807788175765187559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A220227 (n + 1)) (A220230 (A029618 (2 * n)).toNat)

end

end A328534.P13807788175765187559

/-!
# A328535: G.f. = Phi^2*F^4, where Phi = g.f. for A028930, F = g.f. for A028959.

The programs for A328535, there is no canonical definition to state claims against.
-/

/-! ## A328535.P10164521798496833760

`record[A308191(n)-A226526(n+1)]`
-/

namespace A328535.P10164521798496833760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308191 n - A226526 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328535.P10164521798496833760

/-! ## A328535.P14099586572624355416

`A004275(A322048(n+1)^A248909(n+1))`
-/

namespace A328535.P14099586572624355416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (SequenceMachineLib.roundAway ((A322048 (n + 1) : ℚ) ^ (A248909 (n + 1) : ℤ))).toNat

end

end A328535.P14099586572624355416

/-!
# A328536: G.f. = Phi*F^5, where Phi = g.f. for A028930, F = g.f. for A028959.

The programs for A328536, there is no canonical definition to state claims against.
-/

/-! ## A328536.P9180088494932472102

`A068499(A000005(12^n))`
-/

namespace A328536.P9180088494932472102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068499 (A000005 (12 ^ n)).toNat

end

end A328536.P9180088494932472102

/-!
# A328538: Second members of a list of seven pairs connected with parity of sums of partition numbers in arithmetic progressions.

The programs for A328538, there is no canonical definition to state claims against.
-/

/-! ## A328538.P611272723031122087

`A162691(comp[6*n])`
-/

namespace A328538.P611272723031122087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162691 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A328538.P611272723031122087

/-! ## A328538.P18311125126065478876

`record[4*A289272(n+1)]`
-/

namespace A328538.P18311125126065478876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A289272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328538.P18311125126065478876

/-! ## A328538.P12567093014532398402

`record[4*A289815(n+1)]`
-/

namespace A328538.P12567093014532398402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A289815 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328538.P12567093014532398402

/-!
# A328539: Number of broken 1-diamond partitions of n.

The programs for A328539, there is no canonical definition to state claims against.
-/

/-! ## A328539.P6270529132321038195

`∑[record[A240059(A278149(n+1))]]`
-/

namespace A328539.P6270529132321038195
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240059 (A278149 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A328539.P6270529132321038195

/-! ## A328539.P17088477071933606197

`∑[A240059(2*n+1)%A240051(n+2)]`
-/

namespace A328539.P17088477071933606197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A240059 (2 * n + 1)) (A240051 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A328539.P17088477071933606197

/-! ## A328539.P15631402530820813726

`record[A144558(n)%A120937(n)]`
-/

namespace A328539.P15631402530820813726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A144558 n) (A120937 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328539.P15631402530820813726

/-! ## A328539.P6699700444925221560

`record[A144558(A066508(n+1)-A123577(n))]`
-/

namespace A328539.P6699700444925221560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144558 (A066508 (n + 1) - A123577 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328539.P6699700444925221560

/-! ## A328539.P7365058720859446054

`∑[A240059(2*n+1)+A000007(A297350(n+3))]`
-/

namespace A328539.P7365058720859446054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240059 (2 * n + 1) + A000007 (A297350 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A328539.P7365058720859446054

/-!
# A328540: Number of broken 2-diamond partitions of n.

The programs for A328540, there is no canonical definition to state claims against.
-/

/-! ## A328540.P18417472511829893536

`∑[A398096(n)]-A123577(A002572(n+2))`
-/

namespace A328540.P18417472511829893536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398096 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A123577 (A002572 (n + 2)).toNat

end

end A328540.P18417472511829893536

/-! ## A328540.P10065728517268636315

`A157271(Δ[record[A258040(n)]])`
-/

namespace A328540.P10065728517268636315
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258040 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (f1 (n + 1) - f1 n).toNat

end

end A328540.P10065728517268636315

/-!
# A328541: Number of broken 3-diamond partitions of n.

The programs for A328541, there is no canonical definition to state claims against.
-/

/-! ## A328541.P8419745029338174729

`A182818(n)+A178798(A006128(n))`
-/

namespace A328541.P8419745029338174729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182818 n + A178798 (A006128 n).toNat

end

end A328541.P8419745029338174729

/-! ## A328541.P7452622900290876793

`A182818(n)+A178798(A006522(n))`
-/

namespace A328541.P7452622900290876793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182818 n + A178798 (A006522 n).toNat

end

end A328541.P7452622900290876793

/-! ## A328541.P8013353532926454165

`A182818(n)-A055641(A000088(n))`
-/

namespace A328541.P8013353532926454165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182818 n - A055641 (A000088 n).toNat

end

end A328541.P8013353532926454165

/-! ## A328541.P3108747129250335858

`A182818(n)-A086077(A182821(n))`
-/

namespace A328541.P3108747129250335858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182818 n - A086077 (A182821 n).toNat

end

end A328541.P3108747129250335858

/-!
# A328542: Number of 4 dots bracelet partitions of n.

The programs for A328542, there is no canonical definition to state claims against.
-/

/-! ## A328542.P5316271475477019451

`A142150(lcm(A013632(n), A210063(2*n+1)))`
-/

namespace A328542.P5316271475477019451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (Int.lcm (A013632 n) (A210063 (2 * n + 1)))

end

end A328542.P5316271475477019451

/-! ## A328542.P13568682874754134501

`A187154(2*n+1)/A043529(A018009(n+4))`
-/

namespace A328542.P13568682874754134501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187154 (2 * n + 1) : ℚ) / (A043529 (A018009 (n + 4)).toNat : ℚ)

end

end A328542.P13568682874754134501

/-! ## A328542.P6359252991826694706

`A065033(lcm(A124010(n+1), A187154(2*n+1)))`
-/

namespace A328542.P6359252991826694706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (Int.lcm (A124010 (n + 1)) (A187154 (2 * n + 1)))

end

end A328542.P6359252991826694706

/-!
# A328543: Number of 5 dots bracelet partitions of n.

The programs for A328543, there is no canonical definition to state claims against.
-/

/-! ## A328543.P1892667348041062533

`A054899(Δ[A341223(n+5)])+1`
-/

namespace A328543.P1892667348041062533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341223 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054899 (f1 (n + 1) - f1 n).toNat + 1

end

end A328543.P1892667348041062533

/-! ## A328543.P16936712779323394549

`∑[∑[A120836(A058695(n))]]`
-/

namespace A328543.P16936712779323394549
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120836 (A058695 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A328543.P16936712779323394549

/-!
# A328544: Numbers k such that k multiplied by any of its digits contains k as a substring.

The programs for A328544, there is no canonical definition to state claims against.
-/

/-! ## A328544.P12565663758224884901

`A010785(A326806(n+1))`
-/

namespace A328544.P12565663758224884901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010785 (A326806 (n + 1)).toNat

end

end A328544.P12565663758224884901

/-! ## A328544.P14281962978287281564

`∩[A308262(n+1), A010785(n)]`
-/

namespace A328544.P14281962978287281564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308262 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010785 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328544.P14281962978287281564

/-! ## A328544.P1887859157691691786

`∩[A328095(n+1), A049872(n)]`
-/

namespace A328544.P1887859157691691786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328095 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049872 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328544.P1887859157691691786

/-! ## A328544.P12319108743232160346

`∩[A049872(n), A344555(n+1)]`
-/

namespace A328544.P12319108743232160346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049872 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344555 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328544.P12319108743232160346

/-! ## A328544.P6850824762876995783

`∩[A055645(n), A344555(n+1)]`
-/

namespace A328544.P6850824762876995783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055645 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344555 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328544.P6850824762876995783

/-!
# A328545: Number of 11-regular partitions of n (no part is a multiple of 11).

The programs for A328545, there is no canonical definition to state claims against.
-/

/-! ## A328545.P2213924658287347591

`A124094(A056000(n+7)-1)`
-/

namespace A328545.P2213924658287347591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124094 (A056000 (n + 7) - 1).toNat

end

end A328545.P2213924658287347591

/-! ## A328545.P5767393143073596774

`A286653(eq[10, A025581(n)])`
-/

namespace A328545.P5767393143073596774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286653 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A328545.P5767393143073596774

/-!
# A328546: Number of 12-regular partitions of n (no part is a multiple of 12).

The programs for A328546, there is no canonical definition to state claims against.
-/

/-! ## A328546.P4035634945993633898

`A286653(eq[11, A025581(n)])`
-/

namespace A328546.P4035634945993633898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286653 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A328546.P4035634945993633898

/-! ## A328546.P527778259506639960

`A347577(A055648(n))`
-/

namespace A328546.P527778259506639960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347577 ((A055648 n).toNat + 55)

end

end A328546.P527778259506639960

/-! ## A328546.P2669151083741977340

`A325856(A004885(n+1))`
-/

namespace A328546.P2669151083741977340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325856 (A004885 (n + 1)).toNat

end

end A328546.P2669151083741977340

/-!
# A328547: Number of 3-regular bipartitions of n.

The programs for A328547, there is no canonical definition to state claims against.
-/

/-! ## A328547.P9869063324176955483

`record[ceil(A112156(n)/3)]`
-/

namespace A328547.P9869063324176955483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A112156 n : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328547.P9869063324176955483

/-! ## A328547.P16033469382201131218

`A112156(3*n+1)/3`
-/

namespace A328547.P16033469382201131218
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112156 (3 * n + 1) : ℚ) / 3

end

end A328547.P16033469382201131218

/-! ## A328547.P11898784526279613732

`record[A112156(A061800(n))/3]`
-/

namespace A328547.P11898784526279613732
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112156 (A061800 n).toNat : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328547.P11898784526279613732

/-! ## A328547.P7602181913635340710

`record[A112156(A052938(n))/3]`
-/

namespace A328547.P7602181913635340710
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112156 (A052938 n).toNat : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328547.P7602181913635340710

/-! ## A328547.P6564610006459933846

`record[A112156(A008619(n))/3]`
-/

namespace A328547.P6564610006459933846
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112156 (A008619 n).toNat : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328547.P6564610006459933846

/-! ## A328547.P17263922799488834944

`∑{#}[n, A000726(#)*A000726(n-#)]`
-/

namespace A328547.P17263922799488834944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000726 k * A000726 (n - k)

end

end A328547.P17263922799488834944

/-!
# A328548: Number of 6-regular bipartitions of n.

The programs for A328548, there is no canonical definition to state claims against.
-/

/-! ## A328548.P4707660612659647339

`∑{#}[n, A219601(#)*A219601(n-#)]`
-/

namespace A328548.P4707660612659647339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A219601 k * A219601 (n - k)

end

end A328548.P4707660612659647339

/-! ## A328548.P1813189228595316767

`A263348(n)+A192174(A228986(n+1))`
-/

namespace A328548.P1813189228595316767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263348 n + A192174 (A228986 (n + 1)).toNat

end

end A328548.P1813189228595316767

/-! ## A328548.P448792991208265992

`A263348(A087051(n))`
-/

namespace A328548.P448792991208265992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263348 (A087051 n).toNat

end

end A328548.P448792991208265992

/-! ## A328548.P17446086877686487822

`A160461(n)+A011707(A140431(n))`
-/

namespace A328548.P17446086877686487822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160461 n + A011707 (A140431 n).toNat

end

end A328548.P17446086877686487822

/-!
# A328549: 1, together with the numbers that are simultaneously superior highly composite (A002201), colossally abundant (A004490), deeply composite (A095848), and miserable average divisor numbers (A263572).

The programs for A328549, there is no canonical definition to state claims against.
-/

/-! ## A328549.P12721141830248804642

`∏{e}[2^n, A004490(#)]`
-/

namespace A328549.P12721141830248804642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A004490 (Nat.factorization (f1 n) p)

end

end A328549.P12721141830248804642

/-! ## A328549.P13131628282176620027

`∏{e}[2^n, A224078(#)]`
-/

namespace A328549.P13131628282176620027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A224078 (Nat.factorization (f1 n) p)

end

end A328549.P13131628282176620027

/-! ## A328549.P11689913432960313136

`A002201(T(-4, T(n-1,k+1))+n)` with `a(0)=1`
-/

namespace A328549.P11689913432960313136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002201 (SequenceMachineLib.triAt a (-4) (SequenceMachineLib.triUpRight a n) + (n : ℤ)).toNat

end

end A328549.P11689913432960313136

/-! ## A328549.P13792420113052175131

`a(n-1)*A000705(n)` with `a(0)=1`
-/

namespace A328549.P13792420113052175131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A000705 n

end

end A328549.P13792420113052175131

/-!
# A328550: a(n) is the least prime p such that the next prime after p with the same last digit as p is p+10*n.

The programs for A328550, there is no canonical definition to state claims against.
-/

/-! ## A328550.P3712137353251304771

`A087713(A001579(n))`
-/

namespace A328550.P3712137353251304771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087713 (A001579 n).toNat

end

end A328550.P3712137353251304771

/-!
# A328554: Coefficients in Göttsche's universal power series B_1(q) arising from enumeration of d-nodal curves in a linear system of dimension d on an algebraic surface.

The programs for A328554, there is no canonical definition to state claims against.
-/

/-! ## A328554.P8496819479433989830

`A246128(A375664(n))-A213233(n)`
-/

namespace A328554.P8496819479433989830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246128 (A375664 n).toNat - A213233 n

end

end A328554.P8496819479433989830

/-!
# A328555: Coefficients in Göttsche's universal power series B_2(q) arising from enumeration of d-nodal curves in a linear system of dimension d on an algebraic surface.

The programs for A328555, there is no canonical definition to state claims against.
-/

/-! ## A328555.P15627200216648289837

`A193561(2*n+1)-A193593(A113227(n))`
-/

namespace A328555.P15627200216648289837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193561 (2 * n + 1) - A193593 (A113227 n).toNat

end

end A328555.P15627200216648289837

/-!
# A328557: Arithmetic numbers (A003601) that are not squares (A000290).

The programs for A328557, the canonical program `A328557.P7299042485217628868` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328557 has offset 1).

The definition of A328557 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A328557.P7299042485217628868

`comp[∪[A049642(1+n), n²]]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A328557

/-- `comp[∪[A049642(1+n), n²]]` -/
def P7299042485217628868.Spec : Prop :=
  ∀ n, (P7299042485217628868.a n : ℤ) = A328557 (n + 1)

theorem P7299042485217628868.correct : P7299042485217628868.Spec := by
  intro n
  simp only [A328557, Nat.add_sub_cancel]

end A328557

/-! ## A328557.P1212483157876669514

`comp[∪[A328559(1+n), n²]]`
-/

namespace A328557.P1212483157876669514
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328559 (1 + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A328557.P1212483157876669514

namespace A328557

/-- `comp[∪[A328559(1+n), n²]]` -/
def P1212483157876669514.Spec : Prop :=
  ∀ n, (P1212483157876669514.a n : ℤ) = A328557 (n + 1)

end A328557

/-! ## A328557.P14388565233578082411

`filter[A003601(1+n), A049240(#)]`
-/

namespace A328557.P14388565233578082411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049240 (f1 j).toNat = 1) n)

end

end A328557.P14388565233578082411

namespace A328557

/-- `filter[A003601(1+n), A049240(#)]` -/
def P14388565233578082411.Spec : Prop :=
  ∀ n, P14388565233578082411.a n = A328557 (n + 1)

end A328557

/-! ## A328557.P11729230225982715228

`filter[A028983(n+1), A176801(#)]`
-/

namespace A328557.P11729230225982715228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028983 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A176801 (f1 j).toNat = 1) n)

end

end A328557.P11729230225982715228

namespace A328557

/-- `filter[A028983(n+1), A176801(#)]` -/
def P11729230225982715228.Spec : Prop :=
  ∀ n, P11729230225982715228.a n = A328557 (n + 1)

end A328557

/-! ## A328557.P6255331352445222280

`filter[A028983(n+1), A245656(#)]`
-/

namespace A328557.P6255331352445222280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028983 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A328557.P6255331352445222280

namespace A328557

/-- `filter[A028983(n+1), A245656(#)]` -/
def P6255331352445222280.Spec : Prop :=
  ∀ n, P6255331352445222280.a n = A328557 (n + 1)

end A328557

/-! ## A328557.P18232249414015254209

`filter[A000037(n+1), A245656(#)]`
-/

namespace A328557.P18232249414015254209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A328557.P18232249414015254209

namespace A328557

/-- `filter[A000037(n+1), A245656(#)]` -/
def P18232249414015254209.Spec : Prop :=
  ∀ n, P18232249414015254209.a n = A328557 (n + 1)

end A328557

/-! ## A328557.P10456389908807836810

`filter[A164514(n+2), A245656(#)]`
-/

namespace A328557.P10456389908807836810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164514 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A328557.P10456389908807836810

namespace A328557

/-- `filter[A164514(n+2), A245656(#)]` -/
def P10456389908807836810.Spec : Prop :=
  ∀ n, P10456389908807836810.a n = A328557 (n + 1)

end A328557

/-! ## A328557.P16236659318565540361

`∩[A000037(n+1), A003601(n+1)]`
-/

namespace A328557.P16236659318565540361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328557.P16236659318565540361

namespace A328557

/-- `∩[A000037(n+1), A003601(n+1)]` -/
def P16236659318565540361.Spec : Prop :=
  ∀ n, (P16236659318565540361.a n : ℤ) = A328557 (n + 1)

end A328557

/-! ## A328557.P7695680788442051604

`filter[A386267(n+1), A245656(#)]`
-/

namespace A328557.P7695680788442051604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386267 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A328557.P7695680788442051604

namespace A328557

/-- `filter[A386267(n+1), A245656(#)]` -/
def P7695680788442051604.Spec : Prop :=
  ∀ n, P7695680788442051604.a n = A328557 (n + 1)

end A328557

/-! ## A328557.P2900247120582811495

`filter[A003601(n+1), A267635(#)]`
-/

namespace A328557.P2900247120582811495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267635 (f1 j).toNat = 1) n)

end

end A328557.P2900247120582811495

namespace A328557

/-- `filter[A003601(n+1), A267635(#)]` -/
def P2900247120582811495.Spec : Prop :=
  ∀ n, P2900247120582811495.a n = A328557 (n + 1)

end A328557

/-! ## A328557.P2937041391609373352

`filter[A137442(2*(n+1)), A245656(#)]`
-/

namespace A328557.P2937041391609373352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137442 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A245656 (f1 j).toNat = 1) n)

end

end A328557.P2937041391609373352

namespace A328557

/-- `filter[A137442(2*(n+1)), A245656(#)]` -/
def P2937041391609373352.Spec : Prop :=
  ∀ n, P2937041391609373352.a n = A328557 (n + 1)

end A328557

/-!
# A328558: Squares (A000290) that are not arithmetic numbers (A003601).

The programs for A328558, there is no canonical definition to state claims against.
-/

/-! ## A328558.P11833869858723433473

`∩[A328953(1+n), n²]`
-/

namespace A328558.P11833869858723433473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328953 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A328558.P11833869858723433473

/-! ## A328558.P15542333853850635340

`∩[n^2, A328953(n+1)]`
-/

namespace A328558.P15542333853850635340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328953 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328558.P15542333853850635340

/-! ## A328558.P6137589581396143715

`filter[A328953(n+1), A145377(#)]`
-/

namespace A328558.P6137589581396143715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328953 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A145377 (f1 j).toNat = 1) n)

end

end A328558.P6137589581396143715

/-! ## A328558.P8011341716303411116

`∩[A049642(n+1), n²]`
-/

namespace A328558.P8011341716303411116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049642 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A328558.P8011341716303411116

/-! ## A328558.P2236447659040126753

`∩[A328945(n+1), n²]`
-/

namespace A328558.P2236447659040126753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328945 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A328558.P2236447659040126753

/-! ## A328558.P5688448914525961811

`∩[A342106(n+1), n²]`
-/

namespace A328558.P5688448914525961811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342106 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A328558.P5688448914525961811

/-! ## A328558.P17689590843698092668

`∩[A000290(n), A049642(n+1)]`
-/

namespace A328558.P17689590843698092668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049642 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328558.P17689590843698092668

/-! ## A328558.P9944006333881915211

`∩[A000290(n), A328945(n+1)]`
-/

namespace A328558.P9944006333881915211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328558.P9944006333881915211

/-! ## A328558.P6417634206877484120

`∩[A000290(n), A342106(n+1)]`
-/

namespace A328558.P6417634206877484120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342106 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328558.P6417634206877484120

/-! ## A328558.P4226816759429454761

`∩[A181385(n), A342106(n+1)]`
-/

namespace A328558.P4226816759429454761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181385 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342106 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328558.P4226816759429454761

/-! ## A328558.P1354031476012716632

`∩[A034793(n+1), A342106(n+1)]`
-/

namespace A328558.P1354031476012716632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342106 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328558.P1354031476012716632

/-! ## A328558.P14979579083278308583

`∩[A089237(n+1), A342106(n+1)]`
-/

namespace A328558.P14979579083278308583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089237 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342106 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328558.P14979579083278308583

/-!
# A328559: Numbers m that are neither arithmetic (A003601) nor squares (A000290).

The programs for A328559, the canonical program `A328559.P13268494517545878443` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328559 has offset 1).

The definition of A328559 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9810 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A328559.P13268494517545878443

`filter[A049642(1+n), A049240(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A328559

/-- `filter[A049642(1+n), A049240(#)]` -/
def P13268494517545878443.Spec : Prop :=
  ∀ n, P13268494517545878443.a n = A328559 (n + 1)

theorem P13268494517545878443.correct : P13268494517545878443.Spec := by
  intro n
  simp only [A328559, Nat.add_sub_cancel]

end A328559

/-! ## A328559.P2599538530878739620

`∩[A000037(n+1), A049642(n+1)]`
-/

namespace A328559.P2599538530878739620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049642 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328559.P2599538530878739620

namespace A328559

/-- `∩[A000037(n+1), A049642(n+1)]` -/
def P2599538530878739620.Spec : Prop :=
  ∀ n, (P2599538530878739620.a n : ℤ) = A328559 (n + 1)

end A328559

/-! ## A328559.P17377394481758913831

`∩[A049642(n+1), A164514(n+1)]`
-/

namespace A328559.P17377394481758913831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049642 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328559.P17377394481758913831

namespace A328559

/-- `∩[A049642(n+1), A164514(n+1)]` -/
def P17377394481758913831.Spec : Prop :=
  ∀ n, (P17377394481758913831.a n : ℤ) = A328559 (n + 1)

end A328559

/-! ## A328559.P3619738607652259277

`filter[A049642(n+1), A267594(#)]`
-/

namespace A328559.P3619738607652259277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049642 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267594 (f1 j).toNat = 1) n)

end

end A328559.P3619738607652259277

namespace A328559

/-- `filter[A049642(n+1), A267594(#)]` -/
def P3619738607652259277.Spec : Prop :=
  ∀ n, P3619738607652259277.a n = A328559 (n + 1)

end A328559

/-! ## A328559.P17179339701368380962

`filter[A049642(n+1), A267635(#)]`
-/

namespace A328559.P17179339701368380962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049642 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267635 (f1 j).toNat = 1) n)

end

end A328559.P17179339701368380962

namespace A328559

/-- `filter[A049642(n+1), A267635(#)]` -/
def P17179339701368380962.Spec : Prop :=
  ∀ n, P17179339701368380962.a n = A328559 (n + 1)

end A328559

/-! ## A328559.P7152965321484067545

`eq[char[A003601(n+1)], A000122(n)]`
-/

namespace A328559.P7152965321484067545
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003601 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A328559.P7152965321484067545

namespace A328559

/-- `eq[char[A003601(n+1)], A000122(n)]` -/
def P7152965321484067545.Spec : Prop :=
  ∀ n, (P7152965321484067545.a n : ℤ) = A328559 (n + 1)

end A328559

/-! ## A328559.P3847582936674146099

`eq[a(A286628(n))-3, A010052(n)]` with `a(0)=3, a(1)=2`
-/

namespace A328559.P3847582936674146099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 2] fun n f1 =>
  f1 (A286628 n).toNat - 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328559.P3847582936674146099

namespace A328559

/-- `eq[a(A286628(n))-3, A010052(n)]` -/
def P3847582936674146099.Spec : Prop :=
  ∀ n, (P3847582936674146099.a n : ℤ) = A328559 (n + 1)

end A328559

/-! ## A328559.P6256483765275727076

`eq[A000122(n), A245656(A233583(n+1))]`
-/

namespace A328559.P6256483765275727076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245656 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328559.P6256483765275727076

namespace A328559

/-- `eq[A000122(n), A245656(A233583(n+1))]` -/
def P6256483765275727076.Spec : Prop :=
  ∀ n, (P6256483765275727076.a n : ℤ) = A328559 (n + 1)

end A328559

/-! ## A328559.P11556579814273807858

`eq[A002448(n), A245656(A233583(n+1))]`
-/

namespace A328559.P11556579814273807858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002448 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245656 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328559.P11556579814273807858

namespace A328559

/-- `eq[A002448(n), A245656(A233583(n+1))]` -/
def P11556579814273807858.Spec : Prop :=
  ∀ n, (P11556579814273807858.a n : ℤ) = A328559 (n + 1)

end A328559

/-!
# A328560: Numbers whose product of digits is a power of 10.

The programs for A328560, there is no canonical definition to state claims against.
-/

/-! ## A328560.P8104476017499112041

`eq[1, A128212(n+1)]+1`
-/

namespace A328560.P8104476017499112041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128212 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A328560.P8104476017499112041

/-! ## A328560.P10087676984966567565

`eq[1, A003132(A007954(n))]`
-/

namespace A328560.P10087676984966567565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328560.P10087676984966567565

/-! ## A328560.P15993723686041143796

`eq[2, A007953(A007954(n)+1)]`
-/

namespace A328560.P15993723686041143796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A007954 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328560.P15993723686041143796

/-! ## A328560.P9009036069570615364

`eq[2, A326746(2*A007954(n))]`
-/

namespace A328560.P9009036069570615364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326746 (2 * A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328560.P9009036069570615364

/-! ## A328560.P7989313956177576646

`eq[1, A007953(n-A070565(n))]`
-/

namespace A328560.P7989313956177576646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 ((n : ℤ) - A070565 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328560.P7989313956177576646

/-!
# A328562: Unitary weird numbers (A064114) that are not weird numbers (A006037).

The programs for A328562, there is no canonical definition to state claims against.
-/

/-! ## A328562.P13562760144083227639

`filter[A064114(n+1), A355447(#)]`
-/

namespace A328562.P13562760144083227639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A328562.P13562760144083227639

/-! ## A328562.P7106565000096972978

`filter[A064114(n+1), A359466(#)]`
-/

namespace A328562.P7106565000096972978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A328562.P7106565000096972978

/-! ## A328562.P14425599082147143871

`filter[A064114(n+1), A359467(#)]`
-/

namespace A328562.P14425599082147143871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359467 (f1 j).toNat = 1) n)

end

end A328562.P14425599082147143871

/-! ## A328562.P7636648361983404000

`filter[A064114(n+1), A359469(#)]`
-/

namespace A328562.P7636648361983404000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064114 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359469 (f1 j).toNat = 1) n)

end

end A328562.P7636648361983404000

/-!
# A328564: a(n) is the sum of the elements of the set A_n = {(n-k) AND k, k = 0..n} (where AND denotes the bitwise AND operator).

The programs for A328564, there is no canonical definition to state claims against.
-/

/-! ## A328564.P6572065685548892323

`A073642(A264977(A152046(n)))`
-/

namespace A328564.P6572065685548892323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073642 (A264977 (A152046 n).toNat).toNat

end

end A328564.P6572065685548892323

/-!
# A328565: a(n) is the sum of the elements of the set X_n = {(n-k) XOR k, k = 0..n} (where XOR denotes the bitwise XOR operator).

The programs for A328565, there is no canonical definition to state claims against.
-/

/-! ## A328565.P14647189769627481639

`A073642(A168081(n))`
-/

namespace A328565.P14647189769627481639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073642 (A168081 n).toNat

end

end A328565.P14647189769627481639

/-!
# A328567: a(n) is the smallest positive integer divisible by n such that it is possible to strike out a digit from its binary expansion (apart from trailing zeros) so that the resulting number is nonzero and divisible by n.

The programs for A328567, the canonical program `A328567.P8941545944545941635` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328567 has offset 1).

The definition of A328567 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8192 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A328567.P765706992339903941

`(n+1)*(4*A082908(n)-1)`
-/

namespace A328567.P765706992339903941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (4 * A082908 n - 1)

end

end A328567.P765706992339903941

namespace A328567

/-- `(n+1)*(4*A082908(n)-1)` -/
def P765706992339903941.Spec : Prop :=
  ∀ n, P765706992339903941.a n = A328567 (n + 1)

end A328567

/-! ## A328567.P8941545944545941635

`2*lcm(n+1, A062383(n+1))-(n+1)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A328567

/-- `2*lcm(n+1, A062383(n+1))-(n+1)` -/
def P8941545944545941635.Spec : Prop :=
  ∀ n, P8941545944545941635.a n = A328567 (n + 1)

theorem P8941545944545941635.correct : P8941545944545941635.Spec := by
  intro n
  simp only [A328567, Nat.add_sub_cancel]

end A328567

/-! ## A328567.P10905520210405913447

`(n+1)*A000203(A307313(n+1))`
-/

namespace A328567.P10905520210405913447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000203 (A307313 (n + 1)).toNat

end

end A328567.P10905520210405913447

namespace A328567

/-- `(n+1)*A000203(A307313(n+1))` -/
def P10905520210405913447.Spec : Prop :=
  ∀ n, P10905520210405913447.a n = A328567 (n + 1)

end A328567

/-! ## A328567.P10899600907268720028

`(n+1)*A000225(A070940(n+1)+1)`
-/

namespace A328567.P10899600907268720028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000225 (A070940 (n + 1) + 1).toNat

end

end A328567.P10899600907268720028

namespace A328567

/-- `(n+1)*A000225(A070940(n+1)+1)` -/
def P10899600907268720028.Spec : Prop :=
  ∀ n, P10899600907268720028.a n = A328567 (n + 1)

end A328567

/-! ## A328567.P12259305824830114203

`(n+1)*(A010078(A000265(n+1)+1)+A000265(n+1))`
-/

namespace A328567.P12259305824830114203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A010078 (A000265 (n + 1) + 1).toNat + A000265 (n + 1))

end

end A328567.P12259305824830114203

namespace A328567

/-- `(n+1)*(A010078(A000265(n+1)+1)+A000265(n+1))` -/
def P12259305824830114203.Spec : Prop :=
  ∀ n, P12259305824830114203.a n = A328567 (n + 1)

end A328567

/-! ## A328567.P823080974704353284

`lcm(n+1, A062383(A062383(n+1)))-(n+1)`
-/

namespace A328567.P823080974704353284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A062383 (A062383 (n + 1)).toNat) : ℤ) - (n + 1 : ℤ)

end

end A328567.P823080974704353284

namespace A328567

/-- `lcm(n+1, A062383(A062383(n+1)))-(n+1)` -/
def P823080974704353284.Spec : Prop :=
  ∀ n, P823080974704353284.a n = A328567 (n + 1)

end A328567

/-! ## A328567.P13526222894385800685

`(n+1)*A003817(2*A000265(n+1))`
-/

namespace A328567.P13526222894385800685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A003817 (2 * A000265 (n + 1)).toNat

end

end A328567.P13526222894385800685

namespace A328567

/-- `(n+1)*A003817(2*A000265(n+1))` -/
def P13526222894385800685.Spec : Prop :=
  ∀ n, P13526222894385800685.a n = A328567 (n + 1)

end A328567

/-! ## A328567.P6506141135827368267

`(n+1)*A105670(A076877(A030101(n+1)))`
-/

namespace A328567.P6506141135827368267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A105670 (A076877 (A030101 (n + 1)).toNat).toNat

end

end A328567.P6506141135827368267

namespace A328567

/-- `(n+1)*A105670(A076877(A030101(n+1)))` -/
def P6506141135827368267.Spec : Prop :=
  ∀ n, P6506141135827368267.a n = A328567 (n + 1)

end A328567

/-!
# A328568: Irregular triangle read by rows; for n >= 0, the n-th row corresponds to the elements of the set {(n-k) XOR k, k = 0..n}, in ascending order (where XOR denotes the bitwise XOR operator).

The programs for A328568, the canonical program `A328568.P3353613045222164027` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328568 has offset 0).

The definition of A328568 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1259 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A328568.P3353613045222164027

`A003987(eq[n, A286099(n)])`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A328568

/-- `A003987(eq[n, A286099(n)])` -/
def P3353613045222164027.Spec : Prop :=
  ∀ n, P3353613045222164027.a n = A328568 n

theorem P3353613045222164027.correct : P3353613045222164027.Spec := by
  intro n
  simp only [A328568]

end A328568

/-! ## A328568.P4804279670517164911

`A049581(eq[n, A286099(n)])`
-/

namespace A328568.P4804279670517164911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286099 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049581 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A328568.P4804279670517164911

namespace A328568

/-- `A049581(eq[n, A286099(n)])` -/
def P4804279670517164911.Spec : Prop :=
  ∀ n, P4804279670517164911.a n = A328568 n

end A328568

/-!
# A328569: Exponent of least prime factor in A276086(A276086(n)), where A276086 converts the primorial base expansion of n into its prime product form.

The programs for A328569, the canonical program `A328569.P6381173214456657883` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328569 has offset 0).

The definition of A328569 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276088, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A328569.P6381173214456657883

`A276088(A276086(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A328569

/-- `A276088(A276086(n))` -/
def P6381173214456657883.Spec : Prop :=
  ∀ n, P6381173214456657883.a n = A328569 n

theorem P6381173214456657883.correct : P6381173214456657883.Spec := by
  intro n
  simp only [A328569]

end A328569

/-! ## A328569.P17241327980148108623

`(A328572(n)*A328573(n))%A326810(n)`
-/

namespace A328569.P17241327980148108623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328572 n * A328573 n) (A326810 n)

end

end A328569.P17241327980148108623

namespace A328569

/-- `(A328572(n)*A328573(n))%A326810(n)` -/
def P17241327980148108623.Spec : Prop :=
  ∀ n, P17241327980148108623.a n = A328569 n

end A328569

/-! ## A328569.P15079043939831620432

`(A276086(n)/A328580(n))%A326810(n)`
-/

namespace A328569.P15079043939831620432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A276086 n : ℚ) / (A328580 n : ℚ))) (A326810 n)

end

end A328569.P15079043939831620432

namespace A328569

/-- `(A276086(n)/A328580(n))%A326810(n)` -/
def P15079043939831620432.Spec : Prop :=
  ∀ n, P15079043939831620432.a n = A328569 n

end A328569

/-! ## A328569.P14824246082134010361

`A328475(n)%A326810(n)`
-/

namespace A328569.P14824246082134010361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328475 n) (A326810 n)

end

end A328569.P14824246082134010361

namespace A328569

/-- `A328475(n)%A326810(n)` -/
def P14824246082134010361.Spec : Prop :=
  ∀ n, P14824246082134010361.a n = A328569 n

end A328569

/-! ## A328569.P5894787226309339573

`A328475(A063196(n+1))%A328571(A328580(n))`
-/

namespace A328569.P5894787226309339573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328475 (A063196 (n + 1)).toNat) (A328571 (A328580 n).toNat)

end

end A328569.P5894787226309339573

namespace A328569

/-- `A328475(A063196(n+1))%A328571(A328580(n))` -/
def P5894787226309339573.Spec : Prop :=
  ∀ n, P5894787226309339573.a n = A328569 n

end A328569

/-! ## A328569.P1926125054471900225

`val(A276087(n), A326810(n))`
-/

namespace A328569.P1926125054471900225
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A276087 n).toNat (A326810 n).toNat

end

end A328569.P1926125054471900225

namespace A328569

/-- `val(A276087(n), A326810(n))` -/
def P1926125054471900225.Spec : Prop :=
  ∀ n, (P1926125054471900225.a n : ℤ) = A328569 n

end A328569

/-! ## A328569.P8372975756062150979

`val(A276087(n), A020639(A328613(n)))`
-/

namespace A328569.P8372975756062150979
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A276087 n).toNat (A020639 (A328613 n).toNat).toNat

end

end A328569.P8372975756062150979

namespace A328569

/-- `val(A276087(n), A020639(A328613(n)))` -/
def P8372975756062150979.Spec : Prop :=
  ∀ n, (P8372975756062150979.a n : ℤ) = A328569 n

end A328569

/-! ## A328569.P8849826995107785966

`A111701(A328475(n))%A053669(A328580(n))`
-/

namespace A328569.P8849826995107785966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A111701 (A328475 n).toNat) (A053669 (A328580 n).toNat)

end

end A328569.P8849826995107785966

namespace A328569

/-- `A111701(A328475(n))%A053669(A328580(n))` -/
def P8849826995107785966.Spec : Prop :=
  ∀ n, P8849826995107785966.a n = A328569 n

end A328569

/-!
# A328570: Index of the least significant zero digit in the primorial base expansion of n, when the rightmost digit is in the position 1.

The programs for A328570, the canonical program `A328570.P10584659979539038631` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328570 has offset 0).

The definition of A328570 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A328570.P10584659979539038631

`A000720(A326810(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A328570

/-- `A000720(A326810(n))` -/
def P10584659979539038631.Spec : Prop :=
  ∀ n, P10584659979539038631.a n = A328570 n

theorem P10584659979539038631.correct : P10584659979539038631.Spec := by
  intro n
  simp only [A328570]

end A328570

/-! ## A328570.P15193327986878993425

`A257993(A276086(n))`
-/

namespace A328570.P15193327986878993425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257993 (A276086 n).toNat

end

end A328570.P15193327986878993425

namespace A328570

/-- `A257993(A276086(n))` -/
def P15193327986878993425.Spec : Prop :=
  ∀ n, P15193327986878993425.a n = A328570 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15193327986878993425.correct : P15193327986878993425.Spec := by
  sequence_tactic Tactics.offset_window_closers [A328570] [A328570.P15193327986878993425.a, A328570.P10584659979539038631.a] []

end A328570

/-! ## A328570.P1607623882806085720

`A055396(A276087(n))`
-/

namespace A328570.P1607623882806085720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A276087 n).toNat

end

end A328570.P1607623882806085720

namespace A328570

/-- `A055396(A276087(n))` -/
def P1607623882806085720.Spec : Prop :=
  ∀ n, P1607623882806085720.a n = A328570 n

end A328570

/-! ## A328570.P1210799126669413979

`∑{e}[A328580(n), #]+1`
-/

namespace A328570.P1210799126669413979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328580 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p + 1

end

end A328570.P1210799126669413979

namespace A328570

/-- `∑{e}[A328580(n), #]+1` -/
def P1210799126669413979.Spec : Prop :=
  ∀ n, (P1210799126669413979.a n : ℤ) = A328570 n

end A328570

/-! ## A328570.P15686495482557100824

`ceil(root((A326810(n)-1)², 3))`
-/

namespace A328570.P15686495482557100824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A326810 n - 1) ^ 2 : ℝ) ^ (1 / (3 : ℝ))⌉

end

end A328570.P15686495482557100824

namespace A328570

/-- `ceil(root((A326810(n)-1)², 3))` -/
def P15686495482557100824.Spec : Prop :=
  ∀ n, P15686495482557100824.a n = A328570 n

end A328570

/-! ## A328570.P1189258979038591377

`A000006(A326810(n))`
-/

namespace A328570.P1189258979038591377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (A326810 n).toNat

end

end A328570.P1189258979038591377

namespace A328570

/-- `A000006(A326810(n))` -/
def P1189258979038591377.Spec : Prop :=
  ∀ n, P1189258979038591377.a n = A328570 n

end A328570

/-! ## A328570.P8272247336518925966

`A001511(A401928(n))`
-/

namespace A328570.P8272247336518925966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A401928 n).toNat

end

end A328570.P8272247336518925966

namespace A328570

/-- `A001511(A401928(n))` -/
def P8272247336518925966.Spec : Prop :=
  ∀ n, P8272247336518925966.a n = A328570 n

end A328570

/-! ## A328570.P9400641981612603335

`A001221(A328580(n))+1`
-/

namespace A328570.P9400641981612603335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A328580 n).toNat + 1

end

end A328570.P9400641981612603335

namespace A328570

/-- `A001221(A328580(n))+1` -/
def P9400641981612603335.Spec : Prop :=
  ∀ n, P9400641981612603335.a n = A328570 n

end A328570

/-! ## A328570.P16485037532466951917

`A001222(2*A328580(n))`
-/

namespace A328570.P16485037532466951917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (2 * A328580 n).toNat

end

end A328570.P16485037532466951917

namespace A328570

/-- `A001222(2*A328580(n))` -/
def P16485037532466951917.Spec : Prop :=
  ∀ n, P16485037532466951917.a n = A328570 n

end A328570

/-! ## A328570.P41694222488912144

`A326840(2*A326810(n))`
-/

namespace A328570.P41694222488912144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326840 (2 * A326810 n).toNat

end

end A328570.P41694222488912144

namespace A328570

/-- `A326840(2*A326810(n))` -/
def P41694222488912144.Spec : Prop :=
  ∀ n, P41694222488912144.a n = A328570 n

end A328570

/-! ## A328570.P1027029766489458255

`A325355(3*A326810(n))`
-/

namespace A328570.P1027029766489458255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325355 (3 * A326810 n).toNat

end

end A328570.P1027029766489458255

namespace A328570

/-- `A325355(3*A326810(n))` -/
def P1027029766489458255.Spec : Prop :=
  ∀ n, P1027029766489458255.a n = A328570 n

end A328570

/-! ## A328570.P18412314327275999815

`A000005(A000005(A328580(n)))`
-/

namespace A328570.P18412314327275999815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A000005 (A328580 n).toNat).toNat

end

end A328570.P18412314327275999815

namespace A328570

/-- `A000005(A000005(A328580(n)))` -/
def P18412314327275999815.Spec : Prop :=
  ∀ n, P18412314327275999815.a n = A328570 n

end A328570

/-! ## A328570.P8018564668495846496

`A005086(A328580(n))`
-/

namespace A328570.P8018564668495846496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005086 (A328580 n).toNat

end

end A328570.P8018564668495846496

namespace A328570

/-- `A005086(A328580(n))` -/
def P8018564668495846496.Spec : Prop :=
  ∀ n, P8018564668495846496.a n = A328570 n

end A328570

/-! ## A328570.P18284645601394516525

`A339012(2*A328580(n)-1)`
-/

namespace A328570.P18284645601394516525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339012 (2 * A328580 n - 1).toNat

end

end A328570.P18284645601394516525

namespace A328570

/-- `A339012(2*A328580(n)-1)` -/
def P18284645601394516525.Spec : Prop :=
  ∀ n, P18284645601394516525.a n = A328570 n

end A328570

/-!
# A328571: Primorial base expansion of n converted into its prime product form, but with all nonzero digits replaced by 1's: a(n) = A007947(A276086(n)).

The programs for A328571, the canonical program `A328571.P17428060287857329180` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328571 has offset 0).

The definition of A328571 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A007947(A276086(n))` (program `A328571.P17428060287857329180`, by `A328571.P17428060287857329180.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A328571.P6821298350951900465

`A276086(n)/A328572(n)`
-/

namespace A328571.P6821298350951900465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) / (A328572 n : ℚ)

end

end A328571.P6821298350951900465

namespace A328571

/-- `A276086(n)/A328572(n)` -/
def P6821298350951900465.Spec : Prop :=
  ∀ n, P6821298350951900465.a n = (A328571 n : ℚ)

end A328571

/-! ## A328571.P17428060287857329180

`A007947(A276086(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A328571

/-- `A007947(A276086(n))` -/
def P17428060287857329180.Spec : Prop :=
  ∀ n, P17428060287857329180.a n = A328571 n

theorem P17428060287857329180.correct : P17428060287857329180.Spec := by
  intro n
  simp only [A328571]

end A328571

/-! ## A328571.P9260151500079286667

`A083346(A276086(n))`
-/

namespace A328571.P9260151500079286667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083346 (A276086 n).toNat

end

end A328571.P9260151500079286667

namespace A328571

/-- `A083346(A276086(n))` -/
def P9260151500079286667.Spec : Prop :=
  ∀ n, P9260151500079286667.a n = A328571 n

end A328571

/-! ## A328571.P11196540514169900287

`A276086(n-A328842(n))`
-/

namespace A328571.P11196540514169900287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 ((n : ℤ) - A328842 n).toNat

end

end A328571.P11196540514169900287

namespace A328571

/-- `A276086(n-A328842(n))` -/
def P11196540514169900287.Spec : Prop :=
  ∀ n, P11196540514169900287.a n = A328571 n

end A328571

/-! ## A328571.P14168176299756919046

`A346101(n-A328842(n))`
-/

namespace A328571.P14168176299756919046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346101 ((n : ℤ) - A328842 n).toNat

end

end A328571.P14168176299756919046

namespace A328571

/-- `A346101(n-A328842(n))` -/
def P14168176299756919046.Spec : Prop :=
  ∀ n, P14168176299756919046.a n = A328571 n

end A328571

/-! ## A328571.P1352970880096428405

`A328573(n)*A328580(n)`
-/

namespace A328571.P1352970880096428405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328573 n * A328580 n

end

end A328571.P1352970880096428405

namespace A328571

/-- `A328573(n)*A328580(n)` -/
def P1352970880096428405.Spec : Prop :=
  ∀ n, P1352970880096428405.a n = A328571 n

end A328571

/-! ## A328571.P14776124444207372349

`gcd(A288813(n+1), A346101(n))`
-/

namespace A328571.P14776124444207372349
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A288813 (n + 1)) (A346101 n)

end

end A328571.P14776124444207372349

namespace A328571

/-- `gcd(A288813(n+1), A346101(n))` -/
def P14776124444207372349.Spec : Prop :=
  ∀ n, (P14776124444207372349.a n : ℤ) = A328571 n

end A328571

/-! ## A328571.P9915644941840290195

`A276086(n)/A276086(A328842(n))`
-/

namespace A328571.P9915644941840290195
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) / (A276086 (A328842 n).toNat : ℚ)

end

end A328571.P9915644941840290195

namespace A328571

/-- `A276086(n)/A276086(A328842(n))` -/
def P9915644941840290195.Spec : Prop :=
  ∀ n, P9915644941840290195.a n = (A328571 n : ℚ)

end A328571

/-! ## A328571.P2048395265461111813

`(A327860(n)-A342016(n))/A328572(n)`
-/

namespace A328571.P2048395265461111813
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327860 n - A342016 n : ℚ) / (A328572 n : ℚ)

end

end A328571.P2048395265461111813

namespace A328571

/-- `(A327860(n)-A342016(n))/A328572(n)` -/
def P2048395265461111813.Spec : Prop :=
  ∀ n, P2048395265461111813.a n = (A328571 n : ℚ)

end A328571

/-! ## A328571.P7145719763534834459

`A342002(n)-A342016(n)/A328572(n)`
-/

namespace A328571.P7145719763534834459
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A342002 n : ℚ) - (A342016 n : ℚ) / (A328572 n : ℚ)

end

end A328571.P7145719763534834459

namespace A328571

/-- `A342002(n)-A342016(n)/A328572(n)` -/
def P7145719763534834459.Spec : Prop :=
  ∀ n, P7145719763534834459.a n = (A328571 n : ℚ)

end A328571

/-! ## A328571.P4060322367228244554

`A276086(n)/gcd(A276086(n), A327860(n))`
-/

namespace A328571.P4060322367228244554
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) / (Int.gcd (A276086 n) (A327860 n) : ℚ)

end

end A328571.P4060322367228244554

namespace A328571

/-- `A276086(n)/gcd(A276086(n), A327860(n))` -/
def P4060322367228244554.Spec : Prop :=
  ∀ n, P4060322367228244554.a n = (A328571 n : ℚ)

end A328571

/-! ## A328571.P15604600599071269201

`(A276086(n)-A328476(n))*A328573(n)`
-/

namespace A328571.P15604600599071269201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A276086 n - A328476 n) * A328573 n

end

end A328571.P15604600599071269201

namespace A328571

/-- `(A276086(n)-A328476(n))*A328573(n)` -/
def P15604600599071269201.Spec : Prop :=
  ∀ n, P15604600599071269201.a n = A328571 n

end A328571

/-! ## A328571.P17925207213272544487

`A276086(n)/A328475(n)*A328573(n)`
-/

namespace A328571.P17925207213272544487
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) / (A328475 n : ℚ) * (A328573 n : ℚ)

end

end A328571.P17925207213272544487

namespace A328571

/-- `A276086(n)/A328475(n)*A328573(n)` -/
def P17925207213272544487.Spec : Prop :=
  ∀ n, P17925207213272544487.a n = (A328571 n : ℚ)

end A328571

/-! ## A328571.P17212364593329683529

`A328475(n)/A328572(n)*A328580(n)`
-/

namespace A328571.P17212364593329683529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328475 n : ℚ) / (A328572 n : ℚ) * (A328580 n : ℚ)

end

end A328571.P17212364593329683529

namespace A328571

/-- `A328475(n)/A328572(n)*A328580(n)` -/
def P17212364593329683529.Spec : Prop :=
  ∀ n, P17212364593329683529.a n = (A328571 n : ℚ)

end A328571

/-! ## A328571.P1341040010346116539

`gcd(A288813(n+1), A328627(n))`
-/

namespace A328571.P1341040010346116539
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A288813 (n + 1)) (A328627 n)

end

end A328571.P1341040010346116539

namespace A328571

/-- `gcd(A288813(n+1), A328627(n))` -/
def P1341040010346116539.Spec : Prop :=
  ∀ n, (P1341040010346116539.a n : ℤ) = A328571 n

end A328571

/-! ## A328571.P7792595214974248427

`A328624(n)/A328572(A328625(n))`
-/

namespace A328571.P7792595214974248427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328624 n : ℚ) / (A328572 (A328625 n).toNat : ℚ)

end

end A328571.P7792595214974248427

namespace A328571

/-- `A328624(n)/A328572(A328625(n))` -/
def P7792595214974248427.Spec : Prop :=
  ∀ n, P7792595214974248427.a n = (A328571 n : ℚ)

end A328571

/-! ## A328571.P2807330254879874171

`gcd(A346102(n), A374785(n+1))`
-/

namespace A328571.P2807330254879874171
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A346102 n) (A374785 (n + 1))

end

end A328571.P2807330254879874171

namespace A328571

/-- `gcd(A346102(n), A374785(n+1))` -/
def P2807330254879874171.Spec : Prop :=
  ∀ n, (P2807330254879874171.a n : ℤ) = A328571 n

end A328571

/-! ## A328571.P15235023628411880613

`gcd(A129499(n+1), A328624(n))`
-/

namespace A328571.P15235023628411880613
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A129499 (n + 1)) (A328624 n)

end

end A328571.P15235023628411880613

namespace A328571

/-- `gcd(A129499(n+1), A328624(n))` -/
def P15235023628411880613.Spec : Prop :=
  ∀ n, (P15235023628411880613.a n : ℤ) = A328571 n

end A328571

/-! ## A328571.P89222470839205433

`gcd(A034386(n+1), A276086(n))`
-/

namespace A328571.P89222470839205433
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A034386 (n + 1)) (A276086 n)

end

end A328571.P89222470839205433

namespace A328571

/-- `gcd(A034386(n+1), A276086(n))` -/
def P89222470839205433.Spec : Prop :=
  ∀ n, (P89222470839205433.a n : ℤ) = A328571 n

end A328571

/-! ## A328571.P3406804907241098452

`gcd(A128040(n+1), A328624(n))`
-/

namespace A328571.P3406804907241098452
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A128040 (n + 1)) (A328624 n)

end

end A328571.P3406804907241098452

namespace A328571

/-- `gcd(A128040(n+1), A328624(n))` -/
def P3406804907241098452.Spec : Prop :=
  ∀ n, (P3406804907241098452.a n : ℤ) = A328571 n

end A328571

/-!
# A328572: Primorial base expansion of n converted into its prime product form, but with 1 subtracted from all nonzero digits: a(n) = A003557(A276086(n)).

The programs for A328572, the canonical program `A328572.P15995132229035641312` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328572 has offset 0).

The definition of A328572 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A003557(A276086(n))` (program `A328572.P15995132229035641312`, by `A328572.P15995132229035641312.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A328572.P8585431959010708627

`A276086(n)/A328571(n)`
-/

namespace A328572.P8585431959010708627
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) / (A328571 n : ℚ)

end

end A328572.P8585431959010708627

namespace A328572

/-- `A276086(n)/A328571(n)` -/
def P8585431959010708627.Spec : Prop :=
  ∀ n, P8585431959010708627.a n = (A328572 n : ℚ)

end A328572

/-! ## A328572.P11900893572450239380

`gcd(A276086(n), A327860(n))`
-/

namespace A328572.P11900893572450239380
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A276086 n) (A327860 n)

end

end A328572.P11900893572450239380

namespace A328572

/-- `gcd(A276086(n), A327860(n))` -/
def P11900893572450239380.Spec : Prop :=
  ∀ n, (P11900893572450239380.a n : ℤ) = A328572 n

end A328572

/-! ## A328572.P961088023590892967

`A328475(n)/A328573(n)`
-/

namespace A328572.P961088023590892967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328475 n : ℚ) / (A328573 n : ℚ)

end

end A328572.P961088023590892967

namespace A328572

/-- `A328475(n)/A328573(n)` -/
def P961088023590892967.Spec : Prop :=
  ∀ n, P961088023590892967.a n = (A328572 n : ℚ)

end A328572

/-! ## A328572.P15995132229035641312

`A003557(A276086(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A328572

/-- `A003557(A276086(n))` -/
def P15995132229035641312.Spec : Prop :=
  ∀ n, P15995132229035641312.a n = A328572 n

theorem P15995132229035641312.correct : P15995132229035641312.Spec := by
  intro n
  simp only [A328572]

end A328572

/-! ## A328572.P14074293701618780042

`A085731(A276086(n))`
-/

namespace A328572.P14074293701618780042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085731 (A276086 n).toNat

end

end A328572.P14074293701618780042

namespace A328572

/-- `A085731(A276086(n))` -/
def P14074293701618780042.Spec : Prop :=
  ∀ n, P14074293701618780042.a n = A328572 n

end A328572

/-! ## A328572.P7240817481944096448

`A328575(or(1, n))`
-/

namespace A328572.P7240817481944096448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328575 (Nat.lor 1 n)

end

end A328572.P7240817481944096448

namespace A328572

/-- `A328575(or(1, n))` -/
def P7240817481944096448.Spec : Prop :=
  ∀ n, P7240817481944096448.a n = A328572 n

end A328572

/-! ## A328572.P13032265260692705449

`A276086(A328842(n))`
-/

namespace A328572.P13032265260692705449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (A328842 n).toNat

end

end A328572.P13032265260692705449

namespace A328572

/-- `A276086(A328842(n))` -/
def P13032265260692705449.Spec : Prop :=
  ∀ n, P13032265260692705449.a n = A328572 n

end A328572

/-! ## A328572.P5535891643404482443

`gcd(A324895(n), A329029(n))`
-/

namespace A328572.P5535891643404482443
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A324895 n) (A329029 n)

end

end A328572.P5535891643404482443

namespace A328572

/-- `gcd(A324895(n), A329029(n))` -/
def P5535891643404482443.Spec : Prop :=
  ∀ n, (P5535891643404482443.a n : ℤ) = A328572 n

end A328572

/-! ## A328572.P18430267405200025337

`gcd(A342016(n), A346469(n))`
-/

namespace A328572.P18430267405200025337
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A342016 n) (A346469 n)

end

end A328572.P18430267405200025337

namespace A328572

/-- `gcd(A342016(n), A346469(n))` -/
def P18430267405200025337.Spec : Prop :=
  ∀ n, (P18430267405200025337.a n : ℤ) = A328572 n

end A328572

/-! ## A328572.P6749473620338702401

`(A328844(n)+A328843(n))/A328571(n)`
-/

namespace A328572.P6749473620338702401
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328844 n + A328843 n : ℚ) / (A328571 n : ℚ)

end

end A328572.P6749473620338702401

namespace A328572

/-- `(A328844(n)+A328843(n))/A328571(n)` -/
def P6749473620338702401.Spec : Prop :=
  ∀ n, P6749473620338702401.a n = (A328572 n : ℚ)

end A328572

/-! ## A328572.P2175029828790755799

`A276086(n)/(A328573(n)*A328580(n))`
-/

namespace A328572.P2175029828790755799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) / (A328573 n * A328580 n : ℚ)

end

end A328572.P2175029828790755799

namespace A328572

/-- `A276086(n)/(A328573(n)*A328580(n))` -/
def P2175029828790755799.Spec : Prop :=
  ∀ n, P2175029828790755799.a n = (A328572 n : ℚ)

end A328572

/-! ## A328572.P15846090943120755046

`max(A328575(n), A328575(n+1))`
-/

namespace A328572.P15846090943120755046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A328575 n) (A328575 (n + 1))

end

end A328572.P15846090943120755046

namespace A328572

/-- `max(A328575(n), A328575(n+1))` -/
def P15846090943120755046.Spec : Prop :=
  ∀ n, P15846090943120755046.a n = A328572 n

end A328572

/-! ## A328572.P5228291738170004581

`A328475(n-A328841(n))`
-/

namespace A328572.P5228291738170004581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328475 ((n : ℤ) - A328841 n).toNat

end

end A328572.P5228291738170004581

namespace A328572

/-- `A328475(n-A328841(n))` -/
def P5228291738170004581.Spec : Prop :=
  ∀ n, P5228291738170004581.a n = A328572 n

end A328572

/-! ## A328572.P17223411020440836438

`gcd(A328475(n), A342015(n))`
-/

namespace A328572.P17223411020440836438
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A328475 n) (A342015 n)

end

end A328572.P17223411020440836438

namespace A328572

/-- `gcd(A328475(n), A342015(n))` -/
def P17223411020440836438.Spec : Prop :=
  ∀ n, (P17223411020440836438.a n : ℤ) = A328572 n

end A328572

/-! ## A328572.P8841315529412297362

`A328475(n)/A328571(n)*A328580(n)`
-/

namespace A328572.P8841315529412297362
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328475 n : ℚ) / (A328571 n : ℚ) * (A328580 n : ℚ)

end

end A328572.P8841315529412297362

namespace A328572

/-- `A328475(n)/A328571(n)*A328580(n)` -/
def P8841315529412297362.Spec : Prop :=
  ∀ n, P8841315529412297362.a n = (A328572 n : ℚ)

end A328572

/-!
# A328573: a(n) = A328475(n) / A328572(n).

The programs for A328573, the canonical program `A328573.P4824241628964118144` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328573 has offset 0).

The definition of A328573 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A328573.P4824241628964118144

`A328475(n)/A328572(n)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A328573

/-- `A328475(n)/A328572(n)` -/
def P4824241628964118144.Spec : Prop :=
  ∀ n, P4824241628964118144.a n = (A328573 n : ℚ)

end A328573

/-! ## A328573.P4150138993717627476

`A328475(n-A328842(n))`
-/

namespace A328573.P4150138993717627476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328475 ((n : ℤ) - A328842 n).toNat

end

end A328573.P4150138993717627476

namespace A328573

/-- `A328475(n-A328842(n))` -/
def P4150138993717627476.Spec : Prop :=
  ∀ n, P4150138993717627476.a n = A328573 n

end A328573

/-! ## A328573.P7529494850651562674

`A328571(n)/A328580(n)`
-/

namespace A328573.P7529494850651562674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328571 n : ℚ) / (A328580 n : ℚ)

end

end A328573.P7529494850651562674

namespace A328573

/-- `A328571(n)/A328580(n)` -/
def P7529494850651562674.Spec : Prop :=
  ∀ n, P7529494850651562674.a n = (A328573 n : ℚ)

end A328573

/-! ## A328573.P14381414266981694605

`A276086(n)/(A328572(n)*A328580(n))`
-/

namespace A328573.P14381414266981694605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) / (A328572 n * A328580 n : ℚ)

end

end A328573.P14381414266981694605

namespace A328573

/-- `A276086(n)/(A328572(n)*A328580(n))` -/
def P14381414266981694605.Spec : Prop :=
  ∀ n, P14381414266981694605.a n = (A328573 n : ℚ)

end A328573

/-! ## A328573.P1986540782591876804

`A328475(n)/A328475(A328842(n))`
-/

namespace A328573.P1986540782591876804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328475 n : ℚ) / (A328475 (A328842 n).toNat : ℚ)

end

end A328573.P1986540782591876804

namespace A328573

/-- `A328475(n)/A328475(A328842(n))` -/
def P1986540782591876804.Spec : Prop :=
  ∀ n, P1986540782591876804.a n = (A328573 n : ℚ)

end A328573

/-! ## A328573.P15837017032599924386

`A328475(n)/gcd(A328475(n), A342015(n))`
-/

namespace A328573.P15837017032599924386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328475 n : ℚ) / (Int.gcd (A328475 n) (A342015 n) : ℚ)

end

end A328573.P15837017032599924386

namespace A328573

/-- `A328475(n)/gcd(A328475(n), A342015(n))` -/
def P15837017032599924386.Spec : Prop :=
  ∀ n, P15837017032599924386.a n = (A328573 n : ℚ)

end A328573

/-! ## A328573.P9001734367521109576

`A111701(A328571(n))`
-/

namespace A328573.P9001734367521109576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111701 (A328571 n).toNat

end

end A328573.P9001734367521109576

namespace A328573

/-- `A111701(A328571(n))` -/
def P9001734367521109576.Spec : Prop :=
  ∀ n, P9001734367521109576.a n = A328573 n

end A328573

/-! ## A328573.P397464968302044333

`A328571(n)/A328479(A276086(n))`
-/

namespace A328573.P397464968302044333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328571 n : ℚ) / (A328479 (A276086 n).toNat : ℚ)

end

end A328573.P397464968302044333

namespace A328573

/-- `A328571(n)/A328479(A276086(n))` -/
def P397464968302044333.Spec : Prop :=
  ∀ n, P397464968302044333.a n = (A328573 n : ℚ)

end A328573

/-!
# A328574: a(1) = 0, and, for n >= 2, numbers n whose primorial base expansion doesn't contain any nonleading zeros.

The programs for A328574, the canonical program `A328574.P8235392012786303733` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328574 has offset 1).

The definition of A328574 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6348 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A328574.P8235392012786303733

`eq[0, A328620(n)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A328574

/-- `eq[0, A328620(n)]` -/
def P8235392012786303733.Spec : Prop :=
  ∀ n, (P8235392012786303733.a n : ℤ) = A328574 (n + 1)

theorem P8235392012786303733.correct : P8235392012786303733.Spec := by
  intro n
  simp only [A328574, Nat.add_sub_cancel]

end A328574

/-! ## A328574.P6924681252319612495

`eq[1, A328573(n)]`
-/

namespace A328574.P6924681252319612495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328573 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328574.P6924681252319612495

namespace A328574

/-- `eq[1, A328573(n)]` -/
def P6924681252319612495.Spec : Prop :=
  ∀ n, (P6924681252319612495.a n : ℤ) = A328574 (n + 1)

end A328574

/-! ## A328574.P12015229296530117245

`eq[1, A328612(n)]`
-/

namespace A328574.P12015229296530117245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328612 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328574.P12015229296530117245

namespace A328574

/-- `eq[1, A328612(n)]` -/
def P12015229296530117245.Spec : Prop :=
  ∀ n, (P12015229296530117245.a n : ℤ) = A328574 (n + 1)

end A328574

/-! ## A328574.P11197767439173252700

`record[n%(A328571(n)/A328573(n))]`
-/

namespace A328574.P11197767439173252700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (SequenceMachineLib.roundAway ((A328571 n : ℚ) / (A328573 n : ℚ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328574.P11197767439173252700

namespace A328574

/-- `record[n%(A328571(n)/A328573(n))]` -/
def P11197767439173252700.Spec : Prop :=
  ∀ n, P11197767439173252700.a n = A328574 (n + 1)

end A328574

/-! ## A328574.P11850708595232482233

`lt[A328573(n), root(2, A000005(n+1))]`
-/

namespace A328574.P11850708595232482233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328573 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (1 / (A000005 (n + 1) : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A328574.P11850708595232482233

namespace A328574

/-- `lt[A328573(n), root(2, A000005(n+1))]` -/
def P11850708595232482233.Spec : Prop :=
  ∀ n, (P11850708595232482233.a n : ℤ) = A328574 (n + 1)

end A328574

/-! ## A328574.P19139101040670120

`eq[1, A001222(A328571(A328571(n)))]`
-/

namespace A328574.P19139101040670120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A328571 (A328571 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328574.P19139101040670120

namespace A328574

/-- `eq[1, A001222(A328571(A328571(n)))]` -/
def P19139101040670120.Spec : Prop :=
  ∀ n, (P19139101040670120.a n : ℤ) = A328574 (n + 1)

end A328574

/-! ## A328574.P12829634848114202329

`lt[n, A328580(n)]`
-/

namespace A328574.P12829634848114202329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328580 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A328574.P12829634848114202329

namespace A328574

/-- `lt[n, A328580(n)]` -/
def P12829634848114202329.Spec : Prop :=
  ∀ n, (P12829634848114202329.a n : ℤ) = A328574 (n + 1)

end A328574

/-! ## A328574.P17074887476005733037

`lt[(n+a(floor(n/2)))%2, A355037(n)]` with `a(0)=-2`
-/

namespace A328574.P17074887476005733037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-2] fun n f1 =>
  Int.tmod ((n : ℤ) + f1 ⌊(n : ℚ) / 2⌋.toNat) 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355037 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328574.P17074887476005733037

namespace A328574

/-- `lt[(n+a(floor(n/2)))%2, A355037(n)]` -/
def P17074887476005733037.Spec : Prop :=
  ∀ n, (P17074887476005733037.a n : ℤ) = A328574 (n + 1)

end A328574

/-! ## A328574.P5036117700179574519

`eq[A235224(n), A267263(n)]`
-/

namespace A328574.P5036117700179574519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235224 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267263 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328574.P5036117700179574519

namespace A328574

/-- `eq[A235224(n), A267263(n)]` -/
def P5036117700179574519.Spec : Prop :=
  ∀ n, (P5036117700179574519.a n : ℤ) = A328574 (n + 1)

end A328574

/-! ## A328574.P1439080849737116417

`eq[1, A329027(A028310(n))+1]`
-/

namespace A328574.P1439080849737116417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329027 (A028310 n).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328574.P1439080849737116417

namespace A328574

/-- `eq[1, A329027(A028310(n))+1]` -/
def P1439080849737116417.Spec : Prop :=
  ∀ n, (P1439080849737116417.a n : ℤ) = A328574 (n + 1)

end A328574

/-! ## A328574.P3207380414996829678

`lt[0, A355037(n+2*a(n-1))]` with `a(0)=2`
-/

namespace A328574.P3207380414996829678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A355037 ((n : ℤ) + 2 * f2 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A328574.P3207380414996829678

namespace A328574

/-- `lt[0, A355037(n+2*a(n-1))]` -/
def P3207380414996829678.Spec : Prop :=
  ∀ n, (P3207380414996829678.a n : ℤ) = A328574 (n + 1)

end A328574

/-! ## A328574.P13752850728188454988

`eq[A328475(n), A328572(n)]`
-/

namespace A328574.P13752850728188454988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328475 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328572 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328574.P13752850728188454988

namespace A328574

/-- `eq[A328475(n), A328572(n)]` -/
def P13752850728188454988.Spec : Prop :=
  ∀ n, (P13752850728188454988.a n : ℤ) = A328574 (n + 1)

end A328574

/-! ## A328574.P15126280342691955955

`eq[1, A111701(A328571(n))]`
-/

namespace A328574.P15126280342691955955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111701 (A328571 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328574.P15126280342691955955

namespace A328574

/-- `eq[1, A111701(A328571(n))]` -/
def P15126280342691955955.Spec : Prop :=
  ∀ n, (P15126280342691955955.a n : ℤ) = A328574 (n + 1)

end A328574

/-! ## A328574.P323721511246056852

`lt[A001222(A328613(n)), 2]`
-/

namespace A328574.P323721511246056852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A328613 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A328574.P323721511246056852

namespace A328574

/-- `lt[A001222(A328613(n)), 2]` -/
def P323721511246056852.Spec : Prop :=
  ∀ n, (P323721511246056852.a n : ℤ) = A328574 (n + 1)

end A328574

/-!
# A328575: a(n) = A003557(A032742(A276086(n))).

The programs for A328575, the canonical program `A328575.P10984898722335254241` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328575 has offset 0).

The definition of A328575 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A328575.P10984898722335254241

`A003557(A032742(A276086(n)))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A328575

/-- `A003557(A032742(A276086(n)))` -/
def P10984898722335254241.Spec : Prop :=
  ∀ n, P10984898722335254241.a n = A328575 n

theorem P10984898722335254241.correct : P10984898722335254241.Spec := by
  intro n
  simp only [A328575]

end A328575

/-! ## A328575.P16579153272669579734

`gcd(A276086(n), A328572(abs(1-n)))`
-/

namespace A328575.P16579153272669579734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A276086 n) (A328572 |1 - (n : ℤ)|.toNat)

end

end A328575.P16579153272669579734

namespace A328575

/-- `gcd(A276086(n), A328572(abs(1-n)))` -/
def P16579153272669579734.Spec : Prop :=
  ∀ n, (P16579153272669579734.a n : ℤ) = A328575 n

end A328575

/-! ## A328575.P17460217221163612210

`gcd(A324895(n), A327860(abs(1-n)))`
-/

namespace A328575.P17460217221163612210
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A324895 n) (A327860 |1 - (n : ℤ)|.toNat)

end

end A328575.P17460217221163612210

namespace A328575

/-- `gcd(A324895(n), A327860(abs(1-n)))` -/
def P17460217221163612210.Spec : Prop :=
  ∀ n, (P17460217221163612210.a n : ℤ) = A328575 n

end A328575

/-! ## A328575.P14407046354918769670

`gcd(A328572(n), A328572((2*n)%(n+1)))`
-/

namespace A328575.P14407046354918769670
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A328572 n) (A328572 (2 * n % (n + 1)))

end

end A328575.P14407046354918769670

namespace A328575

/-- `gcd(A328572(n), A328572((2*n)%(n+1)))` -/
def P14407046354918769670.Spec : Prop :=
  ∀ n, (P14407046354918769670.a n : ℤ) = A328575 n

end A328575

/-! ## A328575.P12130374319003767862

`gcd(A328572(n), A328572(A373952(n)))`
-/

namespace A328575.P12130374319003767862
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A328572 n) (A328572 (A373952 n).toNat)

end

end A328575.P12130374319003767862

namespace A328575

/-- `gcd(A328572(n), A328572(A373952(n)))` -/
def P12130374319003767862.Spec : Prop :=
  ∀ n, (P12130374319003767862.a n : ℤ) = A328575 n

end A328575

/-! ## A328575.P7776758732630651941

`lcm(A324895(n), A328571(n))/A328571(n)`
-/

namespace A328575.P7776758732630651941
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A324895 n) (A328571 n) : ℚ) / (A328571 n : ℚ)

end

end A328575.P7776758732630651941

namespace A328575

/-- `lcm(A324895(n), A328571(n))/A328571(n)` -/
def P7776758732630651941.Spec : Prop :=
  ∀ n, P7776758732630651941.a n = (A328575 n : ℚ)

end A328575

/-! ## A328575.P18229912592109994427

`A328572(n)/A014963(A328572(A276094(n)))`
-/

namespace A328575.P18229912592109994427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328572 n : ℚ) / (A014963 (A328572 (A276094 n).toNat).toNat : ℚ)

end

end A328575.P18229912592109994427

namespace A328575

/-- `A328572(n)/A014963(A328572(A276094(n)))` -/
def P18229912592109994427.Spec : Prop :=
  ∀ n, P18229912592109994427.a n = (A328575 n : ℚ)

end A328575

/-! ## A328575.P17797886773032247626

`A324895(n)/∏{p}[A324895(n), #]`
-/

namespace A328575.P17797886773032247626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324895 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324895 n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℚ)

end

end A328575.P17797886773032247626

namespace A328575

/-- `A324895(n)/∏{p}[A324895(n), #]` -/
def P17797886773032247626.Spec : Prop :=
  ∀ n, P17797886773032247626.a n = (A328575 n : ℚ)

end A328575

/-! ## A328575.P5761043508068700252

`A336551(A324895(n))+1`
-/

namespace A328575.P5761043508068700252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336551 (A324895 n).toNat + 1

end

end A328575.P5761043508068700252

namespace A328575

/-- `A336551(A324895(n))+1` -/
def P5761043508068700252.Spec : Prop :=
  ∀ n, P5761043508068700252.a n = A328575 n

/-- Found by the tactic `unfold_references`. -/
theorem P5761043508068700252.correct : P5761043508068700252.Spec := by
  intro n
  simp only [A328575, Nat.add_sub_cancel, A328575.P5761043508068700252.a, A328575.P10984898722335254241.a, A003557, A003557.P6364735403900941810.a, A032742, A032742.P14489579072839730134.a, A276086, A276086.P2628529171982043184.a, A324895, A324895.P9303604441609195856.a, A336551, A336551.P8666843674191054020.a, A002110, A002110.P13704446489392701398.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A257993, A257993.P18260690725132556195.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A328575

/-! ## A328575.P12601393978605496414

`A000190(A324895(n))`
-/

namespace A328575.P12601393978605496414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000190 (A324895 n).toNat

end

end A328575.P12601393978605496414

namespace A328575

/-- `A000190(A324895(n))` -/
def P12601393978605496414.Spec : Prop :=
  ∀ n, P12601393978605496414.a n = A328575 n

end A328575

/-!
# A328577: Lexicographically earliest infinite sequence such that a(i) = a(j) => f(i) = f(j), where f(0) = 0 and f(n>0) = A328572(n), for all i, j.

The programs for A328577, there is no canonical definition to state claims against.
-/

/-! ## A328577.P4468669806959970145

`A003963(A328842(n)+A300402(2*n+3))`
-/

namespace A328577.P4468669806959970145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A328842 n + A300402 (2 * n + 3)).toNat

end

end A328577.P4468669806959970145

/-! ## A328577.P6075662797608909232

`A000195((n+7)*A328572(n))`
-/

namespace A328577.P6075662797608909232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000195 ((n + 7 : ℤ) * A328572 n).toNat

end

end A328577.P6075662797608909232

/-! ## A328577.P11057631316284375824

`A099564(n)+A055642(A099560(n))`
-/

namespace A328577.P11057631316284375824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099564 n + A055642 (A099560 n).toNat

end

end A328577.P11057631316284375824

/-! ## A328577.P8499400137038555191

`char[A007318(n)]+A125173(A328572(n))+1`
-/

namespace A328577.P8499400137038555191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + (A125173 (A328572 n).toNat + 1)

end

end A328577.P8499400137038555191

/-! ## A328577.P16411924803959037429

`A125173(A328572(n))+A020639(A000010(n+2))`
-/

namespace A328577.P16411924803959037429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125173 (A328572 n).toNat + A020639 (A000010 (n + 2)).toNat

end

end A328577.P16411924803959037429

/-!
# A328578: Index of the least prime not dividing A276086(A276086(n)): a(n) = A257993(A276087(n)).

The programs for A328578, the canonical program `A328578.P14545407316775729051` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328578 has offset 0).

The definition of A328578 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A328578.P15755157363224469538

`A000720(A328579(n))`
-/

namespace A328578.P15755157363224469538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A328579 n).toNat

end

end A328578.P15755157363224469538

namespace A328578

/-- `A000720(A328579(n))` -/
def P15755157363224469538.Spec : Prop :=
  ∀ n, P15755157363224469538.a n = A328578 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15755157363224469538.correct : P15755157363224469538.Spec := by
  sequence_tactic Tactics.offset_window_closers [A328578] [A328578.P15755157363224469538.a, A328578.P14545407316775729051.a] []

end A328578

/-! ## A328578.P10105432728828737803

`A328570(A276086(n))`
-/

namespace A328578.P10105432728828737803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328570 (A276086 n).toNat

end

end A328578.P10105432728828737803

namespace A328578

/-- `A328570(A276086(n))` -/
def P10105432728828737803.Spec : Prop :=
  ∀ n, P10105432728828737803.a n = A328578 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P10105432728828737803.correct : P10105432728828737803.Spec := by
  sequence_tactic Tactics.offset_window_closers [A328578] [A328578.P10105432728828737803.a, A328578.P14545407316775729051.a] []

end A328578

/-! ## A328578.P517435161112202378

`A055396(A328763(n))`
-/

namespace A328578.P517435161112202378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A328763 n).toNat

end

end A328578.P517435161112202378

namespace A328578

/-- `A055396(A328763(n))` -/
def P517435161112202378.Spec : Prop :=
  ∀ n, P517435161112202378.a n = A328578 n

end A328578

/-! ## A328578.P14545407316775729051

`A257993(A276087(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A328578

/-- `A257993(A276087(n))` -/
def P14545407316775729051.Spec : Prop :=
  ∀ n, P14545407316775729051.a n = A328578 n

theorem P14545407316775729051.correct : P14545407316775729051.Spec := by
  intro n
  simp only [A328578]

end A328578

/-! ## A328578.P11007891689775200448

`A257993(A276086(A276086(n)))`
-/

namespace A328578.P11007891689775200448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257993 (A276086 (A276086 n).toNat).toNat

end

end A328578.P11007891689775200448

namespace A328578

/-- `A257993(A276086(A276086(n)))` -/
def P11007891689775200448.Spec : Prop :=
  ∀ n, P11007891689775200448.a n = A328578 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11007891689775200448.correct : P11007891689775200448.Spec := by
  sequence_tactic Tactics.offset_window_closers [A328578] [A328578.P11007891689775200448.a, A328578.P14545407316775729051.a] []

end A328578

/-! ## A328578.P4260842160647595337

`A252735(A328579(n)²)+1`
-/

namespace A328578.P4260842160647595337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252735 (A328579 n ^ 2).toNat + 1

end

end A328578.P4260842160647595337

namespace A328578

/-- `A252735(A328579(n)²)+1` -/
def P4260842160647595337.Spec : Prop :=
  ∀ n, P4260842160647595337.a n = A328578 n

end A328578

/-! ## A328578.P12506206310830656932

`A252735(2*A328579(n))+1`
-/

namespace A328578.P12506206310830656932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252735 (2 * A328579 n).toNat + 1

end

end A328578.P12506206310830656932

namespace A328578

/-- `A252735(2*A328579(n))+1` -/
def P12506206310830656932.Spec : Prop :=
  ∀ n, P12506206310830656932.a n = A328578 n

end A328578

/-!
# A328579: a(n) = A053669(A276086(A276086(n))).

The programs for A328579, the canonical program `A328579.P2368772477838411020` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328579 has offset 0).

The definition of A328579 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A053669(A276086(A276086(n)))` (program `A328579.P2368772477838411020`, by `A328579.P2368772477838411020.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A328579.P483704390716361552

`A000040(A328578(n))`
-/

namespace A328579.P483704390716361552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A328578 n).toNat

end

end A328579.P483704390716361552

namespace A328579

/-- `A000040(A328578(n))` -/
def P483704390716361552.Spec : Prop :=
  ∀ n, P483704390716361552.a n = A328579 n

end A328579

/-! ## A328579.P183186255245536947

`A326810(A276086(n))`
-/

namespace A328579.P183186255245536947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326810 (A276086 n).toNat

end

end A328579.P183186255245536947

namespace A328579

/-- `A326810(A276086(n))` -/
def P183186255245536947.Spec : Prop :=
  ∀ n, P183186255245536947.a n = A328579 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P183186255245536947.correct : P183186255245536947.Spec := by
  sequence_tactic Tactics.offset_window_closers [A328579] [A328579.P183186255245536947.a, A328579.P2368772477838411020.a] []

end A328579

/-! ## A328579.P14879377681578863245

`A053669(A276087(n))`
-/

namespace A328579.P14879377681578863245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053669 (A276087 n).toNat

end

end A328579.P14879377681578863245

namespace A328579

/-- `A053669(A276087(n))` -/
def P14879377681578863245.Spec : Prop :=
  ∀ n, P14879377681578863245.a n = A328579 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14879377681578863245.correct : P14879377681578863245.Spec := by
  sequence_tactic Tactics.offset_window_closers [A328579] [A328579.P14879377681578863245.a, A328579.P2368772477838411020.a] []

end A328579

/-! ## A328579.P2368772477838411020

`A053669(A276086(A276086(n)))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A328579

/-- `A053669(A276086(A276086(n)))` -/
def P2368772477838411020.Spec : Prop :=
  ∀ n, P2368772477838411020.a n = A328579 n

theorem P2368772477838411020.correct : P2368772477838411020.Spec := by
  intro n
  simp only [A328579]

end A328579

/-! ## A328579.P2927311213801036528

`A008578(A328578(n)+1)`
-/

namespace A328579.P2927311213801036528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A328578 n + 1).toNat

end

end A328579.P2927311213801036528

namespace A328579

/-- `A008578(A328578(n)+1)` -/
def P2927311213801036528.Spec : Prop :=
  ∀ n, P2927311213801036528.a n = A328579 n

end A328579

/-! ## A328579.P17054623329355656346

`A015919(A328578(n)+1)`
-/

namespace A328579.P17054623329355656346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (A328578 n + 1).toNat

end

end A328579.P17054623329355656346

namespace A328579

/-- `A015919(A328578(n)+1)` -/
def P17054623329355656346.Spec : Prop :=
  ∀ n, P17054623329355656346.a n = A328579 n

end A328579

/-! ## A328579.P3990471699206351152

`A324050(A328578(n)+1)`
-/

namespace A328579.P3990471699206351152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324050 (A328578 n + 1).toNat

end

end A328579.P3990471699206351152

namespace A328579

/-- `A324050(A328578(n)+1)` -/
def P3990471699206351152.Spec : Prop :=
  ∀ n, P3990471699206351152.a n = A328579 n

end A328579

/-! ## A328579.P1931489026190044781

`A109763(2*A328578(n))`
-/

namespace A328579.P1931489026190044781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109763 (2 * A328578 n).toNat

end

end A328579.P1931489026190044781

namespace A328579

/-- `A109763(2*A328578(n))` -/
def P1931489026190044781.Spec : Prop :=
  ∀ n, P1931489026190044781.a n = A328579 n

end A328579

/-! ## A328579.P13343325787820067009

`A118850(A328578(n)%A168101(n))`
-/

namespace A328579.P13343325787820067009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118850 (Int.tmod (A328578 n) (A168101 n)).toNat

end

end A328579.P13343325787820067009

namespace A328579

/-- `A118850(A328578(n)%A168101(n))` -/
def P13343325787820067009.Spec : Prop :=
  ∀ n, P13343325787820067009.a n = A328579 n

end A328579

/-! ## A328579.P17505288631089290457

`A020639(A328763(n)%A069482(n+1))`
-/

namespace A328579.P17505288631089290457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Int.tmod (A328763 n) (A069482 (n + 1))).toNat

end

end A328579.P17505288631089290457

namespace A328579

/-- `A020639(A328763(n)%A069482(n+1))` -/
def P17505288631089290457.Spec : Prop :=
  ∀ n, P17505288631089290457.a n = A328579 n

end A328579

/-!
# A328580: a(n) is the largest primorial dividing A276086(n), where A276086 converts the primorial base expansion of n into its prime product form.

The programs for A328580, the canonical program `A328580.P10440689403543205284` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328580 has offset 0).

The definition of A328580 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A328580.P10440689403543205284

`A002110(A328570(n)-1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A328580

/-- `A002110(A328570(n)-1)` -/
def P10440689403543205284.Spec : Prop :=
  ∀ n, P10440689403543205284.a n = A328580 n

theorem P10440689403543205284.correct : P10440689403543205284.Spec := by
  intro n
  simp only [A328580]

end A328580

/-! ## A328580.P10758082135328210794

`A276086(n)-A328476(n)`
-/

namespace A328580.P10758082135328210794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n - A328476 n

end

end A328580.P10758082135328210794

namespace A328580

/-- `A276086(n)-A328476(n)` -/
def P10758082135328210794.Spec : Prop :=
  ∀ n, P10758082135328210794.a n = A328580 n

end A328580

/-! ## A328580.P10685532496574563962

`A276086(n)/A328475(n)`
-/

namespace A328580.P10685532496574563962
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) / (A328475 n : ℚ)

end

end A328580.P10685532496574563962

namespace A328580

/-- `A276086(n)/A328475(n)` -/
def P10685532496574563962.Spec : Prop :=
  ∀ n, P10685532496574563962.a n = (A328580 n : ℚ)

end A328580

/-! ## A328580.P7072049041738398910

`A053589(A276086(n))`
-/

namespace A328580.P7072049041738398910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053589 (A276086 n).toNat

end

end A328580.P7072049041738398910

namespace A328580

/-- `A053589(A276086(n))` -/
def P7072049041738398910.Spec : Prop :=
  ∀ n, P7072049041738398910.a n = A328580 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7072049041738398910.correct : P7072049041738398910.Spec := by
  sequence_tactic Tactics.offset_window_closers [A328580] [A328580.P7072049041738398910.a, A328580.P10440689403543205284.a] []

end A328580

/-! ## A328580.P1681327937462945452

`A066838(A326810(n))`
-/

namespace A328580.P1681327937462945452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066838 (A326810 n).toNat

end

end A328580.P1681327937462945452

namespace A328580

/-- `A066838(A326810(n))` -/
def P1681327937462945452.Spec : Prop :=
  ∀ n, P1681327937462945452.a n = A328580 n

end A328580

/-! ## A328580.P5829845846617907021

`A328479(A328571(n))`
-/

namespace A328580.P5829845846617907021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328479 (A328571 n).toNat

end

end A328580.P5829845846617907021

namespace A328580

/-- `A328479(A328571(n))` -/
def P5829845846617907021.Spec : Prop :=
  ∀ n, P5829845846617907021.a n = A328580 n

end A328580

/-! ## A328580.P15122328248596130409

`A328571(n)/A328573(n)`
-/

namespace A328580.P15122328248596130409
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328571 n : ℚ) / (A328573 n : ℚ)

end

end A328580.P15122328248596130409

namespace A328580

/-- `A328571(n)/A328573(n)` -/
def P15122328248596130409.Spec : Prop :=
  ∀ n, P15122328248596130409.a n = (A328580 n : ℚ)

end A328580

/-! ## A328580.P15291722068174524378

`A276086(n)/(A328572(n)*A328573(n))`
-/

namespace A328580.P15291722068174524378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 n : ℚ) / (A328572 n * A328573 n : ℚ)

end

end A328580.P15291722068174524378

namespace A328580

/-- `A276086(n)/(A328572(n)*A328573(n))` -/
def P15291722068174524378.Spec : Prop :=
  ∀ n, P15291722068174524378.a n = (A328580 n : ℚ)

end A328580

/-! ## A328580.P10353781918587435484

`(A328844(n)+A328843(n))/A328475(n)`
-/

namespace A328580.P10353781918587435484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328844 n + A328843 n : ℚ) / (A328475 n : ℚ)

end

end A328580.P10353781918587435484

namespace A328580

/-- `(A328844(n)+A328843(n))/A328475(n)` -/
def P10353781918587435484.Spec : Prop :=
  ∀ n, P10353781918587435484.a n = (A328580 n : ℚ)

end A328580

/-!
# A328581: Product of nonzero digits in primorial base expansion of n.

The programs for A328581, the canonical program `A328581.P9953483843636873755` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328581 has offset 0).

The definition of A328581 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A328581.P9953483843636873755

`A005361(A276086(n))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A328581

/-- `A005361(A276086(n))` -/
def P9953483843636873755.Spec : Prop :=
  ∀ n, P9953483843636873755.a n = A328581 n

theorem P9953483843636873755.correct : P9953483843636873755.Spec := by
  intro n
  simp only [A328581]

end A328581

/-! ## A328581.P2748012250542541942

`A324655(A328842(n))`
-/

namespace A328581.P2748012250542541942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324655 (A328842 n).toNat

end

end A328581.P2748012250542541942

namespace A328581

/-- `A324655(A328842(n))` -/
def P2748012250542541942.Spec : Prop :=
  ∀ n, P2748012250542541942.a n = A328581 n

end A328581

/-! ## A328581.P2137244728757992122

`A276088(n)*a(A276093(n))` with `a(0)=1`
-/

namespace A328581.P2137244728757992122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A276088 n * a (A276093 n).toNat

end

end A328581.P2137244728757992122

namespace A328581

/-- `A276088(n)*a(A276093(n))` -/
def P2137244728757992122.Spec : Prop :=
  ∀ n, P2137244728757992122.a n = A328581 n

end A328581

/-! ## A328581.P4360898601779513237

`∏{digits}[A049345(n), A028310(#)]`
-/

namespace A328581.P4360898601779513237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A028310 x).prod

end

end A328581.P4360898601779513237

namespace A328581

/-- `∏{digits}[A049345(n), A028310(#)]` -/
def P4360898601779513237.Spec : Prop :=
  ∀ n, P4360898601779513237.a n = A328581 n

end A328581

/-! ## A328581.P18299139129518918303

`∏{digits}[A049345(n), #^A099563(A034968(#))]`
-/

namespace A328581.P18299139129518918303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => (x : ℚ) ^ (A099563 (A034968 x).toNat : ℤ)).prod

end

end A328581.P18299139129518918303

namespace A328581

/-- `∏{digits}[A049345(n), #^A099563(A034968(#))]` -/
def P18299139129518918303.Spec : Prop :=
  ∀ n, P18299139129518918303.a n = (A328581 n : ℚ)

end A328581

/-! ## A328581.P11380017058253177598

`A003963(A328835(n))`
-/

namespace A328581.P11380017058253177598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A328835 n).toNat

end

end A328581.P11380017058253177598

namespace A328581

/-- `A003963(A328835(n))` -/
def P11380017058253177598.Spec : Prop :=
  ∀ n, P11380017058253177598.a n = A328581 n

end A328581

/-! ## A328581.P5473726653441426832

`∏{e}[A278226(n), #]`
-/

namespace A328581.P5473726653441426832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278226 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A328581.P5473726653441426832

namespace A328581

/-- `∏{e}[A278226(n), #]` -/
def P5473726653441426832.Spec : Prop :=
  ∀ n, (P5473726653441426832.a n : ℤ) = A328581 n

end A328581

/-! ## A328581.P16365150334546511706

`A051801(A049345(n))`
-/

namespace A328581.P16365150334546511706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051801 (A049345 n).toNat

end

end A328581.P16365150334546511706

namespace A328581

/-- `A051801(A049345(n))` -/
def P16365150334546511706.Spec : Prop :=
  ∀ n, P16365150334546511706.a n = A328581 n

end A328581

/-! ## A328581.P6511367420431243436

`∏{e}[A328572(n), #+1]`
-/

namespace A328581.P6511367420431243436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328572 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A328581.P6511367420431243436

namespace A328581

/-- `∏{e}[A328572(n), #+1]` -/
def P6511367420431243436.Spec : Prop :=
  ∀ n, (P6511367420431243436.a n : ℤ) = A328581 n

end A328581

/-! ## A328581.P1405172864821118963

`A227349(A277022(n))`
-/

namespace A328581.P1405172864821118963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227349 (A277022 n).toNat

end

end A328581.P1405172864821118963

namespace A328581

/-- `A227349(A277022(n))` -/
def P1405172864821118963.Spec : Prop :=
  ∀ n, P1405172864821118963.a n = A328581 n

end A328581

/-! ## A328581.P15743610594595573414

`A000005(A328572(n))`
-/

namespace A328581.P15743610594595573414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A328572 n).toNat

end

end A328581.P15743610594595573414

namespace A328581

/-- `A000005(A328572(n))` -/
def P15743610594595573414.Spec : Prop :=
  ∀ n, P15743610594595573414.a n = A328581 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15743610594595573414.correct : P15743610594595573414.Spec := by
  sequence_tactic Tactics.offset_window_closers [A328581] [A328581.P15743610594595573414.a, A328581.P9953483843636873755.a] []

end A328581

/-! ## A328581.P12718832214950947347

`∏{e}[A276086(n), #]`
-/

namespace A328581.P12718832214950947347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A328581.P12718832214950947347

namespace A328581

/-- `∏{e}[A276086(n), #]` -/
def P12718832214950947347.Spec : Prop :=
  ∀ n, (P12718832214950947347.a n : ℤ) = A328581 n

end A328581

/-!
# A328582: Least common multiple of nonzero digits in primorial base expansion of n.

The programs for A328582, the canonical program `A328582.P4773358757760382266` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328582 has offset 0).

The definition of A328582 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A328582.P4773358757760382266

`lcm(a(A276093(n)), A276088(n))` with `a(0)=1`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A328582

/-- `lcm(a(A276093(n)), A276088(n))` -/
def P4773358757760382266.Spec : Prop :=
  ∀ n, (P4773358757760382266.a n : ℤ) = A328582 n

theorem P4773358757760382266.correct : P4773358757760382266.Spec := by
  intro n
  simp only [A328582]

end A328582

/-! ## A328582.P5363805776350283589

`A316431(lcm(2, A328835(n)))`
-/

namespace A328582.P5363805776350283589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316431 (Int.lcm 2 (A328835 n))

end

end A328582.P5363805776350283589

namespace A328582

/-- `A316431(lcm(2, A328835(n)))` -/
def P5363805776350283589.Spec : Prop :=
  ∀ n, P5363805776350283589.a n = A328582 n

end A328582

/-! ## A328582.P17006728854312401180

`A316431(2*A328835(n))`
-/

namespace A328582.P17006728854312401180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316431 (2 * A328835 n).toNat

end

end A328582.P17006728854312401180

namespace A328582

/-- `A316431(2*A328835(n))` -/
def P17006728854312401180.Spec : Prop :=
  ∀ n, P17006728854312401180.a n = A328582 n

end A328582

/-! ## A328582.P14734782025923253039

`A290103(A328835(n))`
-/

namespace A328582.P14734782025923253039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290103 (A328835 n).toNat

end

end A328582.P14734782025923253039

namespace A328582

/-- `A290103(A328835(n))` -/
def P14734782025923253039.Spec : Prop :=
  ∀ n, P14734782025923253039.a n = A328582 n

end A328582

/-! ## A328582.P8750203967805957192

`A052429(A049345(round(sqrt(n²+1))))`
-/

namespace A328582.P8750203967805957192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052429 (A049345 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat).toNat

end

end A328582.P8750203967805957192

namespace A328582

/-- `A052429(A049345(round(sqrt(n²+1))))` -/
def P8750203967805957192.Spec : Prop :=
  ∀ n, P8750203967805957192.a n = A328582 n

end A328582

/-! ## A328582.P3958014240802541115

`A284569(A277022(n))`
-/

namespace A328582.P3958014240802541115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284569 (A277022 n).toNat

end

end A328582.P3958014240802541115

namespace A328582

/-- `A284569(A277022(n))` -/
def P3958014240802541115.Spec : Prop :=
  ∀ n, P3958014240802541115.a n = A328582 n

end A328582

/-! ## A328582.P16672802244232962153

`A328581(n)/A284562(A277022(n))`
-/

namespace A328582.P16672802244232962153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328581 n : ℚ) / (A284562 (A277022 n).toNat : ℚ)

end

end A328582.P16672802244232962153

namespace A328582

/-- `A328581(n)/A284562(A277022(n))` -/
def P16672802244232962153.Spec : Prop :=
  ∀ n, P16672802244232962153.a n = (A328582 n : ℚ)

end A328582

/-! ## A328582.P9676522448750132827

`A072411(A278226(n))`
-/

namespace A328582.P9676522448750132827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072411 (A278226 n).toNat

end

end A328582.P9676522448750132827

namespace A328582

/-- `A072411(A278226(n))` -/
def P9676522448750132827.Spec : Prop :=
  ∀ n, P9676522448750132827.a n = A328582 n

end A328582

/-!
# A328583: a(n) = A023900(A276086(n)).

The programs for A328583, the canonical program `A328583.P14223223472671482106` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328583 has offset 0).

The definition of A328583 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A328583.P14223223472671482106

`A023900(A276086(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A328583

/-- `A023900(A276086(n))` -/
def P14223223472671482106.Spec : Prop :=
  ∀ n, P14223223472671482106.a n = A328583 n

theorem P14223223472671482106.correct : P14223223472671482106.Spec := by
  intro n
  simp only [A328583]

end A328583

/-! ## A328583.P13996298421211666403

`∏{p}[A328571(n), 1-#]`
-/

namespace A328583.P13996298421211666403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328571 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (1 - (p : ℤ))

end

end A328583.P13996298421211666403

namespace A328583

/-- `∏{p}[A328571(n), 1-#]` -/
def P13996298421211666403.Spec : Prop :=
  ∀ n, P13996298421211666403.a n = A328583 n

end A328583

/-! ## A328583.P8993455988502130491

`A061020(A276086(n)/A328572(n))`
-/

namespace A328583.P8993455988502130491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061020 (SequenceMachineLib.roundAway ((A276086 n : ℚ) / (A328572 n : ℚ))).toNat

end

end A328583.P8993455988502130491

namespace A328583

/-- `A061020(A276086(n)/A328572(n))` -/
def P8993455988502130491.Spec : Prop :=
  ∀ n, P8993455988502130491.a n = A328583 n

end A328583

/-! ## A328583.P16101036334043616454

`A097945(A328571(n)%A001546(n))`
-/

namespace A328583.P16101036334043616454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097945 (Int.tmod (A328571 n) (A001546 n)).toNat

end

end A328583.P16101036334043616454

namespace A328583

/-- `A097945(A328571(n)%A001546(n))` -/
def P16101036334043616454.Spec : Prop :=
  ∀ n, P16101036334043616454.a n = A328583 n

end A328583

/-! ## A328583.P8096048088641268752

`A323915(A277022(n))`
-/

namespace A328583.P8096048088641268752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323915 (A277022 n).toNat

end

end A328583.P8096048088641268752

namespace A328583

/-- `A323915(A277022(n))` -/
def P8096048088641268752.Spec : Prop :=
  ∀ n, P8096048088641268752.a n = A328583 n

end A328583

/-! ## A328583.P13271843103757107970

`∏{p}[A276086(n), -A000010(#)]`
-/

namespace A328583.P13271843103757107970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (-A000010 p)

end

end A328583.P13271843103757107970

namespace A328583

/-- `∏{p}[A276086(n), -A000010(#)]` -/
def P13271843103757107970.Spec : Prop :=
  ∀ n, P13271843103757107970.a n = A328583 n

end A328583

/-! ## A328583.P12953041392688479510

`∏{p}[A276086(n), 1-A006530(#)]`
-/

namespace A328583.P12953041392688479510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (1 - A006530 p)

end

end A328583.P12953041392688479510

namespace A328583

/-- `∏{p}[A276086(n), 1-A006530(#)]` -/
def P12953041392688479510.Spec : Prop :=
  ∀ n, P12953041392688479510.a n = A328583 n

end A328583

/-! ## A328583.P6567586584196868047

`∏{p}[A276086(n), 1-A014963(#)]`
-/

namespace A328583.P6567586584196868047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (1 - A014963 p)

end

end A328583.P6567586584196868047

namespace A328583

/-- `∏{p}[A276086(n), 1-A014963(#)]` -/
def P6567586584196868047.Spec : Prop :=
  ∀ n, P6567586584196868047.a n = A328583 n

end A328583

/-! ## A328583.P18361617561187665612

`∏{p}[A276086(n), #-A247328(#)]`
-/

namespace A328583.P18361617561187665612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((p : ℤ) - A247328 p)

end

end A328583.P18361617561187665612

namespace A328583

/-- `∏{p}[A276086(n), #-A247328(#)]` -/
def P18361617561187665612.Spec : Prop :=
  ∀ n, P18361617561187665612.a n = A328583 n

end A328583

/-!
# A328584: Least common multiple of n and A276086(n).

The programs for A328584, the canonical program `A328584.P2836142294861256106` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328584 has offset 0).

The definition of A328584 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A328584.P2836142294861256106

`lcm(n, A276086(n))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A328584

/-- `lcm(n, A276086(n))` -/
def P2836142294861256106.Spec : Prop :=
  ∀ n, (P2836142294861256106.a n : ℤ) = A328584 n

theorem P2836142294861256106.correct : P2836142294861256106.Spec := by
  intro n
  simp only [A328584]

end A328584

/-! ## A328584.P4730804951218811997

`A324580(n)/A324198(n)`
-/

namespace A328584.P4730804951218811997
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324580 n : ℚ) / (A324198 n : ℚ)

end

end A328584.P4730804951218811997

namespace A328584

/-- `A324580(n)/A324198(n)` -/
def P4730804951218811997.Spec : Prop :=
  ∀ n, P4730804951218811997.a n = (A328584 n : ℚ)

end A328584

/-! ## A328584.P869477787202726171

`n*A351251(n)`
-/

namespace A328584.P869477787202726171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A351251 n

end

end A328584.P869477787202726171

namespace A328584

/-- `n*A351251(n)` -/
def P869477787202726171.Spec : Prop :=
  ∀ n, P869477787202726171.a n = A328584 n

end A328584

/-! ## A328584.P119447015942870402

`A276086(n)*A351250(n)`
-/

namespace A328584.P119447015942870402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n * A351250 n

end

end A328584.P119447015942870402

namespace A328584

/-- `A276086(n)*A351250(n)` -/
def P119447015942870402.Spec : Prop :=
  ∀ n, P119447015942870402.a n = A328584 n

end A328584

/-! ## A328584.P6850812915953566703

`n*A276086(A351253(n))`
-/

namespace A328584.P6850812915953566703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A276086 (A351253 n).toNat

end

end A328584.P6850812915953566703

namespace A328584

/-- `n*A276086(A351253(n))` -/
def P6850812915953566703.Spec : Prop :=
  ∀ n, P6850812915953566703.a n = A328584 n

end A328584

/-! ## A328584.P4480757807703838879

`n*A276086(n-A351254(n))`
-/

namespace A328584.P4480757807703838879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A276086 ((n : ℤ) - A351254 n).toNat

end

end A328584.P4480757807703838879

namespace A328584

/-- `n*A276086(n-A351254(n))` -/
def P4480757807703838879.Spec : Prop :=
  ∀ n, P4480757807703838879.a n = A328584 n

end A328584

/-! ## A328584.P9550391791474487705

`n*A276086(n)/A324198(n)`
-/

namespace A328584.P9550391791474487705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((A276086 n : ℚ) / (A324198 n : ℚ))

end

end A328584.P9550391791474487705

namespace A328584

/-- `n*A276086(n)/A324198(n)` -/
def P9550391791474487705.Spec : Prop :=
  ∀ n, P9550391791474487705.a n = (A328584 n : ℚ)

end A328584

/-! ## A328584.P18231300773134105975

`A324580(n)/gcd(n, A276086(n))`
-/

namespace A328584.P18231300773134105975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324580 n : ℚ) / (Int.gcd (n : ℤ) (A276086 n) : ℚ)

end

end A328584.P18231300773134105975

namespace A328584

/-- `A324580(n)/gcd(n, A276086(n))` -/
def P18231300773134105975.Spec : Prop :=
  ∀ n, P18231300773134105975.a n = (A328584 n : ℚ)

end A328584

/-! ## A328584.P6498467205516360545

`A324580(n)/A276086(A351254(n))`
-/

namespace A328584.P6498467205516360545
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324580 n : ℚ) / (A276086 (A351254 n).toNat : ℚ)

end

end A328584.P6498467205516360545

namespace A328584

/-- `A324580(n)/A276086(A351254(n))` -/
def P6498467205516360545.Spec : Prop :=
  ∀ n, P6498467205516360545.a n = (A328584 n : ℚ)

end A328584

/-! ## A328584.P577623941178446135

`A327858(n)*A351231(n)*A351250(n)`
-/

namespace A328584.P577623941178446135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327858 n * A351231 n * A351250 n

end

end A328584.P577623941178446135

namespace A328584

/-- `A327858(n)*A351231(n)*A351250(n)` -/
def P577623941178446135.Spec : Prop :=
  ∀ n, P577623941178446135.a n = A328584 n

end A328584

/-! ## A328584.P2020398828440915527

`n*A276086(n)/A276086(A351254(n))`
-/

namespace A328584.P2020398828440915527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((A276086 n : ℚ) / (A276086 (A351254 n).toNat : ℚ))

end

end A328584.P2020398828440915527

namespace A328584

/-- `n*A276086(n)/A276086(A351254(n))` -/
def P2020398828440915527.Spec : Prop :=
  ∀ n, P2020398828440915527.a n = (A328584 n : ℚ)

end A328584

/-! ## A328584.P17086739198504884307

`lcm(A054842(A049345(n)), A136602(n+1))`
-/

namespace A328584.P17086739198504884307
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A054842 (A049345 n).toNat) (A136602 (n + 1))

end

end A328584.P17086739198504884307

namespace A328584

/-- `lcm(A054842(A049345(n)), A136602(n+1))` -/
def P17086739198504884307.Spec : Prop :=
  ∀ n, (P17086739198504884307.a n : ℤ) = A328584 n

end A328584

/-!
# A328585: Numbers n for which A257993(n) is equal to A257993(A276086(A276086(n))), where A276086 converts the primorial base expansion of n into its prime product form, and A257993 returns the index of the least prime not present in its argument.

The programs for A328585, the canonical program `A328585.P11056465855454769266` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328585 has offset 1).

The definition of A328585 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A328585.P11056465855454769266

`eq[0, A328590(n+1)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A328585

/-- `eq[0, A328590(n+1)]+1` -/
def P11056465855454769266.Spec : Prop :=
  ∀ n, (P11056465855454769266.a n : ℤ) = A328585 (n + 1)

theorem P11056465855454769266.correct : P11056465855454769266.Spec := by
  intro n
  simp only [A328585, Nat.add_sub_cancel]

end A328585

/-! ## A328585.P5748223383885425392

`∪[A328586(1+n), Δ[n²]]`
-/

namespace A328585.P5748223383885425392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328586 (1 + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A328585.P5748223383885425392

namespace A328585

/-- `∪[A328586(1+n), Δ[n²]]` -/
def P5748223383885425392.Spec : Prop :=
  ∀ n, (P5748223383885425392.a n : ℤ) = A328585 (n + 1)

end A328585

/-! ## A328585.P11235990776053707084

`record[gcd(2+n, A328590(n+2))]`
-/

namespace A328585.P11235990776053707084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 + n : ℤ) (A328590 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328585.P11235990776053707084

namespace A328585

/-- `record[gcd(2+n, A328590(n+2))]` -/
def P11235990776053707084.Spec : Prop :=
  ∀ n, (P11235990776053707084.a n : ℤ) = A328585 (n + 1)

end A328585

/-! ## A328585.P17597447516155262195

`∪[2*n+1, A328586(n+1)]`
-/

namespace A328585.P17597447516155262195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328586 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A328585.P17597447516155262195

namespace A328585

/-- `∪[2*n+1, A328586(n+1)]` -/
def P17597447516155262195.Spec : Prop :=
  ∀ n, (P17597447516155262195.a n : ℤ) = A328585 (n + 1)

end A328585

/-! ## A328585.P13332849883331274204

`eq[2, A322868(A328839(n+1))]+1`
-/

namespace A328585.P13332849883331274204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322868 (A328839 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A328585.P13332849883331274204

namespace A328585

/-- `eq[2, A322868(A328839(n+1))]+1` -/
def P13332849883331274204.Spec : Prop :=
  ∀ n, (P13332849883331274204.a n : ℤ) = A328585 (n + 1)

end A328585

/-! ## A328585.P793315478267507478

`record[n+1-A001414(A328590(n+1)²+1)]`
-/

namespace A328585.P793315478267507478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A001414 (A328590 (n + 1) ^ 2 + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328585.P793315478267507478

namespace A328585

/-- `record[n+1-A001414(A328590(n+1)²+1)]` -/
def P793315478267507478.Spec : Prop :=
  ∀ n, P793315478267507478.a n = A328585 (n + 1)

end A328585

/-! ## A328585.P14515160453773420139

`record[n+1-lcm(A007401(n+1), A328590(n+1))]`
-/

namespace A328585.P14515160453773420139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (Int.lcm (A007401 (n + 1)) (A328590 (n + 1)) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328585.P14515160453773420139

namespace A328585

/-- `record[n+1-lcm(A007401(n+1), A328590(n+1))]` -/
def P14515160453773420139.Spec : Prop :=
  ∀ n, P14515160453773420139.a n = A328585 (n + 1)

end A328585

/-! ## A328585.P13821827062463931000

`eq[A059841(n²), A358842(n)]`
-/

namespace A328585.P13821827062463931000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (n ^ 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358842 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328585.P13821827062463931000

namespace A328585

/-- `eq[A059841(n²), A358842(n)]` -/
def P13821827062463931000.Spec : Prop :=
  ∀ n, (P13821827062463931000.a n : ℤ) = A328585 (n + 1)

end A328585

/-! ## A328585.P14270220554653645944

`eq[A117188(n²), A358842(n)]`
-/

namespace A328585.P14270220554653645944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117188 (n ^ 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358842 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328585.P14270220554653645944

namespace A328585

/-- `eq[A117188(n²), A358842(n)]` -/
def P14270220554653645944.Spec : Prop :=
  ∀ n, (P14270220554653645944.a n : ℤ) = A328585 (n + 1)

end A328585

/-!
# A328586: Even numbers n for which A257993(n) is equal to A257993(A276086(A276086(n))), where A276086 converts the primorial base expansion of n into its prime product form, and A257993 returns the index of the least prime not present in its argument.

The programs for A328586, the canonical program `A328586.P1608650232163241013` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328586 has offset 1).

The definition of A328586 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1337 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A328586.P1608650232163241013

`A103517(eq[0, A328591(n+1)])`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A328586

/-- `A103517(eq[0, A328591(n+1)])` -/
def P1608650232163241013.Spec : Prop :=
  ∀ n, P1608650232163241013.a n = A328586 (n + 1)

theorem P1608650232163241013.correct : P1608650232163241013.Spec := by
  intro n
  simp only [A328586, Nat.add_sub_cancel]

end A328586

/-! ## A328586.P15856544764154390271

`∩[2*n, A328585(n+1)]`
-/

namespace A328586.P15856544764154390271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328586.P15856544764154390271

namespace A328586

/-- `∩[2*n, A328585(n+1)]` -/
def P15856544764154390271.Spec : Prop :=
  ∀ n, (P15856544764154390271.a n : ℤ) = A328586 (n + 1)

end A328586

/-! ## A328586.P17613226856652167320

`filter[A328585(1+n), A079979(#)]`
-/

namespace A328586.P17613226856652167320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328585 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079979 (f1 j).toNat = 1) n)

end

end A328586.P17613226856652167320

namespace A328586

/-- `filter[A328585(1+n), A079979(#)]` -/
def P17613226856652167320.Spec : Prop :=
  ∀ n, P17613226856652167320.a n = A328586 (n + 1)

end A328586

/-! ## A328586.P12740864606101262971

`filter[A328585(n+1), A358755(#)]`
-/

namespace A328586.P12740864606101262971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358755 (f1 j).toNat = 1) n)

end

end A328586.P12740864606101262971

namespace A328586

/-- `filter[A328585(n+1), A358755(#)]` -/
def P12740864606101262971.Spec : Prop :=
  ∀ n, P12740864606101262971.a n = A328586 (n + 1)

end A328586

/-! ## A328586.P13881718982324377181

`∩[A328585(n+1), A005843(n)]`
-/

namespace A328586.P13881718982324377181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328585 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328586.P13881718982324377181

namespace A328586

/-- `∩[A328585(n+1), A005843(n)]` -/
def P13881718982324377181.Spec : Prop :=
  ∀ n, (P13881718982324377181.a n : ℤ) = A328586 (n + 1)

end A328586

/-! ## A328586.P17855939289198888439

`∩[A328585(n+1), A008588(n)]`
-/

namespace A328586.P17855939289198888439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328585 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328586.P17855939289198888439

namespace A328586

/-- `∩[A328585(n+1), A008588(n)]` -/
def P17855939289198888439.Spec : Prop :=
  ∀ n, (P17855939289198888439.a n : ℤ) = A328586 (n + 1)

end A328586

/-! ## A328586.P45943608643540443

`∩[A328585(n+1), A020739(n)]`
-/

namespace A328586.P45943608643540443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328585 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020739 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328586.P45943608643540443

namespace A328586

/-- `∩[A328585(n+1), A020739(n)]` -/
def P45943608643540443.Spec : Prop :=
  ∀ n, (P45943608643540443.a n : ℤ) = A328586 (n + 1)

end A328586

/-! ## A328586.P8855030909403950756

`∩[A328585(n+1), A064466(n)]`
-/

namespace A328586.P8855030909403950756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328585 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064466 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328586.P8855030909403950756

namespace A328586

/-- `∩[A328585(n+1), A064466(n)]` -/
def P8855030909403950756.Spec : Prop :=
  ∀ n, (P8855030909403950756.a n : ℤ) = A328586 (n + 1)

end A328586

/-! ## A328586.P4235476851295573885

`∩[A328585(n+1), A356609(n+1)]`
-/

namespace A328586.P4235476851295573885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328585 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356609 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328586.P4235476851295573885

namespace A328586

/-- `∩[A328585(n+1), A356609(n+1)]` -/
def P4235476851295573885.Spec : Prop :=
  ∀ n, (P4235476851295573885.a n : ℤ) = A328586 (n + 1)

end A328586

/-! ## A328586.P9706624720478556831

`filter[A328585(n+1), A000034(#)]`
-/

namespace A328586.P9706624720478556831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000034 (f1 j).toNat = 1) n)

end

end A328586.P9706624720478556831

namespace A328586

/-- `filter[A328585(n+1), A000034(#)]` -/
def P9706624720478556831.Spec : Prop :=
  ∀ n, P9706624720478556831.a n = A328586 (n + 1)

end A328586

/-! ## A328586.P1753510752031823210

`filter[A328585(n+1), A059841(#)]`
-/

namespace A328586.P1753510752031823210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059841 (f1 j).toNat = 1) n)

end

end A328586.P1753510752031823210

namespace A328586

/-- `filter[A328585(n+1), A059841(#)]` -/
def P1753510752031823210.Spec : Prop :=
  ∀ n, P1753510752031823210.a n = A328586 (n + 1)

end A328586

/-! ## A328586.P13961580268418207360

`filter[A328585(n+1), A232991(#)]`
-/

namespace A328586.P13961580268418207360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A232991 (f1 j).toNat = 1) n)

end

end A328586.P13961580268418207360

namespace A328586

/-- `filter[A328585(n+1), A232991(#)]` -/
def P13961580268418207360.Spec : Prop :=
  ∀ n, P13961580268418207360.a n = A328586 (n + 1)

end A328586

/-! ## A328586.P7701394812056849438

`filter[A328585(n+1), A267043(#)]`
-/

namespace A328586.P7701394812056849438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A328586.P7701394812056849438

namespace A328586

/-- `filter[A328585(n+1), A267043(#)]` -/
def P7701394812056849438.Spec : Prop :=
  ∀ n, P7701394812056849438.a n = A328586 (n + 1)

end A328586

/-! ## A328586.P16332209095800887343

`eq[A059841(n), A328590(n+1)]+1`
-/

namespace A328586.P16332209095800887343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328590 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A328586.P16332209095800887343

namespace A328586

/-- `eq[A059841(n), A328590(n+1)]+1` -/
def P16332209095800887343.Spec : Prop :=
  ∀ n, (P16332209095800887343.a n : ℤ) = A328586 (n + 1)

end A328586

/-! ## A328586.P11329392158827813243

`eq[A257993(2*(n+1)), A328578(n+1)]+1`
-/

namespace A328586.P11329392158827813243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257993 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328578 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A328586.P11329392158827813243

namespace A328586

/-- `eq[A257993(2*(n+1)), A328578(n+1)]+1` -/
def P11329392158827813243.Spec : Prop :=
  ∀ n, (P11329392158827813243.a n : ℤ) = A328586 (n + 1)

end A328586

/-! ## A328586.P17049645363784777458

`A014681(eq[A059841(n), A328590(n+1)])`
-/

namespace A328586.P17049645363784777458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328590 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A328586.P17049645363784777458

namespace A328586

/-- `A014681(eq[A059841(n), A328590(n+1)])` -/
def P17049645363784777458.Spec : Prop :=
  ∀ n, P17049645363784777458.a n = A328586 (n + 1)

end A328586

/-! ## A328586.P4476807655552417729

`∩[A328622(A328623(3*n)), A328633(n+1)]`
-/

namespace A328586.P4476807655552417729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328622 (A328623 (3 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328633 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328586.P4476807655552417729

namespace A328586

/-- `∩[A328622(A328623(3*n)), A328633(n+1)]` -/
def P4476807655552417729.Spec : Prop :=
  ∀ n, (P4476807655552417729.a n : ℤ) = A328586 (n + 1)

end A328586

/-!
# A328587: Numbers n for which A257993(A276086(A276086(n))) is less than A257993(n), where A276086 converts the primorial base expansion of n into its prime product form, and A257993 returns the index of the least prime not present in its argument.

The programs for A328587, there is no canonical definition to state claims against.
-/

/-! ## A328587.P45540182684309461

`∪[A328762(n+1), A328632(n+2)]`
-/

namespace A328587.P45540182684309461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328762 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328632 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A328587.P45540182684309461

/-! ## A328587.P154804945617122309

`lt[A328590(n+2), 0]+2`
-/

namespace A328587.P154804945617122309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328590 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A328587.P154804945617122309

/-! ## A328587.P12051486811566761360

`lt[A328590(A028310(n)), 0]`
-/

namespace A328587.P12051486811566761360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328590 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A328587.P12051486811566761360

/-! ## A328587.P3600998256269416519

`eq[A100051(n), A115951(A328578(n))]`
-/

namespace A328587.P3600998256269416519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100051 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115951 (A328578 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328587.P3600998256269416519

/-! ## A328587.P17556575234846784450

`eq[A067896(n), A351225(A328579(n))]`
-/

namespace A328587.P17556575234846784450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067896 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351225 (A328579 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328587.P17556575234846784450

/-! ## A328587.P6047149079448135104

`lt[A328578(n), A257993(A028310(n))]`
-/

namespace A328587.P6047149079448135104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328578 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257993 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328587.P6047149079448135104

/-! ## A328587.P7671517925096189647

`lt[A328590(A233583(n+1)), 0]`
-/

namespace A328587.P7671517925096189647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328590 (A233583 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A328587.P7671517925096189647

/-!
# A328588: Numbers n for which A257993(A276086(A276086(n))) is larger than A257993(n), where A276086 converts the primorial base expansion of n into its prime product form, and A257993 returns the index of the least prime not present in its argument.

The programs for A328588, the canonical program `A328588.P10081636936062892527` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328588 has offset 1).

The definition of A328588 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A328588.P10081636936062892527

`lt[0, A328590(1+n)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A328588

/-- `lt[0, A328590(1+n)]+1` -/
def P10081636936062892527.Spec : Prop :=
  ∀ n, (P10081636936062892527.a n : ℤ) = A328588 (n + 1)

theorem P10081636936062892527.correct : P10081636936062892527.Spec := by
  intro n
  simp only [A328588, Nat.add_sub_cancel]

end A328588

/-! ## A328588.P4620307169630735428

`∪[A047235(n+1), A328589(n+1)]`
-/

namespace A328588.P4620307169630735428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047235 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328589 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A328588.P4620307169630735428

namespace A328588

/-- `∪[A047235(n+1), A328589(n+1)]` -/
def P4620307169630735428.Spec : Prop :=
  ∀ n, (P4620307169630735428.a n : ℤ) = A328588 (n + 1)

end A328588

/-! ## A328588.P5918837744309836843

`lt[0, A328590(A028310(n))]`
-/

namespace A328588.P5918837744309836843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328590 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A328588.P5918837744309836843

namespace A328588

/-- `lt[0, A328590(A028310(n))]` -/
def P5918837744309836843.Spec : Prop :=
  ∀ n, (P5918837744309836843.a n : ℤ) = A328588 (n + 1)

end A328588

/-! ## A328588.P18402636849208449999

`A014681(lt[0, A328590(n+1)])`
-/

namespace A328588.P18402636849208449999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328590 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A328588.P18402636849208449999

namespace A328588

/-- `A014681(lt[0, A328590(n+1)])` -/
def P18402636849208449999.Spec : Prop :=
  ∀ n, P18402636849208449999.a n = A328588 (n + 1)

end A328588

/-! ## A328588.P3965231632848389977

`lt[A257993(A233583(n+1)), A328578(n)]`
-/

namespace A328588.P3965231632848389977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257993 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328578 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328588.P3965231632848389977

namespace A328588

/-- `lt[A257993(A233583(n+1)), A328578(n)]` -/
def P3965231632848389977.Spec : Prop :=
  ∀ n, (P3965231632848389977.a n : ℤ) = A328588 (n + 1)

end A328588

/-! ## A328588.P3742496590716536883

`lt[A257993(A328613(n)), A328578(n)]`
-/

namespace A328588.P3742496590716536883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257993 (A328613 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328578 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328588.P3742496590716536883

namespace A328588

/-- `lt[A257993(A328613(n)), A328578(n)]` -/
def P3742496590716536883.Spec : Prop :=
  ∀ n, (P3742496590716536883.a n : ℤ) = A328588 (n + 1)

end A328588

/-!
# A328589: Numbers n that are multiples of 6 and for which A257993(A276086(A276086(n))) is larger than A257993(n), where A276086 converts the primorial base expansion of n into its prime product form, and A257993 returns the index of the least prime not present in its argument.

The programs for A328589, the canonical program `A328589.P373202546557108692` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328589 has offset 1).

The definition of A328589 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 410 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A328589.P373202546557108692

`filter[A328588(n+1), A079979(#)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A328589

/-- `filter[A328588(n+1), A079979(#)]` -/
def P373202546557108692.Spec : Prop :=
  ∀ n, P373202546557108692.a n = A328589 (n + 1)

theorem P373202546557108692.correct : P373202546557108692.Spec := by
  intro n
  simp only [A328589, Nat.add_sub_cancel]

end A328589

/-! ## A328589.P15589520857913044503

`filter[A328588(n+1), A093719(#)]`
-/

namespace A328589.P15589520857913044503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A093719 (f1 j).toNat = 1) n)

end

end A328589.P15589520857913044503

namespace A328589

/-- `filter[A328588(n+1), A093719(#)]` -/
def P15589520857913044503.Spec : Prop :=
  ∀ n, P15589520857913044503.a n = A328589 (n + 1)

end A328589

/-! ## A328589.P11325873216919800014

`filter[A328588(n+1), A358842(#)]`
-/

namespace A328589.P11325873216919800014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358842 (f1 j).toNat = 1) n)

end

end A328589.P11325873216919800014

namespace A328589

/-- `filter[A328588(n+1), A358842(#)]` -/
def P11325873216919800014.Spec : Prop :=
  ∀ n, P11325873216919800014.a n = A328589 (n + 1)

end A328589

/-! ## A328589.P9630772319256549240

`∩[A328588(n+1), A008458(n)]`
-/

namespace A328589.P9630772319256549240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P9630772319256549240

namespace A328589

/-- `∩[A328588(n+1), A008458(n)]` -/
def P9630772319256549240.Spec : Prop :=
  ∀ n, (P9630772319256549240.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P9612772761345448336

`∩[A328588(n+1), A008486(n)]`
-/

namespace A328589.P9612772761345448336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P9612772761345448336

namespace A328589

/-- `∩[A328588(n+1), A008486(n)]` -/
def P9612772761345448336.Spec : Prop :=
  ∀ n, (P9612772761345448336.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P9486885257020515749

`∩[A328588(n+1), A008585(n)]`
-/

namespace A328589.P9486885257020515749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P9486885257020515749

namespace A328589

/-- `∩[A328588(n+1), A008585(n)]` -/
def P9486885257020515749.Spec : Prop :=
  ∀ n, (P9486885257020515749.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P10315130666005436529

`∩[A328588(n+1), A008588(n)]`
-/

namespace A328589.P10315130666005436529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P10315130666005436529

namespace A328589

/-- `∩[A328588(n+1), A008588(n)]` -/
def P10315130666005436529.Spec : Prop :=
  ∀ n, (P10315130666005436529.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P6659863304126307458

`∩[A328588(n+1), A008597(n)]`
-/

namespace A328589.P6659863304126307458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008597 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P6659863304126307458

namespace A328589

/-- `∩[A328588(n+1), A008597(n)]` -/
def P6659863304126307458.Spec : Prop :=
  ∀ n, (P6659863304126307458.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P11700462356724602150

`∩[A328588(n+1), A249674(n)]`
-/

namespace A328589.P11700462356724602150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249674 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P11700462356724602150

namespace A328589

/-- `∩[A328588(n+1), A249674(n)]` -/
def P11700462356724602150.Spec : Prop :=
  ∀ n, (P11700462356724602150.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P6481868280540025267

`∩[A328588(n+1), A319451(n)]`
-/

namespace A328589.P6481868280540025267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319451 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P6481868280540025267

namespace A328589

/-- `∩[A328588(n+1), A319451(n)]` -/
def P6481868280540025267.Spec : Prop :=
  ∀ n, (P6481868280540025267.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P15450035599452101770

`∩[A047225(n+1), A328588(n+1)]`
-/

namespace A328589.P15450035599452101770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047225 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P15450035599452101770

namespace A328589

/-- `∩[A047225(n+1), A328588(n+1)]` -/
def P15450035599452101770.Spec : Prop :=
  ∀ n, (P15450035599452101770.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P3372572234306043240

`∩[A047264(n+1), A328588(n+1)]`
-/

namespace A328589.P3372572234306043240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P3372572234306043240

namespace A328589

/-- `∩[A047264(n+1), A328588(n+1)]` -/
def P3372572234306043240.Spec : Prop :=
  ∀ n, (P3372572234306043240.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P4081609755150447185

`∩[A267747(n+1), A328588(n+1)]`
-/

namespace A328589.P4081609755150447185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P4081609755150447185

namespace A328589

/-- `∩[A267747(n+1), A328588(n+1)]` -/
def P4081609755150447185.Spec : Prop :=
  ∀ n, (P4081609755150447185.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P14335796089891254720

`∩[A358843(n+1), A328588(n+1)]`
-/

namespace A328589.P14335796089891254720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358843 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P14335796089891254720

namespace A328589

/-- `∩[A358843(n+1), A328588(n+1)]` -/
def P14335796089891254720.Spec : Prop :=
  ∀ n, (P14335796089891254720.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P14764565543871433021

`∩[A315670(n), A328588(n+1)]`
-/

namespace A328589.P14764565543871433021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315670 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P14764565543871433021

namespace A328589

/-- `∩[A315670(n), A328588(n+1)]` -/
def P14764565543871433021.Spec : Prop :=
  ∀ n, (P14764565543871433021.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P13265362479951744341

`∩[A314742(n), A328588(n+1)]`
-/

namespace A328589.P13265362479951744341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314742 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P13265362479951744341

namespace A328589

/-- `∩[A314742(n), A328588(n+1)]` -/
def P13265362479951744341.Spec : Prop :=
  ∀ n, (P13265362479951744341.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P4276711418092341614

`∩[A315075(n), A328588(n+1)]`
-/

namespace A328589.P4276711418092341614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315075 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P4276711418092341614

namespace A328589

/-- `∩[A315075(n), A328588(n+1)]` -/
def P4276711418092341614.Spec : Prop :=
  ∀ n, (P4276711418092341614.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P12158770313323183761

`∩[A314015(n), A328588(n+1)]`
-/

namespace A328589.P12158770313323183761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314015 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P12158770313323183761

namespace A328589

/-- `∩[A314015(n), A328588(n+1)]` -/
def P12158770313323183761.Spec : Prop :=
  ∀ n, (P12158770313323183761.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P14149446420330131631

`∩[A315405(n), A328588(n+1)]`
-/

namespace A328589.P14149446420330131631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315405 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P14149446420330131631

namespace A328589

/-- `∩[A315405(n), A328588(n+1)]` -/
def P14149446420330131631.Spec : Prop :=
  ∀ n, (P14149446420330131631.a n : ℤ) = A328589 (n + 1)

end A328589

/-! ## A328589.P11421366260836683736

`∩[A328588(n+1), A314674(n)]`
-/

namespace A328589.P11421366260836683736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314674 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328589.P11421366260836683736

namespace A328589

/-- `∩[A328588(n+1), A314674(n)]` -/
def P11421366260836683736.Spec : Prop :=
  ∀ n, (P11421366260836683736.a n : ℤ) = A328589 (n + 1)

end A328589

/-!
# A328590: a(n) = A328578(n) - A257993(n).

The programs for A328590, the canonical program `A328590.P8827274293649045110` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328590 has offset 1).

The definition of A328590 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A328590.P8827274293649045110

`A328578(n+1)-A257993(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A328590

/-- `A328578(n+1)-A257993(n+1)` -/
def P8827274293649045110.Spec : Prop :=
  ∀ n, P8827274293649045110.a n = A328590 (n + 1)

theorem P8827274293649045110.correct : P8827274293649045110.Spec := by
  intro n
  simp only [A328590, Nat.add_sub_cancel]

end A328590

/-! ## A328590.P3598852034077621175

`∑{d}[n+1, A063524(#-1)*A328591((n+1)/#)]`
-/

namespace A328590.P3598852034077621175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A063524 (d - 1) * A328591 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A328590.P3598852034077621175

namespace A328590

/-- `∑{d}[n+1, A063524(#-1)*A328591((n+1)/#)]` -/
def P3598852034077621175.Spec : Prop :=
  ∀ n, P3598852034077621175.a n = A328590 (n + 1)

end A328590

/-! ## A328590.P11743068825131937785

`A000035(n)*A328591(A008619(n))`
-/

namespace A328590.P11743068825131937785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A328591 (A008619 n).toNat

end

end A328590.P11743068825131937785

namespace A328590

/-- `A000035(n)*A328591(A008619(n))` -/
def P11743068825131937785.Spec : Prop :=
  ∀ n, P11743068825131937785.a n = A328590 (n + 1)

end A328590

/-! ## A328590.P11650310951591078343

`A000035(n)*A328591(A032742(n+1))`
-/

namespace A328590.P11650310951591078343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n * A328591 (A032742 (n + 1)).toNat

end

end A328590.P11650310951591078343

namespace A328590

/-- `A000035(n)*A328591(A032742(n+1))` -/
def P11650310951591078343.Spec : Prop :=
  ∀ n, P11650310951591078343.a n = A328590 (n + 1)

end A328590

/-! ## A328590.P5290403576413289808

`A000720(A328579(n+1))-A257993(n+1)`
-/

namespace A328590.P5290403576413289808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A328579 (n + 1)).toNat - A257993 (n + 1)

end

end A328590.P5290403576413289808

namespace A328590

/-- `A000720(A328579(n+1))-A257993(n+1)` -/
def P5290403576413289808.Spec : Prop :=
  ∀ n, P5290403576413289808.a n = A328590 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5290403576413289808.correct : P5290403576413289808.Spec := by
  sequence_tactic Tactics.offset_window_closers [A328590] [A328590.P5290403576413289808.a, A328590.P8827274293649045110.a] []

end A328590

/-! ## A328590.P2800621815659454229

`A252735(A328579(n+1))-A276084(n+1)`
-/

namespace A328590.P2800621815659454229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252735 (A328579 (n + 1)).toNat - A276084 (n + 1)

end

end A328590.P2800621815659454229

namespace A328590

/-- `A252735(A328579(n+1))-A276084(n+1)` -/
def P2800621815659454229.Spec : Prop :=
  ∀ n, P2800621815659454229.a n = A328590 (n + 1)

end A328590

/-! ## A328590.P48114504720213078

`A328570(A328843(n+1))-A257993(n+1)`
-/

namespace A328590.P48114504720213078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328570 (A328843 (n + 1)).toNat - A257993 (n + 1)

end

end A328590.P48114504720213078

namespace A328590

/-- `A328570(A328843(n+1))-A257993(n+1)` -/
def P48114504720213078.Spec : Prop :=
  ∀ n, P48114504720213078.a n = A328590 (n + 1)

end A328590

/-! ## A328590.P10001730467780591709

`A328570(A276086(n+1))-A257993(n+1)`
-/

namespace A328590.P10001730467780591709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328570 (A276086 (n + 1)).toNat - A257993 (n + 1)

end

end A328590.P10001730467780591709

namespace A328590

/-- `A328570(A276086(n+1))-A257993(n+1)` -/
def P10001730467780591709.Spec : Prop :=
  ∀ n, P10001730467780591709.a n = A328590 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10001730467780591709.correct : P10001730467780591709.Spec := by
  sequence_tactic Tactics.offset_window_closers [A328590] [A328590.P10001730467780591709.a, A328590.P8827274293649045110.a] []

end A328590

/-! ## A328590.P3156211251193697891

`A328570(A276086(n+1))-(A276084(n+1)+1)`
-/

namespace A328590.P3156211251193697891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328570 (A276086 (n + 1)).toNat - (A276084 (n + 1) + 1)

end

end A328590.P3156211251193697891

namespace A328590

/-- `A328570(A276086(n+1))-(A276084(n+1)+1)` -/
def P3156211251193697891.Spec : Prop :=
  ∀ n, P3156211251193697891.a n = A328590 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3156211251193697891.correct : P3156211251193697891.Spec := by
  intro n
  simp only [A328590, Nat.add_sub_cancel, A328590.P3156211251193697891.a, A328590.P8827274293649045110.a, A257993, A257993.P18260690725132556195.a, A276084, A276084.P15799807898370521007.a, A276086, A276086.P2628529171982043184.a, A328570, A328570.P10584659979539038631.a, A328578, A328578.P14545407316775729051.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A002110, A002110.P13704446489392701398.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276087, A276087.P17592427309525219855.a, A326810, A326810.P2710750494919610109.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A328590

/-!
# A328591: Even bisection of A328590: a(n) = A328578(2n) - A257993(2n).

The programs for A328591, the canonical program `A328591.P11605218982399631762` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A328591 has offset 1).

The definition of A328591 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A328591.P7440596262623930377

`A328590(2*(n+1))`
-/

namespace A328591.P7440596262623930377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328590 (2 * (n + 1))

end

end A328591.P7440596262623930377

namespace A328591

/-- `A328590(2*(n+1))` -/
def P7440596262623930377.Spec : Prop :=
  ∀ n, P7440596262623930377.a n = A328591 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7440596262623930377.correct : P7440596262623930377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A328591] [A328591.P7440596262623930377.a, A328591.P11605218982399631762.a] [A257993, A257993.P18260690725132556195.a, A328578, A328578.P14545407316775729051.a, A328590, A328590.P8827274293649045110.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276087, A276087.P17592427309525219855.a, A276086, A276086.P2628529171982043184.a, A002110, A002110.P13704446489392701398.a, A276084, A276084.P15799807898370521007.a]

end A328591

/-! ## A328591.P11605218982399631762

`A328578(2*(n+1))-A257993(2*(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A328591

/-- `A328578(2*(n+1))-A257993(2*(n+1))` -/
def P11605218982399631762.Spec : Prop :=
  ∀ n, P11605218982399631762.a n = A328591 (n + 1)

theorem P11605218982399631762.correct : P11605218982399631762.Spec := by
  intro n
  simp only [A328591, Nat.add_sub_cancel]

end A328591

/-! ## A328591.P10892960885923877403

`A328590(A103517(n))+A000007(n)`
-/

namespace A328591.P10892960885923877403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328590 (A103517 n).toNat + A000007 n

end

end A328591.P10892960885923877403

namespace A328591

/-- `A328590(A103517(n))+A000007(n)` -/
def P10892960885923877403.Spec : Prop :=
  ∀ n, P10892960885923877403.a n = A328591 (n + 1)

end A328591

/-! ## A328591.P4967870094186623068

`A328590(A103517(n))+and(1, A053191(n+1))`
-/

namespace A328591.P4967870094186623068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328590 (A103517 n).toNat + Int.land 1 (A053191 (n + 1))

end

end A328591.P4967870094186623068

namespace A328591

/-- `A328590(A103517(n))+and(1, A053191(n+1))` -/
def P4967870094186623068.Spec : Prop :=
  ∀ n, P4967870094186623068.a n = A328591 (n + 1)

end A328591

/-!
# A328592: Numbers whose binary expansion has all different lengths of runs of 1's.

The programs for A328592, there is no canonical definition to state claims against.
-/

/-! ## A328592.P11703513290169552703

`eq[1, ∏{e}[A246029(n), #]]`
-/

namespace A328592.P11703513290169552703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246029 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328592.P11703513290169552703

/-! ## A328592.P15533860613508545552

`eq[0, A046660(A072272(n))]`
-/

namespace A328592.P15533860613508545552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (A072272 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328592.P15533860613508545552

/-! ## A328592.P15508056423989380494

`eq[0, A046660(A246029(n))]`
-/

namespace A328592.P15508056423989380494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (A246029 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328592.P15508056423989380494

/-! ## A328592.P11537989025401014255

`eq[0, A078771(A253069(n))]`
-/

namespace A328592.P11537989025401014255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078771 (A253069 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328592.P11537989025401014255

/-! ## A328592.P9216556360982538417

`eq[0, A380955(A255454(n))]`
-/

namespace A328592.P9216556360982538417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380955 (A255454 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328592.P9216556360982538417

/-! ## A328592.P5416425110222918622

`lt[A335452(A278222(n)), 2]`
-/

namespace A328592.P5416425110222918622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335452 (A278222 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A328592.P5416425110222918622

/-! ## A328592.P9848074143502289900

`eq[1, A327499(A005940(n+1))]`
-/

namespace A328592.P9848074143502289900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327499 (A005940 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328592.P9848074143502289900

/-! ## A328592.P2999168656871598231

`eq[1, A008966(A246029(2*n))]`
-/

namespace A328592.P2999168656871598231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (A246029 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328592.P2999168656871598231

/-! ## A328592.P9725076902120508392

`eq[0, A056170(A151885(2*n+1))]`
-/

namespace A328592.P9725076902120508392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A151885 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328592.P9725076902120508392

/-! ## A328592.P6682214914145179765

`eq[A001221(A246029(n)), A069010(n)]`
-/

namespace A328592.P6682214914145179765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A246029 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328592.P6682214914145179765

/-!
# A328593: Numbers whose binary indices have no consecutive divisible parts.

The programs for A328593, there is no canonical definition to state claims against.
-/

/-! ## A328593.P9381009368396105353

`record[floor(n/6)*A104234(n)]`
-/

namespace A328593.P9381009368396105353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋ * A104234 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A328593.P9381009368396105353

/-! ## A328593.P2354320541786274830

`lt[A273104(3*(n+1)), Δ[A269715(3*n)]]`
-/

namespace A328593.P2354320541786274830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273104 (3 * (n + 1))

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269715 (3 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328593.P2354320541786274830

/-! ## A328593.P16921806114589116896

`lt[A080033(n), A080067(A306149(n))]`
-/

namespace A328593.P16921806114589116896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080033 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080067 (A306149 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328593.P16921806114589116896

/-! ## A328593.P12214471340123318157

`lt[A271200(n), A358221(A000040(n+1))]`
-/

namespace A328593.P12214471340123318157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271200 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358221 (A000040 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328593.P12214471340123318157

/-! ## A328593.P17540290671908202101

`lt[A032741(A333218(n+1)), A304442(n)]`
-/

namespace A328593.P17540290671908202101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A333218 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304442 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328593.P17540290671908202101

/-!
# A328594: Numbers whose binary expansion is aperiodic.

The programs for A328594, there is no canonical definition to state claims against.
-/

/-! ## A328594.P4733070410044980150

`comp[A121016(1+n)]`
-/

namespace A328594.P4733070410044980150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121016 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A328594.P4733070410044980150

/-! ## A328594.P4666450387079035271

`lt[log(n+1), A341766(n)]`
-/

namespace A328594.P4666450387079035271
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (n + 1 : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341766 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A328594.P4666450387079035271

/-! ## A328594.P16539857479071116375

`lt[n, exp(A302291(n))]`
-/

namespace A328594.P16539857479071116375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (A302291 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A328594.P16539857479071116375

/-! ## A328594.P669748470311466165

`lt[log(A028310(n)), A302291(n)]`
-/

namespace A328594.P669748470311466165
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A028310 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302291 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A328594.P669748470311466165

/-! ## A328594.P18134686773517207377

`eq[A070939(n), A302291(n)]`
-/

namespace A328594.P18134686773517207377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302291 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328594.P18134686773517207377

/-! ## A328594.P7219324735354219579

`lt[A000523(n+1), A302291(n)+1]`
-/

namespace A328594.P7219324735354219579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302291 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328594.P7219324735354219579

/-! ## A328594.P17898714727612029574

`eq[1, A138904(n)]`
-/

namespace A328594.P17898714727612029574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138904 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328594.P17898714727612029574

/-! ## A328594.P12459371777586147899

`eq[a(and(n, n-1))+1, A333632(n)]` with `a(0)=0`
-/

namespace A328594.P12459371777586147899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333632 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328594.P12459371777586147899

/-! ## A328594.P6962024697690759063

`eq[A000120(n), A333632(n)]`
-/

namespace A328594.P6962024697690759063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333632 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328594.P6962024697690759063

/-! ## A328594.P8878442866738623159

`lt[A138904(A325829(n)), 2]`
-/

namespace A328594.P8878442866738623159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138904 (A325829 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A328594.P8878442866738623159

/-!
# A328595: Numbers whose reversed binary expansion is a necklace.

The programs for A328595, there is no canonical definition to state claims against.
-/

/-! ## A328595.P10929731813254368627

`eq[A325401(n+1), A331856(n+1)]+1`
-/

namespace A328595.P10929731813254368627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331856 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A328595.P10929731813254368627

/-! ## A328595.P1246241771854068151

`eq[A030101(n+1), A331856(n+1)]+1`
-/

namespace A328595.P1246241771854068151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331856 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A328595.P1246241771854068151

/-! ## A328595.P16090394241015256372

`eq[1, A001221(A348268(n))]`
-/

namespace A328595.P16090394241015256372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A348268 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328595.P16090394241015256372

/-! ## A328595.P16355995688445298561

`lt[A001221(A348268(n+1)), 2]+1`
-/

namespace A328595.P16355995688445298561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A348268 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A328595.P16355995688445298561

/-! ## A328595.P2035596719675324276

`lt[A014709(n), A014963(A348268(n))]`
-/

namespace A328595.P2035596719675324276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014709 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A348268 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328595.P2035596719675324276

/-! ## A328595.P11997477268567388290

`lt[A040001(n), A014963(A348268(n))]`
-/

namespace A328595.P11997477268567388290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A348268 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328595.P11997477268567388290

/-! ## A328595.P4507393797001494275

`lt[A054977(n), A014963(A348268(n))]`
-/

namespace A328595.P4507393797001494275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A348268 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328595.P4507393797001494275

/-! ## A328595.P4517543838340044593

`lt[A304042(n), A014963(A348268(n))]`
-/

namespace A328595.P4517543838340044593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304042 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A348268 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328595.P4517543838340044593

/-! ## A328595.P12035590966653913038

`lt[atan(A000040(n+1)), A014963(A348268(n))]`
-/

namespace A328595.P12035590966653913038
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (A000040 (n + 1) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A348268 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A328595.P12035590966653913038

/-! ## A328595.P16026772330899191443

`∪[A328596(n+1), A334274(n+2)]`
-/

namespace A328595.P16026772330899191443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328596 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334274 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A328595.P16026772330899191443

/-!
# A328596: Numbers whose reversed binary expansion is a Lyndon word (aperiodic necklace).

The programs for A328596, there is no canonical definition to state claims against.
-/

/-! ## A328596.P13085612688143672789

`∩[A091065(n+1), A328595(n+1)]`
-/

namespace A328596.P13085612688143672789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091065 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328595 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328596.P13085612688143672789

/-! ## A328596.P13509911461077196783

`∩[A328594(n+1), A328595(n+1)]`
-/

namespace A328596.P13509911461077196783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328594 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328595 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A328596.P13509911461077196783

/-! ## A328596.P18169201545445297466

`eq[1, A001065(A348268(n))]`
-/

namespace A328596.P18169201545445297466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (A348268 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328596.P18169201545445297466

/-! ## A328596.P16889348725576485928

`lt[A000005(A348268(1+n)), 3]+1`
-/

namespace A328596.P16889348725576485928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A348268 (1 + n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A328596.P16889348725576485928

/-! ## A328596.P10537717467629952986

`eq[A000007(n), A097974(A348268(n))]`
-/

namespace A328596.P10537717467629952986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097974 (A348268 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A328596.P10537717467629952986

/-! ## A328596.P14592313681323711547

`lt[A000040(n+1), A014963(A348268(n))²]`
-/

namespace A328596.P14592313681323711547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A348268 n).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A328596.P14592313681323711547

/-! ## A328596.P10383496085616631822

`eq[2, A211100(A145341(1+n))]`
-/

namespace A328596.P10383496085616631822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211100 (A145341 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328596.P10383496085616631822

/-! ## A328596.P130079680912673834

`eq[2, A001222(A348268(2*n+1))]`
-/

namespace A328596.P130079680912673834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A348268 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A328596.P130079680912673834

/-!
# A328597: Number of necklace compositions of n where every pair of adjacent parts (including the last with the first) is relatively prime.

The programs for A328597, there is no canonical definition to state claims against.
-/

/-! ## A328597.P12098912414939151472

`∑{d}[1+n, A328669(#)]`
-/

namespace A328597.P12098912414939151472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A328669 d

end

end A328597.P12098912414939151472

/-! ## A328597.P11582549784035252566

`A318728(A028310(n)+1)-1`
-/

namespace A328597.P11582549784035252566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318728 (A028310 n + 1).toNat - 1

end

end A328597.P11582549784035252566

/-! ## A328597.P15694599684683216753

`A318728(1+n)+A057428(n)`
-/

namespace A328597.P15694599684683216753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318728 (1 + n) + A057428 n

end

end A328597.P15694599684683216753

/-! ## A328597.P4351180298715012151

`A318728(n+1)-A057427(n)`
-/

namespace A328597.P4351180298715012151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318728 (n + 1) - A057427 n

end

end A328597.P4351180298715012151

/-! ## A328597.P17314297383753086184

`A318728(n+1)-A178334(n)`
-/

namespace A328597.P17314297383753086184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318728 (n + 1) - A178334 n

end

end A328597.P17314297383753086184

/-! ## A328597.P18162090574972951186

`A318728(n+1)-char[A052938(n)]`
-/

namespace A328597.P18162090574972951186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318728 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A328597.P18162090574972951186

/-! ## A328597.P6191628648250948200

`A318728(n+1)-char[A000463(n+1)]`
-/

namespace A328597.P6191628648250948200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318728 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A328597.P6191628648250948200

/-! ## A328597.P7130492687521091718

`A318728(n+1)-and(1, A000040(n+1))`
-/

namespace A328597.P7130492687521091718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318728 (n + 1) - Int.land 1 (A000040 (n + 1))

end

end A328597.P7130492687521091718

/-! ## A328597.P8549709626034843938

`A318728(n+1)-and(1, ∑[A000031(n+1)])`
-/

namespace A328597.P8549709626034843938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318728 (n + 1) - Int.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A328597.P8549709626034843938

/-! ## A328597.P8971789893594826381

`A318728(n+1)-A327104(A001222(2*n+1))`
-/

namespace A328597.P8971789893594826381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318728 (n + 1) - A327104 (A001222 (2 * n + 1)).toNat

end

end A328597.P8971789893594826381

/-! ## A328597.P9588246290669648326

`A318728(n+1)+A328609(n+1)-A318748(n+1)`
-/

namespace A328597.P9588246290669648326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318728 (n + 1) + (A328609 (n + 1) - A318748 (n + 1))

end

end A328597.P9588246290669648326

/-!
# A328598: Number of compositions of n with no part circularly followed by a divisor.

The programs for A328598, there is no canonical definition to state claims against.
-/

/-! ## A328598.P15972378260522593836

`A318726(A028310(n))+A057428(n)`
-/

namespace A328598.P15972378260522593836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318726 (A028310 n).toNat + A057428 n

end

end A328598.P15972378260522593836

/-! ## A328598.P1870716644363484425

`A318726(A028310(n))-A057427(n)`
-/

namespace A328598.P1870716644363484425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318726 (A028310 n).toNat - A057427 n

end

end A328598.P1870716644363484425

/-! ## A328598.P2429059269593106874

`A318726(A233583(1+n))+A057428(n)`
-/

namespace A328598.P2429059269593106874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318726 (A233583 (1 + n)).toNat + A057428 n

end

end A328598.P2429059269593106874

/-! ## A328598.P2342189717444426229

`A318726(A233583(n+1))-A057427(n)`
-/

namespace A328598.P2342189717444426229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318726 (A233583 (n + 1)).toNat - A057427 n

end

end A328598.P2342189717444426229

/-! ## A328598.P4681081705421283377

`A318726(A233583(n+1))-char[A000463(n+1)]`
-/

namespace A328598.P4681081705421283377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318726 (A233583 (n + 1)).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A328598.P4681081705421283377

/-! ## A328598.P15400650211057341908

`A318726(A233583(n+1))-A001222(A008578(n+1))`
-/

namespace A328598.P15400650211057341908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318726 (A233583 (n + 1)).toNat - A001222 (A008578 (n + 1)).toNat

end

end A328598.P15400650211057341908

/-!
# A328599: Number of compositions of n with no part circularly followed by a divisor or a multiple.

The programs for A328599, there is no canonical definition to state claims against.
-/

/-! ## A328599.P15185405336254932902

`A318727(n)-a(A057427(n)-1)` with `a(0)=1`
-/

namespace A328599.P15185405336254932902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A318727 n - a (A057427 n - 1).toNat

end

end A328599.P15185405336254932902

/-! ## A328599.P16389736638456238390

`A318727(abs(1-n)+1)-A057427(n)`
-/

namespace A328599.P16389736638456238390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318727 (|1 - (n : ℤ)| + 1).toNat - A057427 n

end

end A328599.P16389736638456238390

/-! ## A328599.P13339461437067199076

`A318727(A233583(n+1))-n²%(n+1)`
-/

namespace A328599.P13339461437067199076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318727 (A233583 (n + 1)).toNat - ((n ^ 2 % (n + 1) : ℕ) : ℤ)

end

end A328599.P13339461437067199076

/-! ## A328599.P5600526887521033211

`A318727(A233583(n+1))+A057428(n)`
-/

namespace A328599.P5600526887521033211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318727 (A233583 (n + 1)).toNat + A057428 n

end

end A328599.P5600526887521033211

/-! ## A328599.P7503604570903687134

`A318727(A233583(n+1))-A112347(n)²`
-/

namespace A328599.P7503604570903687134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318727 (A233583 (n + 1)).toNat - A112347 n ^ 2

end

end A328599.P7503604570903687134

/-! ## A328599.P14308294315467236127

`A318727(A233583(n+1))-char[A305303(n)]`
-/

namespace A328599.P14308294315467236127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305303 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318727 (A233583 (n + 1)).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A328599.P14308294315467236127

/-! ## A328599.P3856904239829040704

`A318727(A233583(n+1))-char[A277813(n+1)]`
-/

namespace A328599.P3856904239829040704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277813 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318727 (A233583 (n + 1)).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A328599.P3856904239829040704

/-! ## A328599.P5790270439294367137

`A318727(A233583(n+1))-A112347(n²)`
-/

namespace A328599.P5790270439294367137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318727 (A233583 (n + 1)).toNat - A112347 (n ^ 2)

end

end A328599.P5790270439294367137

