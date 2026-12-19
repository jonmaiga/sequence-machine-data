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
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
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
import Seq.Opaque.C009
import Seq.Opaque.C010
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
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A036502: Numerator of n^(n-2)/n!.

The programs for A036502, there is no canonical definition to state claims against.
-/

/-! ## A036502.P3265189323417797622

`round(A036505(n)/(n+1)²)`
-/

namespace A036502.P3265189323417797622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A036505 n : ℚ) / ((n + 1) ^ 2 : ℚ))

end

end A036502.P3265189323417797622

/-! ## A036502.P17415743337699479665

`ceil(A036504(n+1)/(n+1))`
-/

namespace A036502.P17415743337699479665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A036504 (n + 1) : ℚ) / (n + 1 : ℚ)⌉

end

end A036502.P17415743337699479665

/-! ## A036502.P10120277902035906628

`ceil(abs(A227831(1+n))/(n+1))`
-/

namespace A036502.P10120277902035906628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(|A227831 (1 + n)| : ℚ) / (n + 1 : ℚ)⌉

end

end A036502.P10120277902035906628

/-! ## A036502.P12096733724247380549

`round(abs(A227831(n+1))/(n+1))`
-/

namespace A036502.P12096733724247380549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((|A227831 (n + 1)| : ℚ) / (n + 1 : ℚ))

end

end A036502.P12096733724247380549

/-! ## A036502.P4228921607142159489

`round(A036504(n+1)/A000027(n+1))`
-/

namespace A036502.P4228921607142159489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A036504 (n + 1) : ℚ) / (A000027 (n + 1) : ℚ))

end

end A036502.P4228921607142159489

/-! ## A036502.P7587618748291848568

`round(A000272(n+1)/A051696(n+1))`
-/

namespace A036502.P7587618748291848568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000272 (n + 1) : ℚ) / (A051696 (n + 1) : ℚ))

end

end A036502.P7587618748291848568

/-! ## A036502.P10650087273680728100

`ceil(A105599(A000124(n))/A051696(n+1))`
-/

namespace A036502.P10650087273680728100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A105599 (A000124 n).toNat : ℚ) / (A051696 (n + 1) : ℚ)⌉

end

end A036502.P10650087273680728100

/-!
# A036503: Denominator of n^(n-2)/n!.

The programs for A036503, there is no canonical definition to state claims against.
-/

/-! ## A036503.P15405108777279641124

`char[1]+n!/∏{p}[n+1, #^val((n-1)!, #)]`
-/

namespace A036503.P15405108777279641124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℚ) + (Nat.factorial n : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p ^ SequenceMachineLib.valuation (Nat.factorial ((n : ℤ) - 1).toNat) p : ℕ) : ℚ)

end

end A036503.P15405108777279641124

/-! ## A036503.P8186076599701649045

`A095996(1+char[1]+n)`
-/

namespace A036503.P8186076599701649045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095996 (1 + ((if ∃ j, f1 j = n then 1 else 0) + n))

end

end A036503.P8186076599701649045

/-! ## A036503.P16448575937313999562

`C(2, n)!*A095996(n+1)`
-/

namespace A036503.P16448575937313999562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (Nat.choose 2 n) : ℤ) * A095996 (n + 1)

end

end A036503.P16448575937313999562

/-! ## A036503.P13908589988207014644

`A095996(n+1)+A063524(n)`
-/

namespace A036503.P13908589988207014644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095996 (n + 1) + A063524 n

end

end A036503.P13908589988207014644

/-! ## A036503.P3164391998044141040

`A173185(n)%3*A095996(n+1)`
-/

namespace A036503.P3164391998044141040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A173185 n) 3 * A095996 (n + 1)

end

end A036503.P3164391998044141040

/-! ## A036503.P4376322453739400719

`A353477(A332225(n+1))+A095996(n+1)`
-/

namespace A036503.P4376322453739400719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353477 (A332225 (n + 1)).toNat + A095996 (n + 1)

end

end A036503.P4376322453739400719

/-! ## A036503.P15282602254602914612

`A014963(A014847(n+1))*A095996(n+1)`
-/

namespace A036503.P15282602254602914612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A014847 (n + 1)).toNat * A095996 (n + 1)

end

end A036503.P15282602254602914612

/-! ## A036503.P8023326893608063579

`lcm(A007318(A074828(n+1)), A095996(n+1))`
-/

namespace A036503.P8023326893608063579
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007318 (A074828 (n + 1)).toNat) (A095996 (n + 1))

end

end A036503.P8023326893608063579

/-! ## A036503.P17563386002710724240

`A095996(n+1)-(A154955(n+2)+A154955(n+1))`
-/

namespace A036503.P17563386002710724240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095996 (n + 1) - (A154955 (n + 2) + A154955 (n + 1))

end

end A036503.P17563386002710724240

/-! ## A036503.P17579318620936248613

`A295976(A258881(n))+A095996(n+1)`
-/

namespace A036503.P17579318620936248613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295976 (A258881 n).toNat + A095996 (n + 1)

end

end A036503.P17579318620936248613

/-!
# A036504: Numerator of n^(n-1)/n!.

The programs for A036504, there is no canonical definition to state claims against.
-/

/-! ## A036504.P11501600064279484481

`abs(A227831(1+n))`
-/

namespace A036504.P11501600064279484481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A227831 (1 + n)|

end

end A036504.P11501600064279484481

/-! ## A036504.P2284654771398048863

`A036505(n)/(1+n)`
-/

namespace A036504.P2284654771398048863
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036505 n : ℚ) / (1 + n : ℚ)

end

end A036504.P2284654771398048863

/-! ## A036504.P7088115006324723221

`abs(A264234(n+1)/(n+1))`
-/

namespace A036504.P7088115006324723221
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A264234 (n + 1) : ℚ) / (n + 1 : ℚ)|

end

end A036504.P7088115006324723221

/-! ## A036504.P4180227195000229819

`A395543(n+1)/((n+1)*(n+1))`
-/

namespace A036504.P4180227195000229819
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A395543 (n + 1) : ℚ) / ((n + 1) * (n + 1) : ℚ)

end

end A036504.P4180227195000229819

/-! ## A036504.P1932192462950790160

`(n+1)^(n-1)/A062763(n+1)`
-/

namespace A036504.P1932192462950790160
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ ((n : ℤ) - 1 : ℤ) / (A062763 (n + 1) : ℚ)

end

end A036504.P1932192462950790160

/-! ## A036504.P6042124810838439915

`A000272(n+1)/∏{p}[n+1, #^val((n-1)!, #)]`
-/

namespace A036504.P6042124810838439915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000272 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (Nat.factorial ((n : ℤ) - 1).toNat) p : ℕ) : ℚ)

end

end A036504.P6042124810838439915

/-! ## A036504.P1282073672742688327

`(n+1)^n/A051696(n+1)`
-/

namespace A036504.P1282073672742688327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ n : ℚ) / (A051696 (n + 1) : ℚ)

end

end A036504.P1282073672742688327

/-!
# A036505: Numerator of (n+1)^n/n!.

The programs for A036505, there is no canonical definition to state claims against.
-/

/-! ## A036505.P16797719496766490529

`abs(A264234(1+n))`
-/

namespace A036505.P16797719496766490529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A264234 (1 + n)|

end

end A036505.P16797719496766490529

/-! ## A036505.P4197083302581268921

`(1+n)*A036504(n+1)`
-/

namespace A036505.P4197083302581268921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A036504 (n + 1)

end

end A036505.P4197083302581268921

/-! ## A036505.P7586891401592624679

`A395543(n+1)/(n+1)`
-/

namespace A036505.P7586891401592624679
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A395543 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A036505.P7586891401592624679

/-! ## A036505.P1882689699132001723

`abs((n+1)*A227831(n+1))`
-/

namespace A036505.P1882689699132001723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n + 1 : ℤ) * A227831 (n + 1)|

end

end A036505.P1882689699132001723

/-! ## A036505.P4921485765569573733

`A090878(n+1)-A393141(n)`
-/

namespace A036505.P4921485765569573733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090878 (n + 1) - A393141 n

end

end A036505.P4921485765569573733

/-! ## A036505.P7485422099641043104

`A056916(n+1)/A051696(n+1)*A067911(n+1)`
-/

namespace A036505.P7485422099641043104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056916 (n + 1) : ℚ) / (A051696 (n + 1) : ℚ) * (A067911 (n + 1) : ℚ)

end

end A036505.P7485422099641043104

/-! ## A036505.P16176560298497601072

`(n+1)^n/A062763(n+1)`
-/

namespace A036505.P16176560298497601072
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ n : ℚ) / (A062763 (n + 1) : ℚ)

end

end A036505.P16176560298497601072

/-! ## A036505.P2556481034134193998

`A000169(n+1)/A000142(n)*A095996(n+1)`
-/

namespace A036505.P2556481034134193998
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000169 (n + 1) : ℚ) / (A000142 n : ℚ) * (A095996 (n + 1) : ℚ)

end

end A036505.P2556481034134193998

/-! ## A036505.P7680001356470768836

`(n+1)^(n+1)/A051696(n+1)`
-/

namespace A036505.P7680001356470768836
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ (n + 1) : ℚ) / (A051696 (n + 1) : ℚ)

end

end A036505.P7680001356470768836

/-!
# A036506: Number of labeled 4-trees with n nodes.

The programs for A036506, the canonical program `A036506.P8544512114416842399` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036506 has offset 1).

The definition of A036506 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036506.P8544512114416842399

`C(n+1, 4)*(4*(n+1)-15)^(n-5)`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036506

/-- `C(n+1, 4)*(4*(n+1)-15)^(n-5)` -/
def P8544512114416842399.Spec : Prop :=
  ∀ n, P8544512114416842399.a n = (A036506 (n + 1) : ℚ)

end A036506

/-! ## A036506.P4154532014658518040

`A211430(round(ϕ*a(n-1)))` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=1`
-/

namespace A036506.P4154532014658518040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1, 1] fun n a =>
  A211430 (SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ))).toNat

end

end A036506.P4154532014658518040

namespace A036506

/-- `A211430(round(ϕ*a(n-1)))` -/
def P4154532014658518040.Spec : Prop :=
  ∀ n, P4154532014658518040.a n = A036506 (n + 1)

end A036506

/-! ## A036506.P17524754664241286342

`5*A138203(a(n-1)+1)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=1`
-/

namespace A036506.P17524754664241286342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1, 1] fun n a =>
  5 * A138203 (a (n - 1) + 1).toNat

end

end A036506.P17524754664241286342

namespace A036506

/-- `5*A138203(a(n-1)+1)` -/
def P17524754664241286342.Spec : Prop :=
  ∀ n, P17524754664241286342.a n = A036506 (n + 1)

end A036506

/-!
# A036507: Smallest square containing exactly n decimal digits '0'.

The programs for A036507, there is no canonical definition to state claims against.
-/

/-! ## A036507.P13722930549755438236

`A048345(n+1)²`
-/

namespace A036507.P13722930549755438236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048345 (n + 1) ^ 2

end

end A036507.P13722930549755438236

/-! ## A036507.P5186781079702262770

`A048345(A000027(n+1))^2`
-/

namespace A036507.P5186781079702262770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048345 (A000027 (n + 1)).toNat ^ 2

end

end A036507.P5186781079702262770

/-!
# A036508: Smallest square containing exactly n 1's.

The programs for A036508, there is no canonical definition to state claims against.
-/

/-! ## A036508.P6008886440812100377

`A048346(n+1)²`
-/

namespace A036508.P6008886440812100377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048346 (n + 1) ^ 2

end

end A036508.P6008886440812100377

/-! ## A036508.P11285251089101763792

`A048346(A000027(n+1))^2`
-/

namespace A036508.P11285251089101763792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048346 (A000027 (n + 1)).toNat ^ 2

end

end A036508.P11285251089101763792

/-! ## A036508.P12755584794472801180

`A048346(n+1)^gcd(2, A000079(n))`
-/

namespace A036508.P12755584794472801180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048346 (n + 1) ^ Int.gcd 2 (A000079 n)

end

end A036508.P12755584794472801180

/-! ## A036508.P15086419053657519906

`A048346(n+1)^A020639(2*(n+1))`
-/

namespace A036508.P15086419053657519906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048346 (n + 1) : ℚ) ^ (A020639 (2 * (n + 1)) : ℤ)

end

end A036508.P15086419053657519906

/-! ## A036508.P10792309590887711950

`A048346(n+1)^A006530(A001316(n))`
-/

namespace A036508.P10792309590887711950
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048346 (n + 1) : ℚ) ^ (A006530 (A001316 n).toNat : ℤ)

end

end A036508.P10792309590887711950

/-!
# A036509: Smallest square containing exactly n 2's.

The programs for A036509, there is no canonical definition to state claims against.
-/

/-! ## A036509.P14402421752813287090

`A048347(n+1)²`
-/

namespace A036509.P14402421752813287090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048347 (n + 1) ^ 2

end

end A036509.P14402421752813287090

/-! ## A036509.P16347348628622816366

`A048347(n+1)^p?[A124765(n)]`
-/

namespace A036509.P16347348628622816366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124765 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048347 (n + 1) : ℚ) ^ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℤ)

end

end A036509.P16347348628622816366

/-! ## A036509.P4693897475179948827

`A048347(n+1)*A048347(A000027(n+1))`
-/

namespace A036509.P4693897475179948827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048347 (n + 1) * A048347 (A000027 (n + 1)).toNat

end

end A036509.P4693897475179948827

/-!
# A036510: Smallest square containing exactly n 3's.

The programs for A036510, there is no canonical definition to state claims against.
-/

/-! ## A036510.P519222043542025130

`A048348(n+1)²`
-/

namespace A036510.P519222043542025130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048348 (n + 1) ^ 2

end

end A036510.P519222043542025130

/-! ## A036510.P14719681210644926240

`A048348(A246091(n+1))^2`
-/

namespace A036510.P14719681210644926240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048348 (A246091 (n + 1)).toNat ^ 2

end

end A036510.P14719681210644926240

/-! ## A036510.P393822114336808563

`A048348(n+1)^p?[A025452(n)]`
-/

namespace A036510.P393822114336808563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025452 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048348 (n + 1) : ℚ) ^ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℤ)

end

end A036510.P393822114336808563

/-! ## A036510.P13012944813131603215

`A048348(n+1)^(2%A077238(n))`
-/

namespace A036510.P13012944813131603215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048348 (n + 1) : ℚ) ^ (Int.tmod 2 (A077238 n) : ℤ)

end

end A036510.P13012944813131603215

/-! ## A036510.P5057790784074181087

`A048348(n+1)^(A191456(n+1)%3)`
-/

namespace A036510.P5057790784074181087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048348 (n + 1) : ℚ) ^ (Int.tmod (A191456 (n + 1)) 3 : ℤ)

end

end A036510.P5057790784074181087

/-!
# A036511: Smallest square containing exactly n 4's.

The programs for A036511, there is no canonical definition to state claims against.
-/

/-! ## A036511.P3176391058823464989

`A048349(n+1)²`
-/

namespace A036511.P3176391058823464989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048349 (n + 1) ^ 2

end

end A036511.P3176391058823464989

/-! ## A036511.P16876276939092341692

`A048349(A000027(n+1))^2`
-/

namespace A036511.P16876276939092341692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048349 (A000027 (n + 1)).toNat ^ 2

end

end A036511.P16876276939092341692

/-! ## A036511.P16289368208645294830

`A048349(1+n)*A048349(n+1)`
-/

namespace A036511.P16289368208645294830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048349 (1 + n) * A048349 (n + 1)

end

end A036511.P16289368208645294830

/-!
# A036512: Smallest square containing exactly n 5's.

The programs for A036512, there is no canonical definition to state claims against.
-/

/-! ## A036512.P10620995968032395259

`A048350(n+1)²`
-/

namespace A036512.P10620995968032395259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048350 (n + 1) ^ 2

end

end A036512.P10620995968032395259

/-! ## A036512.P1626059968438801116

`(A048350(n+1)%A048362(n+2))^2`
-/

namespace A036512.P1626059968438801116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048350 (n + 1)) (A048362 (n + 2)) ^ 2

end

end A036512.P1626059968438801116

/-! ## A036512.P6034228330199690000

`A048350(n+1)^(A048355(2*n+3)%3)`
-/

namespace A036512.P6034228330199690000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048350 (n + 1) : ℚ) ^ (Int.tmod (A048355 (2 * n + 3)) 3 : ℤ)

end

end A036512.P6034228330199690000

/-! ## A036512.P16508249444911991473

`A048350(n+1)^A020639(2*∑{d}[n+1, #])`
-/

namespace A036512.P16508249444911991473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048350 (n + 1) : ℚ) ^ (A020639 (2 * (∑ d ∈ Nat.divisors (f1 n), d)) : ℤ)

end

end A036512.P16508249444911991473

/-! ## A036512.P9250678921448874767

`A048350(n+1)^A020639(A016825(n))`
-/

namespace A036512.P9250678921448874767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048350 (n + 1) : ℚ) ^ (A020639 (A016825 n).toNat : ℤ)

end

end A036512.P9250678921448874767

/-!
# A036513: Smallest square containing exactly n 6's.

The programs for A036513, there is no canonical definition to state claims against.
-/

/-! ## A036513.P2035739539335325707

`A048351(n+1)²`
-/

namespace A036513.P2035739539335325707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048351 (n + 1) ^ 2

end

end A036513.P2035739539335325707

/-! ## A036513.P977275133707584716

`record[A048351(A038568(n))²]`
-/

namespace A036513.P977275133707584716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048351 (A038568 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A036513.P977275133707584716

/-!
# A036514: Smallest square containing exactly n 7's.

The programs for A036514, there is no canonical definition to state claims against.
-/

/-! ## A036514.P16457066383673499522

`A048352(n+1)²`
-/

namespace A036514.P16457066383673499522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048352 (n + 1) ^ 2

end

end A036514.P16457066383673499522

/-! ## A036514.P10428050323380870135

`record[A048352(A328388(n))²]`
-/

namespace A036514.P10428050323380870135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048352 (A328388 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A036514.P10428050323380870135

/-! ## A036514.P14911679561991504239

`A048352(n+1)^p?[A035172(n+1)]`
-/

namespace A036514.P14911679561991504239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035172 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048352 (n + 1) : ℚ) ^ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℤ)

end

end A036514.P14911679561991504239

/-! ## A036514.P8115052396391999687

`A048352(n+1)^(2%A029710(n+1))`
-/

namespace A036514.P8115052396391999687
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048352 (n + 1) : ℚ) ^ (Int.tmod 2 (A029710 (n + 1)) : ℤ)

end

end A036514.P8115052396391999687

/-! ## A036514.P14192849414084668055

`A048352(n+1)^gcd(2, A036517(n+1))`
-/

namespace A036514.P14192849414084668055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048352 (n + 1) ^ Int.gcd 2 (A036517 (n + 1))

end

end A036514.P14192849414084668055

/-!
# A036515: Smallest square containing exactly n 8's.

The programs for A036515, there is no canonical definition to state claims against.
-/

/-! ## A036515.P26398412430317841

`A048353(n+1)²`
-/

namespace A036515.P26398412430317841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048353 (n + 1) ^ 2

end

end A036515.P26398412430317841

/-! ## A036515.P4023268972101548521

`record[A048353(A133310(n))²]`
-/

namespace A036515.P4023268972101548521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048353 (A133310 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A036515.P4023268972101548521

/-! ## A036515.P3340371953546163207

`A048353(A000027(n+1))^2`
-/

namespace A036515.P3340371953546163207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048353 (A000027 (n + 1)).toNat ^ 2

end

end A036515.P3340371953546163207

/-!
# A036516: Smallest square containing exactly n 9's.

The programs for A036516, there is no canonical definition to state claims against.
-/

/-! ## A036516.P5250602923890747859

`A048354(n+1)²`
-/

namespace A036516.P5250602923890747859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048354 (n + 1) ^ 2

end

end A036516.P5250602923890747859

/-! ## A036516.P14618825924131786523

`A048354(A080682(n+1))^2`
-/

namespace A036516.P14618825924131786523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048354 (A080682 (n + 1)).toNat ^ 2

end

end A036516.P14618825924131786523

/-! ## A036516.P1546779105452111491

`A048354(n+1)^p?[A035172(n+1)]`
-/

namespace A036516.P1546779105452111491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035172 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048354 (n + 1) : ℚ) ^ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℤ)

end

end A036516.P1546779105452111491

/-! ## A036516.P1873711665062902687

`A048354(n+1)^(2%A124867(n+1))`
-/

namespace A036516.P1873711665062902687
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048354 (n + 1) : ℚ) ^ (Int.tmod 2 (A124867 (n + 1)) : ℤ)

end

end A036516.P1873711665062902687

/-! ## A036516.P320053060165103740

`A048354(n+1)^A001316(A001316(n))`
-/

namespace A036516.P320053060165103740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048354 (n + 1) : ℚ) ^ (A001316 (A001316 n).toNat : ℤ)

end

end A036516.P320053060165103740

/-!
# A036517: Smallest triangular number containing exactly n 0's.

The programs for A036517, there is no canonical definition to state claims against.
-/

/-! ## A036517.P12447261562180876796

`A000217(A048355(n+1))`
-/

namespace A036517.P12447261562180876796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A048355 (n + 1)).toNat

end

end A036517.P12447261562180876796

/-! ## A036517.P6198237955645884077

`C(1+A048355(n+1), 2)`
-/

namespace A036517.P6198237955645884077
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A048355 (n + 1)).toNat 2

end

end A036517.P6198237955645884077

/-!
# A036518: Smallest triangular number containing exactly n 1's.

The programs for A036518, there is no canonical definition to state claims against.
-/

/-! ## A036518.P8982690205375448192

`A000217(A048356(n+1))`
-/

namespace A036518.P8982690205375448192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A048356 (n + 1)).toNat

end

end A036518.P8982690205375448192

/-! ## A036518.P757712831013150956

`C(A048356(n+1)+1, 2)`
-/

namespace A036518.P757712831013150956
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A048356 (n + 1) + 1).toNat 2

end

end A036518.P757712831013150956

/-!
# A036519: Smallest triangular number containing exactly n 2's.

The programs for A036519, there is no canonical definition to state claims against.
-/

/-! ## A036519.P1435010085338043483

`C(A048357(n+1)+1, 2)`
-/

namespace A036519.P1435010085338043483
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A048357 (n + 1) + 1).toNat 2

end

end A036519.P1435010085338043483

/-!
# A036520: Smallest triangular number containing exactly n 3's.

The programs for A036520, there is no canonical definition to state claims against.
-/

/-! ## A036520.P6473352303116669775

`C(A048358(n+1)+1, 2)`
-/

namespace A036520.P6473352303116669775
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A048358 (n + 1) + 1).toNat 2

end

end A036520.P6473352303116669775

/-! ## A036520.P7752608407706535307

`A000217(A048358(1+n))`
-/

namespace A036520.P7752608407706535307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A048358 (1 + n)).toNat

end

end A036520.P7752608407706535307

/-!
# A036521: Smallest triangular number containing exactly n 4's.

The programs for A036521, there is no canonical definition to state claims against.
-/

/-! ## A036521.P2776736174492411216

`C(1+A048359(n+1), 2)`
-/

namespace A036521.P2776736174492411216
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A048359 (n + 1)).toNat 2

end

end A036521.P2776736174492411216

/-! ## A036521.P12093807778212079800

`A000217(A048359(n+1))`
-/

namespace A036521.P12093807778212079800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A048359 (n + 1)).toNat

end

end A036521.P12093807778212079800

/-!
# A036522: Smallest triangular number containing exactly n 5's.

The programs for A036522, there is no canonical definition to state claims against.
-/

/-! ## A036522.P12279037262662795747

`C(A048360(n+1)+1, 2)`
-/

namespace A036522.P12279037262662795747
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A048360 (n + 1) + 1).toNat 2

end

end A036522.P12279037262662795747

/-!
# A036523: Smallest triangular number containing exactly n 6's.

The programs for A036523, there is no canonical definition to state claims against.
-/

/-! ## A036523.P15080955104375578769

`C(A048361(n+1)+1, 2)`
-/

namespace A036523.P15080955104375578769
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A048361 (n + 1) + 1).toNat 2

end

end A036523.P15080955104375578769

/-! ## A036523.P4734683500574124377

`A000217(A048361(n+1))`
-/

namespace A036523.P4734683500574124377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A048361 (n + 1)).toNat

end

end A036523.P4734683500574124377

/-!
# A036524: Smallest triangular number containing exactly n 7's.

The programs for A036524, there is no canonical definition to state claims against.
-/

/-! ## A036524.P5222107621638356

`C(A048362(n+1)+1, 2)`
-/

namespace A036524.P5222107621638356
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A048362 (n + 1) + 1).toNat 2

end

end A036524.P5222107621638356

/-!
# A036525: Smallest triangular number containing exactly n 8's.

The programs for A036525, there is no canonical definition to state claims against.
-/

/-! ## A036525.P15559330170330219138

`C(A048363(n+1)+1, 2)`
-/

namespace A036525.P15559330170330219138
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A048363 (n + 1) + 1).toNat 2

end

end A036525.P15559330170330219138

/-!
# A036526: Smallest triangular number containing exactly n 9's.

The programs for A036526, there is no canonical definition to state claims against.
-/

/-! ## A036526.P16985765738971620739

`C(A048364(n+1)+1, 2)`
-/

namespace A036526.P16985765738971620739
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A048364 (n + 1) + 1).toNat 2

end

end A036526.P16985765738971620739

/-!
# A036527: Smallest cube containing exactly n 0's.

The programs for A036527, there is no canonical definition to state claims against.
-/

/-! ## A036527.P2713134191834588446

`A048365(n)^3`
-/

namespace A036527.P2713134191834588446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048365 n ^ 3

end

end A036527.P2713134191834588446

/-! ## A036527.P12903467041758024767

`A000578(A048365(n))`
-/

namespace A036527.P12903467041758024767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A048365 n).toNat

end

end A036527.P12903467041758024767

/-! ## A036527.P322887365576331735

`A000290(A048365(n))*A048365(A052061(n+1))`
-/

namespace A036527.P322887365576331735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A048365 n).toNat * A048365 (A052061 (n + 1)).toNat

end

end A036527.P322887365576331735

/-! ## A036527.P3236594227524815378

`A048365(A004902(n+1))²*A048365(n)`
-/

namespace A036527.P3236594227524815378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048365 (A004902 (n + 1)).toNat ^ 2 * A048365 n

end

end A036527.P3236594227524815378

/-!
# A036537: Numbers whose number of divisors is a power of 2.

The programs for A036537, the canonical program `A036537.P4219323781553396613` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036537 has offset 1).

The definition of A036537 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A036537.P11596358921817025671

`lt[0, A359473(n+1)]+1`
-/

namespace A036537.P11596358921817025671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359473 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A036537.P11596358921817025671

namespace A036537

/-- `lt[0, A359473(n+1)]+1` -/
def P11596358921817025671.Spec : Prop :=
  ∀ n, (P11596358921817025671.a n : ℤ) = A036537 (n + 1)

end A036537

/-! ## A036537.P11292399455199955344

`eq[1, A359473(1+n)]+1`
-/

namespace A036537.P11292399455199955344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359473 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A036537.P11292399455199955344

namespace A036537

/-- `eq[1, A359473(1+n)]+1` -/
def P11292399455199955344.Spec : Prop :=
  ∀ n, (P11292399455199955344.a n : ℤ) = A036537 (n + 1)

end A036537

/-! ## A036537.P12198819657528524484

`comp[A162643(n+1)-1]+1`
-/

namespace A036537.P12198819657528524484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162643 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A036537.P12198819657528524484

namespace A036537

/-- `comp[A162643(n+1)-1]+1` -/
def P12198819657528524484.Spec : Prop :=
  ∀ n, (P12198819657528524484.a n : ℤ) = A036537 (n + 1)

end A036537

/-! ## A036537.P13954804986277891502

`eq[0, A285099(A000005(n+1))]+1`
-/

namespace A036537.P13954804986277891502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285099 (A000005 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A036537.P13954804986277891502

namespace A036537

/-- `eq[0, A285099(A000005(n+1))]+1` -/
def P13954804986277891502.Spec : Prop :=
  ∀ n, (P13954804986277891502.a n : ℤ) = A036537 (n + 1)

end A036537

/-! ## A036537.P8533219826617740526

`eq[1, A072963(2*A000005(n+1))]+1`
-/

namespace A036537.P8533219826617740526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072963 (2 * A000005 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A036537.P8533219826617740526

namespace A036537

/-- `eq[1, A072963(2*A000005(n+1))]+1` -/
def P8533219826617740526.Spec : Prop :=
  ∀ n, (P8533219826617740526.a n : ℤ) = A036537 (n + 1)

end A036537

/-! ## A036537.P16919309217297194691

`eq[2, A006530(2*A000005(n+1))]+1`
-/

namespace A036537.P16919309217297194691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * A000005 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A036537.P16919309217297194691

namespace A036537

/-- `eq[2, A006530(2*A000005(n+1))]+1` -/
def P16919309217297194691.Spec : Prop :=
  ∀ n, (P16919309217297194691.a n : ℤ) = A036537 (n + 1)

end A036537

/-! ## A036537.P181259235639505728

`eq[2, A014963(2*A000005(n+1))]+1`
-/

namespace A036537.P181259235639505728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (2 * A000005 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A036537.P181259235639505728

namespace A036537

/-- `eq[2, A014963(2*A000005(n+1))]+1` -/
def P181259235639505728.Spec : Prop :=
  ∀ n, (P181259235639505728.a n : ℤ) = A036537 (n + 1)

end A036537

/-! ## A036537.P4219323781553396613

`lt[A000120(2*A000005(n+1)), 2]+1`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A036537

/-- `lt[A000120(2*A000005(n+1)), 2]+1` -/
def P4219323781553396613.Spec : Prop :=
  ∀ n, (P4219323781553396613.a n : ℤ) = A036537 (n + 1)

theorem P4219323781553396613.correct : P4219323781553396613.Spec := by
  intro n
  simp only [A036537, Nat.add_sub_cancel]

end A036537

/-! ## A036537.P8546229564114923621

`record[(n+1)/A001221(2*A000005(n+1))]`
-/

namespace A036537.P8546229564114923621
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A001221 (2 * A000005 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A036537.P8546229564114923621

namespace A036537

/-- `record[(n+1)/A001221(2*A000005(n+1))]` -/
def P8546229564114923621.Spec : Prop :=
  ∀ n, P8546229564114923621.a n = (A036537 (n + 1) : ℚ)

end A036537

/-! ## A036537.P355431092928644472

`filter[A268335(n+1), A359473(#)]`
-/

namespace A036537.P355431092928644472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268335 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359473 (f1 j).toNat = 1) n)

end

end A036537.P355431092928644472

namespace A036537

/-- `filter[A268335(n+1), A359473(#)]` -/
def P355431092928644472.Spec : Prop :=
  ∀ n, P355431092928644472.a n = A036537 (n + 1)

end A036537

/-! ## A036537.P5510006263695891886

`filter[A382061(n+1), A359473(#)]`
-/

namespace A036537.P5510006263695891886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382061 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359473 (f1 j).toNat = 1) n)

end

end A036537.P5510006263695891886

namespace A036537

/-- `filter[A382061(n+1), A359473(#)]` -/
def P5510006263695891886.Spec : Prop :=
  ∀ n, P5510006263695891886.a n = A036537 (n + 1)

end A036537

/-! ## A036537.P12810772491523779603

`filter[A336590(n+1), A359473(#)]`
-/

namespace A036537.P12810772491523779603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336590 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359473 (f1 j).toNat = 1) n)

end

end A036537.P12810772491523779603

namespace A036537

/-- `filter[A336590(n+1), A359473(#)]` -/
def P12810772491523779603.Spec : Prop :=
  ∀ n, P12810772491523779603.a n = A036537 (n + 1)

end A036537

/-! ## A036537.P5217729049223375137

`filter[A162644(n+1), A359473(#)]`
-/

namespace A036537.P5217729049223375137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162644 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359473 (f1 j).toNat = 1) n)

end

end A036537.P5217729049223375137

namespace A036537

/-- `filter[A162644(n+1), A359473(#)]` -/
def P5217729049223375137.Spec : Prop :=
  ∀ n, P5217729049223375137.a n = A036537 (n + 1)

end A036537

/-! ## A036537.P7992623693058340077

`filter[A337050(n+1), A359473(#)]`
-/

namespace A036537.P7992623693058340077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337050 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359473 (f1 j).toNat = 1) n)

end

end A036537.P7992623693058340077

namespace A036537

/-- `filter[A337050(n+1), A359473(#)]` -/
def P7992623693058340077.Spec : Prop :=
  ∀ n, P7992623693058340077.a n = A036537 (n + 1)

end A036537

/-! ## A036537.P3957954046389988393

`filter[A046841(n+1), A359473(#)]`
-/

namespace A036537.P3957954046389988393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046841 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359473 (f1 j).toNat = 1) n)

end

end A036537.P3957954046389988393

namespace A036537

/-- `filter[A046841(n+1), A359473(#)]` -/
def P3957954046389988393.Spec : Prop :=
  ∀ n, P3957954046389988393.a n = A036537 (n + 1)

end A036537

/-! ## A036537.P8542835456069064213

`filter[A359794(n+1), A359473(#)]`
-/

namespace A036537.P8542835456069064213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359473 (f1 j).toNat = 1) n)

end

end A036537.P8542835456069064213

namespace A036537

/-- `filter[A359794(n+1), A359473(#)]` -/
def P8542835456069064213.Spec : Prop :=
  ∀ n, P8542835456069064213.a n = A036537 (n + 1)

end A036537

/-! ## A036537.P4457167595389886547

`filter[A047588(n+2), A359473(#)]`
-/

namespace A036537.P4457167595389886547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047588 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359473 (f1 j).toNat = 1) n)

end

end A036537.P4457167595389886547

namespace A036537

/-- `filter[A047588(n+2), A359473(#)]` -/
def P4457167595389886547.Spec : Prop :=
  ∀ n, P4457167595389886547.a n = A036537 (n + 1)

end A036537

/-! ## A036537.P13745996148589824876

`filter[A336918(n+1), A359473(#)]`
-/

namespace A036537.P13745996148589824876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336918 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359473 (f1 j).toNat = 1) n)

end

end A036537.P13745996148589824876

namespace A036537

/-- `filter[A336918(n+1), A359473(#)]` -/
def P13745996148589824876.Spec : Prop :=
  ∀ n, P13745996148589824876.a n = A036537 (n + 1)

end A036537

/-! ## A036537.P15332791290542235481

`filter[A337533(n+1), A359473(#)]`
-/

namespace A036537.P15332791290542235481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359473 (f1 j).toNat = 1) n)

end

end A036537.P15332791290542235481

namespace A036537

/-- `filter[A337533(n+1), A359473(#)]` -/
def P15332791290542235481.Spec : Prop :=
  ∀ n, P15332791290542235481.a n = A036537 (n + 1)

end A036537

/-! ## A036537.P3671721483360565937

`filter[A377021(n+1), A359473(#)]`
-/

namespace A036537.P3671721483360565937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377021 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359473 (f1 j).toNat = 1) n)

end

end A036537.P3671721483360565937

namespace A036537

/-- `filter[A377021(n+1), A359473(#)]` -/
def P3671721483360565937.Spec : Prop :=
  ∀ n, P3671721483360565937.a n = A036537 (n + 1)

end A036537

/-!
# A036538: Number of integers m <= 2^n such that d(m) = 2^k for some k = 0, 1, 2, 3, ...

The programs for A036538, there is no canonical definition to state claims against.
-/

/-! ## A036538.P3542245777141846410

`∑[A036539(n+1)]+1`
-/

namespace A036538.P3542245777141846410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A036538.P3542245777141846410

/-! ## A036538.P2262011052715319587

`a(n-1)-(A000038(n)-A036539(n+1))` with `a(0)=2`
-/

namespace A036538.P2262011052715319587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) - (A000038 n - A036539 (n + 1))

end

end A036538.P2262011052715319587

/-! ## A036538.P3125957473999009221

`A126132(2^n)+A036539(n+1)`
-/

namespace A036538.P3125957473999009221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126132 (2 ^ n) + A036539 (n + 1)

end

end A036538.P3125957473999009221

/-! ## A036538.P2238297360552696206

`A126132(2^(n+1))`
-/

namespace A036538.P2238297360552696206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126132 (2 ^ (n + 1))

end

end A036538.P2238297360552696206

/-! ## A036538.P13595670425402184552

`record[A126132(A135530(n))]`
-/

namespace A036538.P13595670425402184552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126132 (A135530 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A036538.P13595670425402184552

/-!
# A036539: a(n) is the number of numbers k with 2^(n-1) < k <= 2^n having a number of divisors that is a power of 2.

The programs for A036539, there is no canonical definition to state claims against.
-/

/-! ## A036539.P481847819543735334

`A036538(n+1)-∏{e}[A000079(n), A036538(#)]`
-/

namespace A036539.P481847819543735334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036538 (n + 1) - ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A036538 (Nat.factorization (f1 n).natAbs p)

end

end A036539.P481847819543735334

/-! ## A036539.P3034249136162303871

`Δ[∏{e}[A000079(n), A036538(#)]]`
-/

namespace A036539.P3034249136162303871
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, A036538 (Nat.factorization (f2 n).natAbs p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A036539.P3034249136162303871

/-! ## A036539.P11184481382947604995

`A036538(n+1)-A126132(2^n)`
-/

namespace A036539.P11184481382947604995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036538 (n + 1) - A126132 (2 ^ n)

end

end A036539.P11184481382947604995

/-! ## A036539.P16657342318432985424

`Δ[A126132(2^n)]`
-/

namespace A036539.P16657342318432985424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126132 (2 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A036539.P16657342318432985424

/-!
# A036540: Numbers k such that d(i) is a power of 2 for all k <= i <= k+6, where d(i) = number of divisors of i.

The programs for A036540, there is no canonical definition to state claims against.
-/

/-! ## A036540.P12914448638945759598

`A325058(A032555(n+2))`
-/

namespace A036540.P12914448638945759598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325058 (A032555 (n + 2)).toNat

end

end A036540.P12914448638945759598

/-!
# A036541: Deficit of central binomial coefficients in terms of number of prime factors: a(n) shows how many fewer prime factors the n-th central binomial coefficient has than n!.

The programs for A036541, the canonical program `A036541.P17313967349631095956` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036541 has offset 1).

The definition of A036541 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036541.P17313967349631095956

`A000720(n+1)-A001221(C(n+1, floor((n+1)/2)))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A036541

/-- `A000720(n+1)-A001221(C(n+1, floor((n+1)/2)))` -/
def P17313967349631095956.Spec : Prop :=
  ∀ n, P17313967349631095956.a n = A036541 (n + 1)

theorem P17313967349631095956.correct : P17313967349631095956.Spec := by
  intro n
  simp only [A036541, Nat.add_sub_cancel]

end A036541

/-! ## A036541.P333989908532824306

`A000720(n+1)-A034973(n+1)`
-/

namespace A036541.P333989908532824306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) - A034973 (n + 1)

end

end A036541.P333989908532824306

namespace A036541

/-- `A000720(n+1)-A034973(n+1)` -/
def P333989908532824306.Spec : Prop :=
  ∀ n, P333989908532824306.a n = A036541 (n + 1)

end A036541

/-! ## A036541.P9522672494437155334

`∑[A010051(n+1)]-A034973(n+1)`
-/

namespace A036541.P9522672494437155334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A034973 (n + 1)

end

end A036541.P9522672494437155334

namespace A036541

/-- `∑[A010051(n+1)]-A034973(n+1)` -/
def P9522672494437155334.Spec : Prop :=
  ∀ n, P9522672494437155334.a n = A036541 (n + 1)

end A036541

/-! ## A036541.P12567797458775328061

`A036234(n+1)-(A034973(n+1)+1)`
-/

namespace A036541.P12567797458775328061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (n + 1) - (A034973 (n + 1) + 1)

end

end A036541.P12567797458775328061

namespace A036541

/-- `A036234(n+1)-(A034973(n+1)+1)` -/
def P12567797458775328061.Spec : Prop :=
  ∀ n, P12567797458775328061.a n = A036541 (n + 1)

end A036541

/-! ## A036541.P7898459187246316070

`A023443(A036234(n+1)-A034973(n+1))`
-/

namespace A036541.P7898459187246316070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A036234 (n + 1) - A034973 (n + 1)).toNat

end

end A036541.P7898459187246316070

namespace A036541

/-- `A023443(A036234(n+1)-A034973(n+1))` -/
def P7898459187246316070.Spec : Prop :=
  ∀ n, P7898459187246316070.a n = A036541 (n + 1)

end A036541

/-! ## A036541.P2167813835846859891

`A230980(n+1)-A034973(n+1)`
-/

namespace A036541.P2167813835846859891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (n + 1) - A034973 (n + 1)

end

end A036541.P2167813835846859891

namespace A036541

/-- `A230980(n+1)-A034973(n+1)` -/
def P2167813835846859891.Spec : Prop :=
  ∀ n, P2167813835846859891.a n = A036541 (n + 1)

end A036541

/-! ## A036541.P13680866364503606679

`A000720(n+1)-log2(A039593(n+1))`
-/

namespace A036541.P13680866364503606679
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A000720 (n + 1) : ℝ) - Real.logb 2 (A039593 (n + 1) : ℝ)

end

end A036541.P13680866364503606679

namespace A036541

/-- `A000720(n+1)-log2(A039593(n+1))` -/
def P13680866364503606679.Spec : Prop :=
  ∀ n, P13680866364503606679.a n = (A036541 (n + 1) : ℝ)

end A036541

/-! ## A036541.P17967225507983742824

`A067434(n+1)-(A071854(n+1)+A034973(n+1))`
-/

namespace A036541.P17967225507983742824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067434 (n + 1) - (A071854 (n + 1) + A034973 (n + 1))

end

end A036541.P17967225507983742824

namespace A036541

/-- `A067434(n+1)-(A071854(n+1)+A034973(n+1))` -/
def P17967225507983742824.Spec : Prop :=
  ∀ n, P17967225507983742824.a n = A036541 (n + 1)

end A036541

/-! ## A036541.P1370731258768117151

`A036234(n+1)-A000005(A039593(n+1))`
-/

namespace A036541.P1370731258768117151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (n + 1) - A000005 (A039593 (n + 1)).toNat

end

end A036541.P1370731258768117151

namespace A036541

/-- `A036234(n+1)-A000005(A039593(n+1))` -/
def P1370731258768117151.Spec : Prop :=
  ∀ n, P1370731258768117151.a n = A036541 (n + 1)

end A036541

/-! ## A036541.P17774938586213672536

`∑{e}[A056610(n+1), #]`
-/

namespace A036541.P17774938586213672536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056610 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A036541.P17774938586213672536

namespace A036541

/-- `∑{e}[A056610(n+1), #]` -/
def P17774938586213672536.Spec : Prop :=
  ∀ n, (P17774938586213672536.a n : ℤ) = A036541 (n + 1)

end A036541

/-!
# A036542: a(n) = T(n,n), array T given by A047858.

The programs for A036542, the canonical program `A036542.P16399704563412289264` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036542 has offset 0).

The definition of A036542 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036542.P15607096634414153066

`3*n*2^(n-1)-n+1`
-/

namespace A036542.P15607096634414153066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - (n : ℚ) + 1

end

end A036542.P15607096634414153066

namespace A036542

/-- `3*n*2^(n-1)-n+1` -/
def P15607096634414153066.Spec : Prop :=
  ∀ n, P15607096634414153066.a n = (A036542 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P15607096634414153066.correct : P15607096634414153066.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A036542, Nat.add_sub_cancel, A036542.P15607096634414153066.a, A036542.P16399704563412289264.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A036542, Nat.add_sub_cancel, A036542.P15607096634414153066.a, A036542.P16399704563412289264.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A036542

/-! ## A036542.P12228150362500972500

`ogf((1-3x+6x^2-5x^3)/(1-6x+13x^2-12x^3+4x^4))`
-/

namespace A036542.P12228150362500972500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 6, -5] [1, -6, 13, -12, 4] n

end

end A036542.P12228150362500972500

namespace A036542

/-- `ogf((1-3x+6x^2-5x^3)/(1-6x+13x^2-12x^3+4x^4))` -/
def P12228150362500972500.Spec : Prop :=
  ∀ n, P12228150362500972500.a n = A036542 n

/-- Found by the tactic `generating_function`. -/
theorem P12228150362500972500.correct : P12228150362500972500.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036542, Nat.add_sub_cancel, A036542.P12228150362500972500.a, A036542.P16399704563412289264.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A036542

/-! ## A036542.P16399704563412289264

`6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=3, a(2)=11, a(3)=34`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036542

/-- `6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` -/
def P16399704563412289264.Spec : Prop :=
  ∀ n, P16399704563412289264.a n = A036542 n

theorem P16399704563412289264.correct : P16399704563412289264.Spec := by
  intro n
  simp only [A036542]

end A036542

/-! ## A036542.P3210981405047211336

`abs(n-A048474(n))`
-/

namespace A036542.P3210981405047211336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - A048474 n|

end

end A036542.P3210981405047211336

namespace A036542

/-- `abs(n-A048474(n))` -/
def P3210981405047211336.Spec : Prop :=
  ∀ n, P3210981405047211336.a n = A036542 n

end A036542

/-! ## A036542.P16479684478929766764

`∑[A084858(n)-A057427(n)]`
-/

namespace A036542.P16479684478929766764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084858 n - A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036542.P16479684478929766764

namespace A036542

/-- `∑[A084858(n)-A057427(n)]` -/
def P16479684478929766764.Spec : Prop :=
  ∀ n, P16479684478929766764.a n = A036542 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16479684478929766764.correct : P16479684478929766764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036542] [A036542.P16479684478929766764.f1, A036542.P16479684478929766764.a, A036542.P16399704563412289264.a] [A057427, A057427.P17645173493419391152.a, A084858, A084858.P6395500371567663106.a]

end A036542

/-! ## A036542.P17413178567560519597

`lcm(n-A048474(n), A033999(n))`
-/

namespace A036542.P17413178567560519597
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - A048474 n) (A033999 n)

end

end A036542.P17413178567560519597

namespace A036542

/-- `lcm(n-A048474(n), A033999(n))` -/
def P17413178567560519597.Spec : Prop :=
  ∀ n, (P17413178567560519597.a n : ℤ) = A036542 n

end A036542

/-! ## A036542.P3723325685179080269

`(A317404(n)+2+n)/2`
-/

namespace A036542.P3723325685179080269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317404 n + 2 + (n : ℤ) : ℚ) / 2

end

end A036542.P3723325685179080269

namespace A036542

/-- `(A317404(n)+2+n)/2` -/
def P3723325685179080269.Spec : Prop :=
  ∀ n, P3723325685179080269.a n = (A036542 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P3723325685179080269.correct : P3723325685179080269.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A036542, Nat.add_sub_cancel, A036542.P3723325685179080269.a, A036542.P16399704563412289264.a, A317404, A317404.P15895309766879522071.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A036542, Nat.add_sub_cancel, A036542.P3723325685179080269.a, A036542.P16399704563412289264.a, A317404, A317404.P15895309766879522071.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A036542

/-! ## A036542.P12580482800189718922

`A047858(4*∑[n])`
-/

namespace A036542.P12580482800189718922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047858 (4 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A036542.P12580482800189718922

namespace A036542

/-- `A047858(4*∑[n])` -/
def P12580482800189718922.Spec : Prop :=
  ∀ n, P12580482800189718922.a n = A036542 n

end A036542

/-!
# A036543: a(n) = T(3,n), array T given by A048471.

The programs for A036543, the canonical program `A036543.P5163786072325499439` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036543 has offset 0).

The definition of A036543 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036543.P5163786072325499439

`4*3^n-3`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036543

/-- `4*3^n-3` -/
def P5163786072325499439.Spec : Prop :=
  ∀ n, P5163786072325499439.a n = A036543 n

theorem P5163786072325499439.correct : P5163786072325499439.Spec := by
  intro n
  simp only [A036543]

end A036543

/-! ## A036543.P13703799115473729028

`ogf((1+5x)/(1-4x+3x^2))`
-/

namespace A036543.P13703799115473729028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5] [1, -4, 3] n

end

end A036543.P13703799115473729028

namespace A036543

/-- `ogf((1+5x)/(1-4x+3x^2))` -/
def P13703799115473729028.Spec : Prop :=
  ∀ n, P13703799115473729028.a n = A036543 n

/-- Found by the tactic `generating_function`. -/
theorem P13703799115473729028.correct : P13703799115473729028.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036543, Nat.add_sub_cancel, A036543.P13703799115473729028.a, A036543.P5163786072325499439.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A036543

/-! ## A036543.P5523047837086451308

`3*a(n-1)+6` with `a(0)=1`
-/

namespace A036543.P5523047837086451308
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + 6

end

end A036543.P5523047837086451308

namespace A036543

/-- `3*a(n-1)+6` -/
def P5523047837086451308.Spec : Prop :=
  ∀ n, (P5523047837086451308.a n : ℤ) = A036543 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5523047837086451308.correct : P5523047837086451308.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036543, Nat.add_sub_cancel, A036543.P5523047837086451308.a, A036543.P5163786072325499439.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036543, Nat.add_sub_cancel, A036543.P5523047837086451308.a, A036543.P5163786072325499439.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036543

/-! ## A036543.P13456099716379280092

`xor(5, 4*3^n)`
-/

namespace A036543.P13456099716379280092
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 5 (4 * 3 ^ n)

end

end A036543.P13456099716379280092

namespace A036543

/-- `xor(5, 4*3^n)` -/
def P13456099716379280092.Spec : Prop :=
  ∀ n, (P13456099716379280092.a n : ℤ) = A036543 n

end A036543

/-! ## A036543.P6397350030262570731

`abs(3-lcm(3^n, 4))`
-/

namespace A036543.P6397350030262570731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 - (Nat.lcm (3 ^ n) 4 : ℤ)|

end

end A036543.P6397350030262570731

namespace A036543

/-- `abs(3-lcm(3^n, 4))` -/
def P6397350030262570731.Spec : Prop :=
  ∀ n, P6397350030262570731.a n = A036543 n

end A036543

/-! ## A036543.P3659763092581883415

`(2+a(n-1))*3` with `a(0)=1`
-/

namespace A036543.P3659763092581883415
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (2 + a (n - 1)) * 3

end

end A036543.P3659763092581883415

namespace A036543

/-- `(2+a(n-1))*3` -/
def P3659763092581883415.Spec : Prop :=
  ∀ n, (P3659763092581883415.a n : ℤ) = A036543 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3659763092581883415.correct : P3659763092581883415.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036543, Nat.add_sub_cancel, A036543.P3659763092581883415.a, A036543.P5163786072325499439.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036543, Nat.add_sub_cancel, A036543.P3659763092581883415.a, A036543.P5163786072325499439.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036543

/-! ## A036543.P4551422150178121097

`3*or(2, a(n-1))` with `a(0)=1`
-/

namespace A036543.P4551422150178121097
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * Nat.lor 2 (a (n - 1))

end

end A036543.P4551422150178121097

namespace A036543

/-- `3*or(2, a(n-1))` -/
def P4551422150178121097.Spec : Prop :=
  ∀ n, (P4551422150178121097.a n : ℤ) = A036543 n

end A036543

/-! ## A036543.P9546849858266750801

`3*xor(2, a(n-1))` with `a(0)=1`
-/

namespace A036543.P9546849858266750801
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * Nat.xor 2 (a (n - 1))

end

end A036543.P9546849858266750801

namespace A036543

/-- `3*xor(2, a(n-1))` -/
def P9546849858266750801.Spec : Prop :=
  ∀ n, (P9546849858266750801.a n : ℤ) = A036543 n

end A036543

/-! ## A036543.P7391846646188612295

`∑[3*a(n-1)]` with `a(0)=1, a(1)=8`
-/

namespace A036543.P7391846646188612295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036543.P7391846646188612295

namespace A036543

/-- `∑[3*a(n-1)]` -/
def P7391846646188612295.Spec : Prop :=
  ∀ n, (P7391846646188612295.a n : ℤ) = A036543 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7391846646188612295.correct : P7391846646188612295.Spec := by
  sequence_tactic Tactics.keepers_merged [A036543] [A036543.P7391846646188612295.f1, A036543.P7391846646188612295.a, A036543.P5163786072325499439.a] []

end A036543

/-! ## A036543.P18165206174956471140

`lcm(3, a(n-1)+2)` with `a(0)=1, a(1)=9`
-/

namespace A036543.P18165206174956471140
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 9] fun n a =>
  Nat.lcm 3 (a (n - 1) + 2)

end

end A036543.P18165206174956471140

namespace A036543

/-- `lcm(3, a(n-1)+2)` -/
def P18165206174956471140.Spec : Prop :=
  ∀ n, (P18165206174956471140.a n : ℤ) = A036543 n

end A036543

/-! ## A036543.P519424920551808723

`9-3*(1-a(n-1))` with `a(0)=1`
-/

namespace A036543.P519424920551808723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  9 - 3 * (1 - a (n - 1))

end

end A036543.P519424920551808723

namespace A036543

/-- `9-3*(1-a(n-1))` -/
def P519424920551808723.Spec : Prop :=
  ∀ n, P519424920551808723.a n = A036543 n

/-- Found by the tactic `recursion_induction`. -/
theorem P519424920551808723.correct : P519424920551808723.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036543, Nat.add_sub_cancel, A036543.P519424920551808723.a, A036543.P5163786072325499439.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036543, Nat.add_sub_cancel, A036543.P519424920551808723.a, A036543.P5163786072325499439.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036543

/-! ## A036543.P8168302721195932772

`(a(n-1)+2)/(1-2/3)` with `a(0)=1`
-/

namespace A036543.P8168302721195932772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + 2) / (1 - (2 : ℚ) / 3)

end

end A036543.P8168302721195932772

namespace A036543

/-- `(a(n-1)+2)/(1-2/3)` -/
def P8168302721195932772.Spec : Prop :=
  ∀ n, P8168302721195932772.a n = (A036543 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8168302721195932772.correct : P8168302721195932772.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036543, Nat.add_sub_cancel, A036543.P8168302721195932772.a, A036543.P5163786072325499439.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036543, Nat.add_sub_cancel, A036543.P8168302721195932772.a, A036543.P5163786072325499439.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036543

/-! ## A036543.P6326145684884795721

`∑[a(n-1)+a(n-1)+a(n-1)]` with `a(0)=1, a(1)=8`
-/

namespace A036543.P6326145684884795721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036543.P6326145684884795721

namespace A036543

/-- `∑[a(n-1)+a(n-1)+a(n-1)]` -/
def P6326145684884795721.Spec : Prop :=
  ∀ n, (P6326145684884795721.a n : ℤ) = A036543 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P6326145684884795721.correct : P6326145684884795721.Spec := by
  sequence_tactic Tactics.offset_window_closers [A036543] [A036543.P6326145684884795721.f1, A036543.P6326145684884795721.a, A036543.P5163786072325499439.a] []

end A036543

/-! ## A036543.P7704780832706811734

`floor(a(n-1)+a(n-1)+a(n-1)+6)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A036543.P7704780832706811734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + 6))

end

end A036543.P7704780832706811734

namespace A036543

/-- `floor(a(n-1)+a(n-1)+a(n-1)+6)` -/
def P7704780832706811734.Spec : Prop :=
  ∀ n, (P7704780832706811734.a n : ℤ) = A036543 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7704780832706811734.correct : P7704780832706811734.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036543, Nat.add_sub_cancel, A036543.P7704780832706811734.a, A036543.P5163786072325499439.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036543, Nat.add_sub_cancel, A036543.P7704780832706811734.a, A036543.P5163786072325499439.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036543

/-! ## A036543.P16332822190644009852

`∑[A083583(n)]`
-/

namespace A036543.P16332822190644009852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083583 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036543.P16332822190644009852

namespace A036543

/-- `∑[A083583(n)]` -/
def P16332822190644009852.Spec : Prop :=
  ∀ n, P16332822190644009852.a n = A036543 n

end A036543

/-! ## A036543.P8884550841583900162

`A220944(2*n)`
-/

namespace A036543.P8884550841583900162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220944 (2 * n)

end

end A036543.P8884550841583900162

namespace A036543

/-- `A220944(2*n)` -/
def P8884550841583900162.Spec : Prop :=
  ∀ n, P8884550841583900162.a n = A036543 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8884550841583900162.correct : P8884550841583900162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036543] [A036543.P8884550841583900162.a, A036543.P5163786072325499439.a] [A220944, A220944.P9188669809391013596.a]

end A036543

/-! ## A036543.P11402911931482264364

`∑{#}[n, C(n, #)*A146541(#)]`
-/

namespace A036543.P11402911931482264364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A146541 k

end

end A036543.P11402911931482264364

namespace A036543

/-- `∑{#}[n, C(n, #)*A146541(#)]` -/
def P11402911931482264364.Spec : Prop :=
  ∀ n, P11402911931482264364.a n = A036543 n

end A036543

/-! ## A036543.P9275415081217816055

`and(A171498(n), A199108(n))`
-/

namespace A036543.P9275415081217816055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A171498 n) (A199108 n)

end

end A036543.P9275415081217816055

namespace A036543

/-- `and(A171498(n), A199108(n))` -/
def P9275415081217816055.Spec : Prop :=
  ∀ n, P9275415081217816055.a n = A036543 n

end A036543

/-! ## A036543.P4946905901628158262

`Δ[3*a(n-1)]-3` with `a(0)=2`
-/

namespace A036543.P4946905901628158262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 3

end

end A036543.P4946905901628158262

namespace A036543

/-- `Δ[3*a(n-1)]-3` -/
def P4946905901628158262.Spec : Prop :=
  ∀ n, P4946905901628158262.a n = A036543 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4946905901628158262.correct : P4946905901628158262.Spec := by
  sequence_tactic Tactics.keepers_merged [A036543] [A036543.P4946905901628158262.f1, A036543.P4946905901628158262.a, A036543.P5163786072325499439.a] []

end A036543

/-! ## A036543.P13944001737970302540

`Δ[Δ[A061983(n)]]`
-/

namespace A036543.P13944001737970302540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061983 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A036543.P13944001737970302540

namespace A036543

/-- `Δ[Δ[A061983(n)]]` -/
def P13944001737970302540.Spec : Prop :=
  ∀ n, P13944001737970302540.a n = A036543 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13944001737970302540.correct : P13944001737970302540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036543] [A036543.P13944001737970302540.f2, A036543.P13944001737970302540.f1, A036543.P13944001737970302540.a, A036543.P5163786072325499439.a] [A061983, A061983.P6607070204655582781.a]

end A036543

/-!
# A036544: a(n) = (2*(1 + n + (((10^n-1)/9) - n)/9)).

The programs for A036544, the canonical program `A036544.P9728092277201156022` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036544 has offset 0).

The definition of A036544 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(1+n+((10^n-1)/9-n)/9)` (program `A036544.P6627234143986673147`, by `A036544.P6627234143986673147.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A036544.P16076826910355179327

`ogf((2-20x+2x^2)/(1-12x+21x^2-10x^3))`
-/

namespace A036544.P16076826910355179327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -20, 2] [1, -12, 21, -10] n

end

end A036544.P16076826910355179327

namespace A036544

/-- `ogf((2-20x+2x^2)/(1-12x+21x^2-10x^3))` -/
def P16076826910355179327.Spec : Prop :=
  ∀ n, P16076826910355179327.a n = A036544 n

/-- Found by the tactic `generating_function`. -/
theorem P16076826910355179327.correct : P16076826910355179327.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036544, Nat.add_sub_cancel, A036544.P16076826910355179327.a, A036544.P9728092277201156022.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A036544

/-! ## A036544.P9728092277201156022

`12*a(n-1)-21*a(n-2)+10*a(n-3)` with `a(0)=2, a(1)=4, a(2)=8`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036544

/-- `12*a(n-1)-21*a(n-2)+10*a(n-3)` -/
def P9728092277201156022.Spec : Prop :=
  ∀ n, P9728092277201156022.a n = A036544 n

theorem P9728092277201156022.correct : P9728092277201156022.Spec := by
  intro n
  simp only [A036544]

end A036544

/-! ## A036544.P6627234143986673147

`2*(1+n+((10^n-1)/9-n)/9)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A036544.P6627234143986673147
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((1 + n : ℚ) + (((10 ^ n : ℤ) - 1 : ℚ) / 9 - (n : ℚ)) / 9)

end

end A036544.P6627234143986673147

namespace A036544

/-- `2*(1+n+((10^n-1)/9-n)/9)` -/
def P6627234143986673147.Spec : Prop :=
  ∀ n, P6627234143986673147.a n = (A036544 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P6627234143986673147.correct : P6627234143986673147.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A036544, Nat.add_sub_cancel, A036544.P6627234143986673147.a, A036544.P9728092277201156022.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A036544, Nat.add_sub_cancel, A036544.P6627234143986673147.a, A036544.P9728092277201156022.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036544

/-! ## A036544.P8091706667430373587

`∑[∑[10*a(n-1)]]` with `a(0)=2, a(1)=0, a(2)=2`
-/

namespace A036544.P8091706667430373587
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 0, 2] fun n f2 =>
  10 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036544.P8091706667430373587

namespace A036544

/-- `∑[∑[10*a(n-1)]]` -/
def P8091706667430373587.Spec : Prop :=
  ∀ n, (P8091706667430373587.a n : ℤ) = A036544 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8091706667430373587.correct : P8091706667430373587.Spec := by
  sequence_tactic Tactics.keepers_merged [A036544] [A036544.P8091706667430373587.f2, A036544.P8091706667430373587.f1, A036544.P8091706667430373587.a, A036544.P9728092277201156022.a] []

end A036544

/-! ## A036544.P13355376672704362509

`10*a(n-1)-16*n` with `a(0)=2`
-/

namespace A036544.P13355376672704362509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  10 * a (n - 1) - (16 * n : ℤ)

end

end A036544.P13355376672704362509

namespace A036544

/-- `10*a(n-1)-16*n` -/
def P13355376672704362509.Spec : Prop :=
  ∀ n, P13355376672704362509.a n = A036544 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13355376672704362509.correct : P13355376672704362509.Spec := by
  sequence_tactic Tactics.keepers_merged [A036544] [A036544.P13355376672704362509.a, A036544.P9728092277201156022.a] []

end A036544

/-! ## A036544.P11458956990796380583

`∑[A092900(A004273(n))+A040000(n)]`
-/

namespace A036544.P11458956990796380583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092900 (A004273 n).toNat + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036544.P11458956990796380583

namespace A036544

/-- `∑[A092900(A004273(n))+A040000(n)]` -/
def P11458956990796380583.Spec : Prop :=
  ∀ n, P11458956990796380583.a n = A036544 n

end A036544

/-! ## A036544.P16480870194547891673

`∑[A002276(n)+2]-A002276(n)`
-/

namespace A036544.P16480870194547891673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002276 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A002276 n

end

end A036544.P16480870194547891673

namespace A036544

/-- `∑[A002276(n)+2]-A002276(n)` -/
def P16480870194547891673.Spec : Prop :=
  ∀ n, P16480870194547891673.a n = A036544 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16480870194547891673.correct : P16480870194547891673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036544] [A036544.P16480870194547891673.f1, A036544.P16480870194547891673.a, A036544.P9728092277201156022.a] [A002276, A002276.P5858072646950609456.a]

end A036544

/-!
# A036545: a(n) = T(4,n), array T given by A048471.

The programs for A036545, the canonical program `A036545.P10477077024341625309` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036545 has offset 0).

The definition of A036545 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036545.P10477077024341625309

`8*3^n-7`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036545

/-- `8*3^n-7` -/
def P10477077024341625309.Spec : Prop :=
  ∀ n, P10477077024341625309.a n = A036545 n

theorem P10477077024341625309.correct : P10477077024341625309.Spec := by
  intro n
  simp only [A036545]

end A036545

/-! ## A036545.P13516162096204886048

`ogf((1+13x)/(1-4x+3x^2))`
-/

namespace A036545.P13516162096204886048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 13] [1, -4, 3] n

end

end A036545.P13516162096204886048

namespace A036545

/-- `ogf((1+13x)/(1-4x+3x^2))` -/
def P13516162096204886048.Spec : Prop :=
  ∀ n, P13516162096204886048.a n = A036545 n

/-- Found by the tactic `generating_function`. -/
theorem P13516162096204886048.correct : P13516162096204886048.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036545, Nat.add_sub_cancel, A036545.P13516162096204886048.a, A036545.P10477077024341625309.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A036545

/-! ## A036545.P593168514815841511

`3*a(n-1)+14` with `a(0)=1`
-/

namespace A036545.P593168514815841511
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + 14

end

end A036545.P593168514815841511

namespace A036545

/-- `3*a(n-1)+14` -/
def P593168514815841511.Spec : Prop :=
  ∀ n, (P593168514815841511.a n : ℤ) = A036545 n

/-- Found by the tactic `recursion_induction`. -/
theorem P593168514815841511.correct : P593168514815841511.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036545, Nat.add_sub_cancel, A036545.P593168514815841511.a, A036545.P10477077024341625309.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036545, Nat.add_sub_cancel, A036545.P593168514815841511.a, A036545.P10477077024341625309.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036545

/-! ## A036545.P14042179853935759244

`xor(9, 8*3^n)`
-/

namespace A036545.P14042179853935759244
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 9 (8 * 3 ^ n)

end

end A036545.P14042179853935759244

namespace A036545

/-- `xor(9, 8*3^n)` -/
def P14042179853935759244.Spec : Prop :=
  ∀ n, (P14042179853935759244.a n : ℤ) = A036545 n

end A036545

/-! ## A036545.P17108372436639141957

`∑[record[3*T(n-1,k)]]` with `a(0)=1, a(1)=16`
-/

namespace A036545.P17108372436639141957
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 16] fun n f2 =>
  3 * SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036545.P17108372436639141957

namespace A036545

/-- `∑[record[3*T(n-1,k)]]` -/
def P17108372436639141957.Spec : Prop :=
  ∀ n, (P17108372436639141957.a n : ℤ) = A036545 n

end A036545

/-! ## A036545.P799976100764453600

`∑[3*a(n-1)]` with `a(0)=1, a(1)=16`
-/

namespace A036545.P799976100764453600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 16] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036545.P799976100764453600

namespace A036545

/-- `∑[3*a(n-1)]` -/
def P799976100764453600.Spec : Prop :=
  ∀ n, (P799976100764453600.a n : ℤ) = A036545 n

/-- Found by the tactic `keepers_merged`. -/
theorem P799976100764453600.correct : P799976100764453600.Spec := by
  sequence_tactic Tactics.keepers_merged [A036545] [A036545.P799976100764453600.f1, A036545.P799976100764453600.a, A036545.P10477077024341625309.a] []

end A036545

/-! ## A036545.P12443193549991125340

`Δ[3*a(n-1)]-7` with `a(0)=4`
-/

namespace A036545.P12443193549991125340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 7

end

end A036545.P12443193549991125340

namespace A036545

/-- `Δ[3*a(n-1)]-7` -/
def P12443193549991125340.Spec : Prop :=
  ∀ n, P12443193549991125340.a n = A036545 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12443193549991125340.correct : P12443193549991125340.Spec := by
  sequence_tactic Tactics.keepers_merged [A036545] [A036545.P12443193549991125340.f1, A036545.P12443193549991125340.a, A036545.P10477077024341625309.a] []

end A036545

/-! ## A036545.P8415341648199758080

`17-3*(1-a(n-1))` with `a(0)=1`
-/

namespace A036545.P8415341648199758080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  17 - 3 * (1 - a (n - 1))

end

end A036545.P8415341648199758080

namespace A036545

/-- `17-3*(1-a(n-1))` -/
def P8415341648199758080.Spec : Prop :=
  ∀ n, P8415341648199758080.a n = A036545 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8415341648199758080.correct : P8415341648199758080.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036545, Nat.add_sub_cancel, A036545.P8415341648199758080.a, A036545.P10477077024341625309.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036545, Nat.add_sub_cancel, A036545.P8415341648199758080.a, A036545.P10477077024341625309.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036545

/-! ## A036545.P1672048713981364865

`lcm(3, a(n-1)+3)+5` with `a(0)=1`
-/

namespace A036545.P1672048713981364865
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 3 (a (n - 1) + 3) + 5

end

end A036545.P1672048713981364865

namespace A036545

/-- `lcm(3, a(n-1)+3)+5` -/
def P1672048713981364865.Spec : Prop :=
  ∀ n, (P1672048713981364865.a n : ℤ) = A036545 n

end A036545

/-! ## A036545.P15244599091549418546

`∑[a(n-1)/sqrt(1/9)]` with `a(0)=1, a(1)=16`
-/

namespace A036545.P15244599091549418546
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1, 16] fun n f1 =>
  f1 (n - 1) / Real.sqrt ((1 : ℚ) / 9 : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036545.P15244599091549418546

namespace A036545

/-- `∑[a(n-1)/sqrt(1/9)]` -/
def P15244599091549418546.Spec : Prop :=
  ∀ n, P15244599091549418546.a n = (A036545 n : ℝ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15244599091549418546.correct : P15244599091549418546.Spec := by
  sequence_tactic Tactics.offset_window_closers [A036545] [A036545.P15244599091549418546.f1, A036545.P15244599091549418546.a, A036545.P10477077024341625309.a] []

end A036545

/-! ## A036545.P1673912571450256355

`abs(6-A198644(n))`
-/

namespace A036545.P1673912571450256355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |6 - A198644 n|

end

end A036545.P1673912571450256355

namespace A036545

/-- `abs(6-A198644(n))` -/
def P1673912571450256355.Spec : Prop :=
  ∀ n, P1673912571450256355.a n = A036545 n

end A036545

/-! ## A036545.P339779632522547965

`ceil(A036546(n)/2)`
-/

namespace A036545.P339779632522547965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A036546 n : ℚ) / 2⌉

end

end A036545.P339779632522547965

namespace A036545

/-- `ceil(A036546(n)/2)` -/
def P339779632522547965.Spec : Prop :=
  ∀ n, P339779632522547965.a n = A036545 n

end A036545

/-! ## A036545.P16711778779345455067

`A188825(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A036545.P16711778779345455067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A188825 (n + 1) + a (n - 1)

end

end A036545.P16711778779345455067

namespace A036545

/-- `A188825(n+1)+a(n-1)` -/
def P16711778779345455067.Spec : Prop :=
  ∀ n, P16711778779345455067.a n = A036545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16711778779345455067.correct : P16711778779345455067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036545] [A036545.P16711778779345455067.a, A036545.P10477077024341625309.a] [A188825, A188825.P8711453944251999547.a]

end A036545

/-! ## A036545.P1385646367977131931

`and(A198644(n), A199111(n))`
-/

namespace A036545.P1385646367977131931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A198644 n) (A199111 n)

end

end A036545.P1385646367977131931

namespace A036545

/-- `and(A198644(n), A199111(n))` -/
def P1385646367977131931.Spec : Prop :=
  ∀ n, P1385646367977131931.a n = A036545 n

end A036545

/-! ## A036545.P4099160835161655664

`∑[A040000(n)²*A074324(2*n)]`
-/

namespace A036545.P4099160835161655664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n ^ 2 * A074324 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036545.P4099160835161655664

namespace A036545

/-- `∑[A040000(n)²*A074324(2*n)]` -/
def P4099160835161655664.Spec : Prop :=
  ∀ n, P4099160835161655664.a n = A036545 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4099160835161655664.correct : P4099160835161655664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036545] [A036545.P4099160835161655664.f1, A036545.P4099160835161655664.a, A036545.P10477077024341625309.a] [A040000, A040000.P13981935369101830614.a, A074324, A074324.P13461627503322986304.a]

end A036545

/-! ## A036545.P4470497568981783936

`(A036547(n)+3)/4`
-/

namespace A036545.P4470497568981783936
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036547 n + 3 : ℚ) / 4

end

end A036545.P4470497568981783936

namespace A036545

/-- `(A036547(n)+3)/4` -/
def P4470497568981783936.Spec : Prop :=
  ∀ n, P4470497568981783936.a n = (A036545 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4470497568981783936.correct : P4470497568981783936.Spec := by
  intro n
  simp only [A036545, Nat.add_sub_cancel, A036545.P4470497568981783936.a, A036545.P10477077024341625309.a, A036547, A036547.P8961781053565525089.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036545

/-! ## A036545.P2293961322427538283

`∑[A188825(n+1)%A188845(n+1)]`
-/

namespace A036545.P2293961322427538283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A188825 (n + 1)) (A188845 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036545.P2293961322427538283

namespace A036545

/-- `∑[A188825(n+1)%A188845(n+1)]` -/
def P2293961322427538283.Spec : Prop :=
  ∀ n, P2293961322427538283.a n = A036545 n

end A036545

/-! ## A036545.P15682288535675696209

`and(A141722(n), A198644(n))`
-/

namespace A036545.P15682288535675696209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A141722 n) (A198644 n)

end

end A036545.P15682288535675696209

namespace A036545

/-- `and(A141722(n), A198644(n))` -/
def P15682288535675696209.Spec : Prop :=
  ∀ n, P15682288535675696209.a n = A036545 n

end A036545

/-! ## A036545.P4238165292828770458

`A048471(eq[4, A002262(n)])`
-/

namespace A036545.P4238165292828770458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048471 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A036545.P4238165292828770458

namespace A036545

/-- `A048471(eq[4, A002262(n)])` -/
def P4238165292828770458.Spec : Prop :=
  ∀ n, P4238165292828770458.a n = A036545 n

end A036545

/-!
# A036546: a(n) = T(5,n), array T given by A048471.

The programs for A036546, the canonical program `A036546.P11218812028669592346` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036546 has offset 0).

The definition of A036546 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036546.P11218812028669592346

`16*3^n-15`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036546

/-- `16*3^n-15` -/
def P11218812028669592346.Spec : Prop :=
  ∀ n, P11218812028669592346.a n = A036546 n

theorem P11218812028669592346.correct : P11218812028669592346.Spec := by
  intro n
  simp only [A036546]

end A036546

/-! ## A036546.P14227806703346243955

`ogf((1+29x)/(1-4x+3x^2))`
-/

namespace A036546.P14227806703346243955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 29] [1, -4, 3] n

end

end A036546.P14227806703346243955

namespace A036546

/-- `ogf((1+29x)/(1-4x+3x^2))` -/
def P14227806703346243955.Spec : Prop :=
  ∀ n, P14227806703346243955.a n = A036546 n

/-- Found by the tactic `generating_function`. -/
theorem P14227806703346243955.correct : P14227806703346243955.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036546, Nat.add_sub_cancel, A036546.P14227806703346243955.a, A036546.P11218812028669592346.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A036546

/-! ## A036546.P11710225956122808907

`3*a(n-1)+30` with `a(0)=1`
-/

namespace A036546.P11710225956122808907
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + 30

end

end A036546.P11710225956122808907

namespace A036546

/-- `3*a(n-1)+30` -/
def P11710225956122808907.Spec : Prop :=
  ∀ n, (P11710225956122808907.a n : ℤ) = A036546 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11710225956122808907.correct : P11710225956122808907.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036546, Nat.add_sub_cancel, A036546.P11710225956122808907.a, A036546.P11218812028669592346.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036546, Nat.add_sub_cancel, A036546.P11710225956122808907.a, A036546.P11218812028669592346.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036546

/-! ## A036546.P391058671175506964

`3*(10+a(n-1))` with `a(0)=1`
-/

namespace A036546.P391058671175506964
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * (10 + a (n - 1))

end

end A036546.P391058671175506964

namespace A036546

/-- `3*(10+a(n-1))` -/
def P391058671175506964.Spec : Prop :=
  ∀ n, (P391058671175506964.a n : ℤ) = A036546 n

/-- Found by the tactic `recursion_induction`. -/
theorem P391058671175506964.correct : P391058671175506964.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036546, Nat.add_sub_cancel, A036546.P391058671175506964.a, A036546.P11218812028669592346.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036546, Nat.add_sub_cancel, A036546.P391058671175506964.a, A036546.P11218812028669592346.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036546

/-! ## A036546.P1064814063129868447

`lcm(3, 10+a(n-1))` with `a(0)=1`
-/

namespace A036546.P1064814063129868447
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 3 (10 + a (n - 1))

end

end A036546.P1064814063129868447

namespace A036546

/-- `lcm(3, 10+a(n-1))` -/
def P1064814063129868447.Spec : Prop :=
  ∀ n, (P1064814063129868447.a n : ℤ) = A036546 n

end A036546

/-! ## A036546.P13193494576824158974

`3*or(10, a(n-1))` with `a(0)=1`
-/

namespace A036546.P13193494576824158974
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * Nat.lor 10 (a (n - 1))

end

end A036546.P13193494576824158974

namespace A036546

/-- `3*or(10, a(n-1))` -/
def P13193494576824158974.Spec : Prop :=
  ∀ n, (P13193494576824158974.a n : ℤ) = A036546 n

end A036546

/-! ## A036546.P11720162519241237081

`3*xor(10, a(n-1))` with `a(0)=1`
-/

namespace A036546.P11720162519241237081
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * Nat.xor 10 (a (n - 1))

end

end A036546.P11720162519241237081

namespace A036546

/-- `3*xor(10, a(n-1))` -/
def P11720162519241237081.Spec : Prop :=
  ∀ n, (P11720162519241237081.a n : ℤ) = A036546 n

end A036546

/-! ## A036546.P2544365250667681993

`∑[3*a(n-1)]` with `a(0)=1, a(1)=32`
-/

namespace A036546.P2544365250667681993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 32] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036546.P2544365250667681993

namespace A036546

/-- `∑[3*a(n-1)]` -/
def P2544365250667681993.Spec : Prop :=
  ∀ n, (P2544365250667681993.a n : ℤ) = A036546 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2544365250667681993.correct : P2544365250667681993.Spec := by
  sequence_tactic Tactics.keepers_merged [A036546] [A036546.P2544365250667681993.f1, A036546.P2544365250667681993.a, A036546.P11218812028669592346.a] []

end A036546

/-! ## A036546.P6542437211881227045

`33-3*(1-a(n-1))` with `a(0)=1`
-/

namespace A036546.P6542437211881227045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  33 - 3 * (1 - a (n - 1))

end

end A036546.P6542437211881227045

namespace A036546

/-- `33-3*(1-a(n-1))` -/
def P6542437211881227045.Spec : Prop :=
  ∀ n, P6542437211881227045.a n = A036546 n

/-- Found by the tactic `recursion_induction`. -/
theorem P6542437211881227045.correct : P6542437211881227045.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036546, Nat.add_sub_cancel, A036546.P6542437211881227045.a, A036546.P11218812028669592346.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036546, Nat.add_sub_cancel, A036546.P6542437211881227045.a, A036546.P11218812028669592346.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036546

/-! ## A036546.P17699859565267692676

`∑[A083583(n)/A025192(n)*A083583(n)]`
-/

namespace A036546.P17699859565267692676
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083583 n : ℚ) / (A025192 n : ℚ) * (A083583 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036546.P17699859565267692676

namespace A036546

/-- `∑[A083583(n)/A025192(n)*A083583(n)]` -/
def P17699859565267692676.Spec : Prop :=
  ∀ n, P17699859565267692676.a n = (A036546 n : ℚ)

end A036546

/-! ## A036546.P13516164607068922725

`ceil(A036547(n)/2)`
-/

namespace A036546.P13516164607068922725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A036547 n : ℚ) / 2⌉

end

end A036546.P13516164607068922725

namespace A036546

/-- `ceil(A036547(n)/2)` -/
def P13516164607068922725.Spec : Prop :=
  ∀ n, P13516164607068922725.a n = A036546 n

end A036546

/-! ## A036546.P12916775330819579289

`(A036548(n)+3)/4`
-/

namespace A036546.P12916775330819579289
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036548 n + 3 : ℚ) / 4

end

end A036546.P12916775330819579289

namespace A036546

/-- `(A036548(n)+3)/4` -/
def P12916775330819579289.Spec : Prop :=
  ∀ n, P12916775330819579289.a n = (A036546 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12916775330819579289.correct : P12916775330819579289.Spec := by
  intro n
  simp only [A036546, Nat.add_sub_cancel, A036546.P12916775330819579289.a, A036546.P11218812028669592346.a, A036548, A036548.P2748310777499833017.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036546

/-! ## A036546.P2129761334108110529

`∑[A083583(n)²/A025192(n)]`
-/

namespace A036546.P2129761334108110529
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083583 n ^ 2 : ℚ) / (A025192 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036546.P2129761334108110529

namespace A036546

/-- `∑[A083583(n)²/A025192(n)]` -/
def P2129761334108110529.Spec : Prop :=
  ∀ n, P2129761334108110529.a n = (A036546 n : ℚ)

end A036546

/-!
# A036547: a(n) = T(6,n), array T given by A048471.

The programs for A036547, the canonical program `A036547.P8961781053565525089` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036547 has offset 0).

The definition of A036547 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036547.P8961781053565525089

`32*3^n-31`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036547

/-- `32*3^n-31` -/
def P8961781053565525089.Spec : Prop :=
  ∀ n, P8961781053565525089.a n = A036547 n

theorem P8961781053565525089.correct : P8961781053565525089.Spec := by
  intro n
  simp only [A036547]

end A036547

/-! ## A036547.P9439573903876931019

`ogf((1+61x)/(1-4x+3x^2))`
-/

namespace A036547.P9439573903876931019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 61] [1, -4, 3] n

end

end A036547.P9439573903876931019

namespace A036547

/-- `ogf((1+61x)/(1-4x+3x^2))` -/
def P9439573903876931019.Spec : Prop :=
  ∀ n, P9439573903876931019.a n = A036547 n

/-- Found by the tactic `generating_function`. -/
theorem P9439573903876931019.correct : P9439573903876931019.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036547, Nat.add_sub_cancel, A036547.P9439573903876931019.a, A036547.P8961781053565525089.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A036547

/-! ## A036547.P9599105043360548805

`3*a(n-1)+62` with `a(0)=1`
-/

namespace A036547.P9599105043360548805
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + 62

end

end A036547.P9599105043360548805

namespace A036547

/-- `3*a(n-1)+62` -/
def P9599105043360548805.Spec : Prop :=
  ∀ n, (P9599105043360548805.a n : ℤ) = A036547 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9599105043360548805.correct : P9599105043360548805.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036547, Nat.add_sub_cancel, A036547.P9599105043360548805.a, A036547.P8961781053565525089.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036547, Nat.add_sub_cancel, A036547.P9599105043360548805.a, A036547.P8961781053565525089.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036547

/-! ## A036547.P16784102692462466175

`record[3*T(n-1,k)+62]` with `a(0)=1`
-/

namespace A036547.P16784102692462466175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * SequenceMachineLib.triUp f1 n + 62

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A036547.P16784102692462466175

namespace A036547

/-- `record[3*T(n-1,k)+62]` -/
def P16784102692462466175.Spec : Prop :=
  ∀ n, (P16784102692462466175.a n : ℤ) = A036547 n

end A036547

/-! ## A036547.P12507848214813152756

`∑[3*a(n-1)]` with `a(0)=1, a(1)=64`
-/

namespace A036547.P12507848214813152756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 64] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036547.P12507848214813152756

namespace A036547

/-- `∑[3*a(n-1)]` -/
def P12507848214813152756.Spec : Prop :=
  ∀ n, (P12507848214813152756.a n : ℤ) = A036547 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12507848214813152756.correct : P12507848214813152756.Spec := by
  sequence_tactic Tactics.keepers_merged [A036547] [A036547.P12507848214813152756.f1, A036547.P12507848214813152756.a, A036547.P8961781053565525089.a] []

end A036547

/-! ## A036547.P14609564064075063023

`65-3*(1-a(n-1))` with `a(0)=1`
-/

namespace A036547.P14609564064075063023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  65 - 3 * (1 - a (n - 1))

end

end A036547.P14609564064075063023

namespace A036547

/-- `65-3*(1-a(n-1))` -/
def P14609564064075063023.Spec : Prop :=
  ∀ n, P14609564064075063023.a n = A036547 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14609564064075063023.correct : P14609564064075063023.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036547, Nat.add_sub_cancel, A036547.P14609564064075063023.a, A036547.P8961781053565525089.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036547, Nat.add_sub_cancel, A036547.P14609564064075063023.a, A036547.P8961781053565525089.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036547

/-! ## A036547.P12922317239042465977

`∑[abs(∏[-a(n-1)])]` with `a(0)=1, a(1)=64, a(2)=3`
-/

namespace A036547.P12922317239042465977
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 64, 3] fun n f2 =>
  -f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ j ∈ Finset.range (n + 1), f2 j|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036547.P12922317239042465977

namespace A036547

/-- `∑[abs(∏[-a(n-1)])]` -/
def P12922317239042465977.Spec : Prop :=
  ∀ n, P12922317239042465977.a n = A036547 n

end A036547

/-! ## A036547.P5883061225277637247

`or(1, 8*A302507(n))`
-/

namespace A036547.P5883061225277637247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (8 * A302507 n)

end

end A036547.P5883061225277637247

namespace A036547

/-- `or(1, 8*A302507(n))` -/
def P5883061225277637247.Spec : Prop :=
  ∀ n, P5883061225277637247.a n = A036547 n

end A036547

/-! ## A036547.P8838524403143347250

`or(1, 64*A003462(n))`
-/

namespace A036547.P8838524403143347250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (64 * A003462 n)

end

end A036547.P8838524403143347250

namespace A036547

/-- `or(1, 64*A003462(n))` -/
def P8838524403143347250.Spec : Prop :=
  ∀ n, P8838524403143347250.a n = A036547 n

end A036547

/-! ## A036547.P3976909216182160600

`ceil(A036548(n)/2)`
-/

namespace A036547.P3976909216182160600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A036548 n : ℚ) / 2⌉

end

end A036547.P3976909216182160600

namespace A036547

/-- `ceil(A036548(n)/2)` -/
def P3976909216182160600.Spec : Prop :=
  ∀ n, P3976909216182160600.a n = A036547 n

end A036547

/-! ## A036547.P16322393737603843507

`ceil(A036549(n)/4)`
-/

namespace A036547.P16322393737603843507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A036549 n : ℚ) / 4⌉

end

end A036547.P16322393737603843507

namespace A036547

/-- `ceil(A036549(n)/4)` -/
def P16322393737603843507.Spec : Prop :=
  ∀ n, P16322393737603843507.a n = A036547 n

end A036547

/-! ## A036547.P9291949959118234630

`A048471(eq[6, A002262(n)])`
-/

namespace A036547.P9291949959118234630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048471 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A036547.P9291949959118234630

namespace A036547

/-- `A048471(eq[6, A002262(n)])` -/
def P9291949959118234630.Spec : Prop :=
  ∀ n, P9291949959118234630.a n = A036547 n

end A036547

/-!
# A036548: a(n) = T(7,n), array T given by A048471.

The programs for A036548, the canonical program `A036548.P2748310777499833017` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036548 has offset 0).

The definition of A036548 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036548.P2748310777499833017

`64*3^n-63`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036548

/-- `64*3^n-63` -/
def P2748310777499833017.Spec : Prop :=
  ∀ n, P2748310777499833017.a n = A036548 n

theorem P2748310777499833017.correct : P2748310777499833017.Spec := by
  intro n
  simp only [A036548]

end A036548

/-! ## A036548.P4719428031122459779

`ogf((1+125x)/(1-4x+3x^2))`
-/

namespace A036548.P4719428031122459779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 125] [1, -4, 3] n

end

end A036548.P4719428031122459779

namespace A036548

/-- `ogf((1+125x)/(1-4x+3x^2))` -/
def P4719428031122459779.Spec : Prop :=
  ∀ n, P4719428031122459779.a n = A036548 n

/-- Found by the tactic `generating_function`. -/
theorem P4719428031122459779.correct : P4719428031122459779.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036548, Nat.add_sub_cancel, A036548.P4719428031122459779.a, A036548.P2748310777499833017.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A036548

/-! ## A036548.P3499490859266604326

`3*a(n-1)+126` with `a(0)=1`
-/

namespace A036548.P3499490859266604326
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + 126

end

end A036548.P3499490859266604326

namespace A036548

/-- `3*a(n-1)+126` -/
def P3499490859266604326.Spec : Prop :=
  ∀ n, (P3499490859266604326.a n : ℤ) = A036548 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3499490859266604326.correct : P3499490859266604326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036548, Nat.add_sub_cancel, A036548.P3499490859266604326.a, A036548.P2748310777499833017.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036548, Nat.add_sub_cancel, A036548.P3499490859266604326.a, A036548.P2748310777499833017.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036548

/-! ## A036548.P14077239842784695214

`3*(42+a(n-1))` with `a(0)=1`
-/

namespace A036548.P14077239842784695214
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * (42 + a (n - 1))

end

end A036548.P14077239842784695214

namespace A036548

/-- `3*(42+a(n-1))` -/
def P14077239842784695214.Spec : Prop :=
  ∀ n, (P14077239842784695214.a n : ℤ) = A036548 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14077239842784695214.correct : P14077239842784695214.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036548, Nat.add_sub_cancel, A036548.P14077239842784695214.a, A036548.P2748310777499833017.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036548, Nat.add_sub_cancel, A036548.P14077239842784695214.a, A036548.P2748310777499833017.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036548

/-! ## A036548.P9209305269573553560

`3*or(43, a(n-1))` with `a(0)=1`
-/

namespace A036548.P9209305269573553560
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * Nat.lor 43 (a (n - 1))

end

end A036548.P9209305269573553560

namespace A036548

/-- `3*or(43, a(n-1))` -/
def P9209305269573553560.Spec : Prop :=
  ∀ n, (P9209305269573553560.a n : ℤ) = A036548 n

end A036548

/-! ## A036548.P248544631050467118

`∑[3*a(n-1)]` with `a(0)=1, a(1)=128`
-/

namespace A036548.P248544631050467118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 128] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036548.P248544631050467118

namespace A036548

/-- `∑[3*a(n-1)]` -/
def P248544631050467118.Spec : Prop :=
  ∀ n, (P248544631050467118.a n : ℤ) = A036548 n

/-- Found by the tactic `keepers_merged`. -/
theorem P248544631050467118.correct : P248544631050467118.Spec := by
  sequence_tactic Tactics.keepers_merged [A036548] [A036548.P248544631050467118.f1, A036548.P248544631050467118.a, A036548.P2748310777499833017.a] []

end A036548

/-! ## A036548.P13882992797807275650

`ceil(A036549(n)/2)`
-/

namespace A036548.P13882992797807275650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A036549 n : ℚ) / 2⌉

end

end A036548.P13882992797807275650

namespace A036548

/-- `ceil(A036549(n)/2)` -/
def P13882992797807275650.Spec : Prop :=
  ∀ n, P13882992797807275650.a n = A036548 n

end A036548

/-! ## A036548.P17055110819493040233

`round(sqrt(A036547(n)*A036549(n)))`
-/

namespace A036548.P17055110819493040233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A036547 n * A036549 n : ℝ))

end

end A036548.P17055110819493040233

namespace A036548

/-- `round(sqrt(A036547(n)*A036549(n)))` -/
def P17055110819493040233.Spec : Prop :=
  ∀ n, P17055110819493040233.a n = A036548 n

end A036548

/-! ## A036548.P10085534724996201102

`round(A036549(n)/A000034(A046807(n+1)))`
-/

namespace A036548.P10085534724996201102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A036549 n : ℚ) / (A000034 (A046807 (n + 1)).toNat : ℚ))

end

end A036548.P10085534724996201102

namespace A036548

/-- `round(A036549(n)/A000034(A046807(n+1)))` -/
def P10085534724996201102.Spec : Prop :=
  ∀ n, P10085534724996201102.a n = A036548 n

end A036548

/-!
# A036549: a(n) = T(8,n), array T given by A048471.

The programs for A036549, the canonical program `A036549.P2639299217749662331` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036549 has offset 0).

The definition of A036549 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036549.P2639299217749662331

`128*3^n-127`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036549

/-- `128*3^n-127` -/
def P2639299217749662331.Spec : Prop :=
  ∀ n, P2639299217749662331.a n = A036549 n

theorem P2639299217749662331.correct : P2639299217749662331.Spec := by
  intro n
  simp only [A036549]

end A036549

/-! ## A036549.P4158411582381950529

`ogf((1+253x)/(1-4x+3x^2))`
-/

namespace A036549.P4158411582381950529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 253] [1, -4, 3] n

end

end A036549.P4158411582381950529

namespace A036549

/-- `ogf((1+253x)/(1-4x+3x^2))` -/
def P4158411582381950529.Spec : Prop :=
  ∀ n, P4158411582381950529.a n = A036549 n

/-- Found by the tactic `generating_function`. -/
theorem P4158411582381950529.correct : P4158411582381950529.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036549, Nat.add_sub_cancel, A036549.P4158411582381950529.a, A036549.P2639299217749662331.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A036549

/-! ## A036549.P10846038824785920434

`3*a(n-1)+254` with `a(0)=1`
-/

namespace A036549.P10846038824785920434
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + 254

end

end A036549.P10846038824785920434

namespace A036549

/-- `3*a(n-1)+254` -/
def P10846038824785920434.Spec : Prop :=
  ∀ n, (P10846038824785920434.a n : ℤ) = A036549 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10846038824785920434.correct : P10846038824785920434.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A036549, Nat.add_sub_cancel, A036549.P10846038824785920434.a, A036549.P2639299217749662331.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A036549, Nat.add_sub_cancel, A036549.P10846038824785920434.a, A036549.P2639299217749662331.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A036549

/-! ## A036549.P14777708387172354493

`∑[3*a(n-1)]` with `a(0)=1, a(1)=256`
-/

namespace A036549.P14777708387172354493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 256] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036549.P14777708387172354493

namespace A036549

/-- `∑[3*a(n-1)]` -/
def P14777708387172354493.Spec : Prop :=
  ∀ n, (P14777708387172354493.a n : ℤ) = A036549 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14777708387172354493.correct : P14777708387172354493.Spec := by
  sequence_tactic Tactics.keepers_merged [A036549] [A036549.P14777708387172354493.f1, A036549.P14777708387172354493.a, A036549.P2639299217749662331.a] []

end A036549

/-! ## A036549.P2013360586375698362

`abs(1-2*A036548(n))`
-/

namespace A036549.P2013360586375698362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - 2 * A036548 n|

end

end A036549.P2013360586375698362

namespace A036549

/-- `abs(1-2*A036548(n))` -/
def P2013360586375698362.Spec : Prop :=
  ∀ n, P2013360586375698362.a n = A036549 n

end A036549

/-! ## A036549.P17920918547195926928

`A048471(eq[8, A002262(n)])`
-/

namespace A036549.P17920918547195926928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048471 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A036549.P17920918547195926928

namespace A036549

/-- `A048471(eq[8, A002262(n)])` -/
def P17920918547195926928.Spec : Prop :=
  ∀ n, P17920918547195926928.a n = A036549 n

end A036549

/-!
# A036550: a(n) = T(0,n) + T(1,n-1) + ... + T(n,0), array T given by A048471.

The programs for A036550, the canonical program `A036550.P9426244778330507470` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036550 has offset 0).

The definition of A036550 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036550.P9426244778330507470

`ogf((1-5x+9x^2-5x^3)/(1-8x+24x^2-34x^3+23x^4-6x^5))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036550

/-- `ogf((1-5x+9x^2-5x^3)/(1-8x+24x^2-34x^3+23x^4-6x^5))` -/
def P9426244778330507470.Spec : Prop :=
  ∀ n, P9426244778330507470.a n = A036550 n

theorem P9426244778330507470.correct : P9426244778330507470.Spec := by
  intro n
  simp only [A036550]

end A036550

/-! ## A036550.P10235174199096628714

`1/2*(3^(n+1)-2^(n+2)+2*n+3)`
-/

namespace A036550.P10235174199096628714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((3 ^ (n + 1) : ℤ) - (2 ^ (n + 2) : ℤ) + (2 * n : ℤ) + 3 : ℚ)

end

end A036550.P10235174199096628714

namespace A036550

/-- `1/2*(3^(n+1)-2^(n+2)+2*n+3)` -/
def P10235174199096628714.Spec : Prop :=
  ∀ n, P10235174199096628714.a n = (A036550 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10235174199096628714.correct : P10235174199096628714.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036550, Nat.add_sub_cancel, A036550.P10235174199096628714.a, A036550.P9426244778330507470.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A036550

/-! ## A036550.P12384963141292330080

`∑[∑[ogf((1-4x+5x^2)/(1-5x+6x^2))]]`
-/

namespace A036550.P12384963141292330080
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 5] [1, -5, 6] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036550.P12384963141292330080

namespace A036550

/-- `∑[∑[ogf((1-4x+5x^2)/(1-5x+6x^2))]]` -/
def P12384963141292330080.Spec : Prop :=
  ∀ n, P12384963141292330080.a n = A036550 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12384963141292330080.correct : P12384963141292330080.Spec := by
  sequence_tactic Tactics.keepers_merged [A036550] [A036550.P12384963141292330080.f2, A036550.P12384963141292330080.f1, A036550.P12384963141292330080.a, A036550.P9426244778330507470.a] []

end A036550

/-! ## A036550.P8533542683043318996

`∑[abs(xor(1, 2^n-3^n))]`
-/

namespace A036550.P8533542683043318996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 1 ((2 ^ n : ℤ) - (3 ^ n : ℤ))|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036550.P8533542683043318996

namespace A036550

/-- `∑[abs(xor(1, 2^n-3^n))]` -/
def P8533542683043318996.Spec : Prop :=
  ∀ n, P8533542683043318996.a n = A036550 n

end A036550

/-! ## A036550.P15726698339950938550

`∑[∑[3*a(n-1)]-2^n]` with `a(0)=2, a(1)=2`
-/

namespace A036550.P15726698339950938550
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n f2 =>
  3 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036550.P15726698339950938550

namespace A036550

/-- `∑[∑[3*a(n-1)]-2^n]` -/
def P15726698339950938550.Spec : Prop :=
  ∀ n, P15726698339950938550.a n = A036550 n

end A036550

/-! ## A036550.P8654478045273696171

`2^n+3*a(n-1)-2*n` with `a(0)=1`
-/

namespace A036550.P8654478045273696171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n : ℤ) + (3 * a (n - 1) - (2 * n : ℤ))

end

end A036550.P8654478045273696171

namespace A036550

/-- `2^n+3*a(n-1)-2*n` -/
def P8654478045273696171.Spec : Prop :=
  ∀ n, P8654478045273696171.a n = A036550 n

/-- Found by the tactic `generating_function`. -/
theorem P8654478045273696171.correct : P8654478045273696171.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036550, Nat.add_sub_cancel, A036550.P8654478045273696171.a, A036550.P9426244778330507470.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A036550

/-! ## A036550.P12982345676076049810

`3^n-2^n+a(n-1)+1` with `a(0)=1`
-/

namespace A036550.P12982345676076049810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (3 ^ n : ℤ) - (2 ^ n : ℤ) + (a (n - 1) + 1)

end

end A036550.P12982345676076049810

namespace A036550

/-- `3^n-2^n+a(n-1)+1` -/
def P12982345676076049810.Spec : Prop :=
  ∀ n, P12982345676076049810.a n = A036550 n

/-- Found by the tactic `generating_function`. -/
theorem P12982345676076049810.correct : P12982345676076049810.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036550, Nat.add_sub_cancel, A036550.P12982345676076049810.a, A036550.P9426244778330507470.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A036550

/-! ## A036550.P14100905462900202551

`∑[A083323(n)]`
-/

namespace A036550.P14100905462900202551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083323 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036550.P14100905462900202551

namespace A036550

/-- `∑[A083323(n)]` -/
def P14100905462900202551.Spec : Prop :=
  ∀ n, P14100905462900202551.a n = A036550 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14100905462900202551.correct : P14100905462900202551.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036550, Nat.add_sub_cancel, A036550.P14100905462900202551.f1, A036550.P14100905462900202551.a, A036550.P9426244778330507470.a, A083323, A083323.P7131212959900331336.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -5, 9, -5] [1, -8, 24, -34, 23, -6] [1] [1, -8, 24, -34, 23, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A036550

/-! ## A036550.P8023108878300502461

`∑[A001047(n)+1]`
-/

namespace A036550.P8023108878300502461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036550.P8023108878300502461

namespace A036550

/-- `∑[A001047(n)+1]` -/
def P8023108878300502461.Spec : Prop :=
  ∀ n, P8023108878300502461.a n = A036550 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8023108878300502461.correct : P8023108878300502461.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036550, Nat.add_sub_cancel, A036550.P8023108878300502461.f1, A036550.P8023108878300502461.a, A036550.P9426244778330507470.a, A001047, A001047.P13659031121335709313.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -5, 9, -5] [1, -8, 24, -34, 23, -6] [1] [1, -8, 24, -34, 23, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A036550

/-! ## A036550.P6356447893352089727

`∑[A240506(n)]-n`
-/

namespace A036550.P6356447893352089727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240506 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A036550.P6356447893352089727

namespace A036550

/-- `∑[A240506(n)]-n` -/
def P6356447893352089727.Spec : Prop :=
  ∀ n, P6356447893352089727.a n = A036550 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6356447893352089727.correct : P6356447893352089727.Spec := by
  sequence_tactic Tactics.window7_closers_references [A036550] [A036550.P6356447893352089727.f1, A036550.P6356447893352089727.a, A036550.P9426244778330507470.a] [A240506, A240506.P1371831391560847930.a]

end A036550

/-! ## A036550.P15596617399053431656

`2*A263622(n)+1`
-/

namespace A036550.P15596617399053431656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A263622 n + 1

end

end A036550.P15596617399053431656

namespace A036550

/-- `2*A263622(n)+1` -/
def P15596617399053431656.Spec : Prop :=
  ∀ n, P15596617399053431656.a n = A036550 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15596617399053431656.correct : P15596617399053431656.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036550, Nat.add_sub_cancel, A036550.P15596617399053431656.a, A036550.P9426244778330507470.a, A263622, A263622.P12815839182015661891.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -5, 9, -5] [1, -8, 24, -34, 23, -6] [1] [1, -8, 24, -34, 23, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A036550

/-! ## A036550.P7823509511809490220

`A134063(n+1)+n`
-/

namespace A036550.P7823509511809490220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134063 (n + 1) + (n : ℤ)

end

end A036550.P7823509511809490220

namespace A036550

/-- `A134063(n+1)+n` -/
def P7823509511809490220.Spec : Prop :=
  ∀ n, P7823509511809490220.a n = A036550 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7823509511809490220.correct : P7823509511809490220.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036550, Nat.add_sub_cancel, A036550.P7823509511809490220.a, A036550.P9426244778330507470.a, A134063, A134063.P4682340820159510411.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -5, 9, -5] [1, -8, 24, -34, 23, -6] [1] [1, -8, 24, -34, 23, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A036550

/-! ## A036550.P17204696861283988699

`A000392(n+2)+1+n`
-/

namespace A036550.P17204696861283988699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 (n + 2) + 1 + (n : ℤ)

end

end A036550.P17204696861283988699

namespace A036550

/-- `A000392(n+2)+1+n` -/
def P17204696861283988699.Spec : Prop :=
  ∀ n, P17204696861283988699.a n = A036550 n

end A036550

/-! ## A036550.P5689817310777097094

`∑{#}[n, C(n, #)*A369491(#)]`
-/

namespace A036550.P5689817310777097094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A369491 k

end

end A036550.P5689817310777097094

namespace A036550

/-- `∑{#}[n, C(n, #)*A369491(#)]` -/
def P5689817310777097094.Spec : Prop :=
  ∀ n, P5689817310777097094.a n = A036550 n

end A036550

/-! ## A036550.P10246385790642506922

`A293561(n+1)+∑[n+1]`
-/

namespace A036550.P10246385790642506922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293561 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A036550.P10246385790642506922

namespace A036550

/-- `A293561(n+1)+∑[n+1]` -/
def P10246385790642506922.Spec : Prop :=
  ∀ n, P10246385790642506922.a n = A036550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10246385790642506922.correct : P10246385790642506922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036550] [A036550.P10246385790642506922.f1, A036550.P10246385790642506922.a, A036550.P9426244778330507470.a] [A293561, A293561.P15892736759285641834.a]

end A036550

/-! ## A036550.P11122512836336142015

`∑[A304973(Δ[n²])]+n+1`
-/

namespace A036550.P11122512836336142015
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304973 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A036550.P11122512836336142015

namespace A036550

/-- `∑[A304973(Δ[n²])]+n+1` -/
def P11122512836336142015.Spec : Prop :=
  ∀ n, P11122512836336142015.a n = A036550 n

end A036550

/-! ## A036550.P14415211047962402350

`A056509(2*n+3)+n+1`
-/

namespace A036550.P14415211047962402350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056509 (2 * n + 3) + (n + 1 : ℤ)

end

end A036550.P14415211047962402350

namespace A036550

/-- `A056509(2*n+3)+n+1` -/
def P14415211047962402350.Spec : Prop :=
  ∀ n, P14415211047962402350.a n = A036550 n

end A036550

/-! ## A036550.P3354928591452058994

`A233656(n+1)-2^(n+1)`
-/

namespace A036550.P3354928591452058994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233656 (n + 1) - (2 ^ (n + 1) : ℤ)

end

end A036550.P3354928591452058994

namespace A036550

/-- `A233656(n+1)-2^(n+1)` -/
def P3354928591452058994.Spec : Prop :=
  ∀ n, P3354928591452058994.a n = A036550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3354928591452058994.correct : P3354928591452058994.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036550] [A036550.P3354928591452058994.a, A036550.P9426244778330507470.a] [A233656, A233656.P9766195256551268886.a]

end A036550

/-! ## A036550.P6475467767718456070

`A109613(n)+A092438(n)`
-/

namespace A036550.P6475467767718456070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 n + A092438 n

end

end A036550.P6475467767718456070

namespace A036550

/-- `A109613(n)+A092438(n)` -/
def P6475467767718456070.Spec : Prop :=
  ∀ n, P6475467767718456070.a n = A036550 n

end A036550

/-! ## A036550.P17245440457440161109

`A001489(n)+∑[A240506(n)]`
-/

namespace A036550.P17245440457440161109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240506 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036550.P17245440457440161109

namespace A036550

/-- `A001489(n)+∑[A240506(n)]` -/
def P17245440457440161109.Spec : Prop :=
  ∀ n, P17245440457440161109.a n = A036550 n

end A036550

/-!
# A036551: a(n) = 2^(n-1)*(3^n-1) + 1.

The programs for A036551, the canonical program `A036551.P16636008447867567606` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036551 has offset 0).

The definition of A036551 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A036551.anchor (n : ℕ) : (A036551 n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((3 ^ n : ℤ) - 1 : ℚ) + 1` in `Proof.A036.A036551`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A036551.P3613739220758024269

`ogf((1-6x+10x^2)/(1-9x+20x^2-12x^3))`
-/

namespace A036551.P3613739220758024269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 10] [1, -9, 20, -12] n

end

end A036551.P3613739220758024269

namespace A036551

/-- `ogf((1-6x+10x^2)/(1-9x+20x^2-12x^3))` -/
def P3613739220758024269.Spec : Prop :=
  ∀ n, P3613739220758024269.a n = A036551 n

end A036551

/-! ## A036551.P16636008447867567606

`2^(n-1)*(3^n-1)+1`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036551

/-- `2^(n-1)*(3^n-1)+1` -/
def P16636008447867567606.Spec : Prop :=
  ∀ n, P16636008447867567606.a n = (A036551 n : ℚ)

end A036551

/-! ## A036551.P16739619202389976084

`9*a(n-1)-20*a(n-2)+12*a(n-3)` with `a(0)=1, a(1)=3, a(2)=17`
-/

namespace A036551.P16739619202389976084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 17] fun n a =>
  9 * a (n - 1) - 20 * a (n - 2) + 12 * a (n - 3)

end

end A036551.P16739619202389976084

namespace A036551

/-- `9*a(n-1)-20*a(n-2)+12*a(n-3)` -/
def P16739619202389976084.Spec : Prop :=
  ∀ n, P16739619202389976084.a n = A036551 n

end A036551

/-! ## A036551.P16507257074470120426

`(2+xor(2^n, 6^n))/2`
-/

namespace A036551.P16507257074470120426
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 + Nat.xor (2 ^ n) (6 ^ n) : ℚ) / 2

end

end A036551.P16507257074470120426

namespace A036551

/-- `(2+xor(2^n, 6^n))/2` -/
def P16507257074470120426.Spec : Prop :=
  ∀ n, P16507257074470120426.a n = (A036551 n : ℚ)

end A036551

/-! ## A036551.P17614228502379568952

`or(1, -((2^n-6^n)/2))`
-/

namespace A036551.P17614228502379568952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (SequenceMachineLib.roundAway (-(((2 ^ n : ℤ) - (6 ^ n : ℤ) : ℚ) / 2)))

end

end A036551.P17614228502379568952

namespace A036551

/-- `or(1, -((2^n-6^n)/2))` -/
def P17614228502379568952.Spec : Prop :=
  ∀ n, P17614228502379568952.a n = A036551 n

end A036551

/-! ## A036551.P16059656016165513078

`floor(∑[lcm(2, 3^n)/2]/2^-n-(6^n-1))`
-/

namespace A036551.P16059656016165513078
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (3 ^ n) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(∑ j ∈ Finset.range (n + 1), f1 j) / (2 : ℚ) ^ (-(n : ℤ) : ℤ) - ((6 ^ n : ℤ) - 1 : ℚ)⌋

end

end A036551.P16059656016165513078

namespace A036551

/-- `floor(∑[lcm(2, 3^n)/2]/2^-n-(6^n-1))` -/
def P16059656016165513078.Spec : Prop :=
  ∀ n, P16059656016165513078.a n = A036551 n

end A036551

/-! ## A036551.P6252341833199804440

`ceil(A155597(n)/2)`
-/

namespace A036551.P6252341833199804440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A155597 n : ℚ) / 2⌉

end

end A036551.P6252341833199804440

namespace A036551

/-- `ceil(A155597(n)/2)` -/
def P6252341833199804440.Spec : Prop :=
  ∀ n, P6252341833199804440.a n = A036551 n

end A036551

/-! ## A036551.P7661793081195931661

`(6^n-A000918(n))/2`
-/

namespace A036551.P7661793081195931661
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 ^ n : ℤ) - A000918 n : ℚ) / 2

end

end A036551.P7661793081195931661

namespace A036551

/-- `(6^n-A000918(n))/2` -/
def P7661793081195931661.Spec : Prop :=
  ∀ n, P7661793081195931661.a n = (A036551 n : ℚ)

end A036551

/-! ## A036551.P5885781979135123765

`abs(A000225(n)-A081335(n))`
-/

namespace A036551.P5885781979135123765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000225 n - A081335 n|

end

end A036551.P5885781979135123765

namespace A036551

/-- `abs(A000225(n)-A081335(n))` -/
def P5885781979135123765.Spec : Prop :=
  ∀ n, P5885781979135123765.a n = A036551 n

end A036551

/-! ## A036551.P5275950066125592798

`∑[A011782(n)*A060816(n)]`
-/

namespace A036551.P5275950066125592798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n * A060816 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036551.P5275950066125592798

namespace A036551

/-- `∑[A011782(n)*A060816(n)]` -/
def P5275950066125592798.Spec : Prop :=
  ∀ n, P5275950066125592798.a n = A036551 n

end A036551

/-! ## A036551.P16695444905998248053

`(A062394(n)-A000225(n))/2`
-/

namespace A036551.P16695444905998248053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062394 n - A000225 n : ℚ) / 2

end

end A036551.P16695444905998248053

namespace A036551

/-- `(A062394(n)-A000225(n))/2` -/
def P16695444905998248053.Spec : Prop :=
  ∀ n, P16695444905998248053.a n = (A036551 n : ℚ)

end A036551

/-!
# A036552: List of pairs (m,2m) where m is the least unused positive number.

The programs for A036552, the canonical program `A036552.P623197460422643114` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036552 has offset 1).

The definition of A036552 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6667 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A036552.P623197460422643114

`fo[A065037(n+1)-1]+1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A036552

/-- `fo[A065037(n+1)-1]+1` -/
def P623197460422643114.Spec : Prop :=
  ∀ n, (P623197460422643114.a n : ℤ) = A036552 (n + 1)

theorem P623197460422643114.correct : P623197460422643114.Spec := by
  intro n
  simp only [A036552, Nat.add_sub_cancel]

end A036552

/-! ## A036552.P10054231961655235621

`A026741(A161674(n+1))+1`
-/

namespace A036552.P10054231961655235621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A161674 (n + 1)).toNat + 1

end

end A036552.P10054231961655235621

namespace A036552

/-- `A026741(A161674(n+1))+1` -/
def P10054231961655235621.Spec : Prop :=
  ∀ n, P10054231961655235621.a n = A036552 (n + 1)

end A036552

/-! ## A036552.P11490171440940143550

`A003602(eq[0, xor(n, n+2)%3])`
-/

namespace A036552.P11490171440940143550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 2) % 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A036552.P11490171440940143550

namespace A036552

/-- `A003602(eq[0, xor(n, n+2)%3])` -/
def P11490171440940143550.Spec : Prop :=
  ∀ n, P11490171440940143550.a n = A036552 (n + 1)

end A036552

/-! ## A036552.P5814059610817528321

`A065261(A344346(1+n))`
-/

namespace A036552.P5814059610817528321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065261 (A344346 (1 + n)).toNat

end

end A036552.P5814059610817528321

namespace A036552

/-- `A065261(A344346(1+n))` -/
def P5814059610817528321.Spec : Prop :=
  ∀ n, P5814059610817528321.a n = A036552 (n + 1)

end A036552

/-! ## A036552.P55815875182122792

`A178804(A081706(n+1)+1)`
-/

namespace A036552.P55815875182122792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178804 (A081706 (n + 1) + 1).toNat

end

end A036552.P55815875182122792

namespace A036552

/-- `A178804(A081706(n+1)+1)` -/
def P55815875182122792.Spec : Prop :=
  ∀ n, P55815875182122792.a n = A036552 (n + 1)

end A036552

/-!
# A036553: a(n) = phi(prime(n)) - prime(phi(n)).

The programs for A036553, the canonical program `A036553.P13963425937550179717` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036553 has offset 1).

The definition of A036553 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000010(A000040(n+1))-A000040(A000010(n+1))` (program `A036553.P13963425937550179717`, by `A036553.P13963425937550179717.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A036553.P13963425937550179717

`A000010(A000040(n+1))-A000040(A000010(n+1))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A036553

/-- `A000010(A000040(n+1))-A000040(A000010(n+1))` -/
def P13963425937550179717.Spec : Prop :=
  ∀ n, P13963425937550179717.a n = A036553 (n + 1)

theorem P13963425937550179717.correct : P13963425937550179717.Spec := by
  intro n
  simp only [A036553, Nat.add_sub_cancel]

end A036553

/-! ## A036553.P3019874476991920272

`A006093(n+1)-A048848(n+1)`
-/

namespace A036553.P3019874476991920272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - A048848 (n + 1)

end

end A036553.P3019874476991920272

namespace A036553

/-- `A006093(n+1)-A048848(n+1)` -/
def P3019874476991920272.Spec : Prop :=
  ∀ n, P3019874476991920272.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P7290722087768731316

`A037168(n+1)-A048849(n+1)`
-/

namespace A036553.P7290722087768731316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037168 (n + 1) - A048849 (n + 1)

end

end A036553.P7290722087768731316

namespace A036553

/-- `A037168(n+1)-A048849(n+1)` -/
def P7290722087768731316.Spec : Prop :=
  ∀ n, P7290722087768731316.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P12589788203406719687

`Δ[A007504(n)]-(A048848(n+1)+1)`
-/

namespace A036553.P12589788203406719687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A048848 (n + 1) + 1)

end

end A036553.P12589788203406719687

namespace A036553

/-- `Δ[A007504(n)]-(A048848(n+1)+1)` -/
def P12589788203406719687.Spec : Prop :=
  ∀ n, P12589788203406719687.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P17612608911508715466

`A000040(n+1)-(A048848(n+1)+1)`
-/

namespace A036553.P17612608911508715466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - (A048848 (n + 1) + 1)

end

end A036553.P17612608911508715466

namespace A036553

/-- `A000040(n+1)-(A048848(n+1)+1)` -/
def P17612608911508715466.Spec : Prop :=
  ∀ n, P17612608911508715466.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P5243284648868068460

`2*A006093(n+1)-A048849(n+1)`
-/

namespace A036553.P5243284648868068460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006093 (n + 1) - A048849 (n + 1)

end

end A036553.P5243284648868068460

namespace A036553

/-- `2*A006093(n+1)-A048849(n+1)` -/
def P5243284648868068460.Spec : Prop :=
  ∀ n, P5243284648868068460.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P7460848546194013123

`A048849(n+1)-2*A048848(n+1)`
-/

namespace A036553.P7460848546194013123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048849 (n + 1) - 2 * A048848 (n + 1)

end

end A036553.P7460848546194013123

namespace A036553

/-- `A048849(n+1)-2*A048848(n+1)` -/
def P7460848546194013123.Spec : Prop :=
  ∀ n, P7460848546194013123.a n = A036553 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7460848546194013123.correct : P7460848546194013123.Spec := by
  intro n
  simp only [A036553, Nat.add_sub_cancel, A036553.P7460848546194013123.a, A036553.P13963425937550179717.a, A000010, A000010.P4673923239450215316.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A048848, A048848.P6937858258724486244.a, A048849, A048849.P7161606125274033491.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036553

/-! ## A036553.P11962901007563156616

`A006093(n+1)-A000040((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])`
-/

namespace A036553.P11962901007563156616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - A000040 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))).toNat

end

end A036553.P11962901007563156616

namespace A036553

/-- `A006093(n+1)-A000040((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])` -/
def P11962901007563156616.Spec : Prop :=
  ∀ n, P11962901007563156616.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P5867356736209237482

`A000040(n+1)-(A000040((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])+1)`
-/

namespace A036553.P5867356736209237482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - (A000040 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))).toNat + 1)

end

end A036553.P5867356736209237482

namespace A036553

/-- `A000040(n+1)-(A000040((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])+1)` -/
def P5867356736209237482.Spec : Prop :=
  ∀ n, P5867356736209237482.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P1266809838963457743

`A006093(n+1)-A000040(Δ[A002088(n)])`
-/

namespace A036553.P1266809838963457743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - A000040 (f1 (n + 1) - f1 n).toNat

end

end A036553.P1266809838963457743

namespace A036553

/-- `A006093(n+1)-A000040(Δ[A002088(n)])` -/
def P1266809838963457743.Spec : Prop :=
  ∀ n, P1266809838963457743.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P3258847217147916921

`A006093(n+1)-A000040(Δ[A005728(n)])`
-/

namespace A036553.P3258847217147916921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - A000040 (f1 (n + 1) - f1 n).toNat

end

end A036553.P3258847217147916921

namespace A036553

/-- `A006093(n+1)-A000040(Δ[A005728(n)])` -/
def P3258847217147916921.Spec : Prop :=
  ∀ n, P3258847217147916921.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P1127106160265613216

`A006093(n+1)-A000040(A000010(n+1))`
-/

namespace A036553.P1127106160265613216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - A000040 (A000010 (n + 1)).toNat

end

end A036553.P1127106160265613216

namespace A036553

/-- `A006093(n+1)-A000040(A000010(n+1))` -/
def P1127106160265613216.Spec : Prop :=
  ∀ n, P1127106160265613216.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P7933735104158869494

`A000040(n+1)-A008864(A000010(n+1))`
-/

namespace A036553.P7933735104158869494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A008864 (A000010 (n + 1)).toNat

end

end A036553.P7933735104158869494

namespace A036553

/-- `A000040(n+1)-A008864(A000010(n+1))` -/
def P7933735104158869494.Spec : Prop :=
  ∀ n, P7933735104158869494.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P2916579720606456443

`A008864(n+1)-(A008864(A000010(n+1))+1)`
-/

namespace A036553.P2916579720606456443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) - (A008864 (A000010 (n + 1)).toNat + 1)

end

end A036553.P2916579720606456443

namespace A036553

/-- `A008864(n+1)-(A008864(A000010(n+1))+1)` -/
def P2916579720606456443.Spec : Prop :=
  ∀ n, P2916579720606456443.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P15331269426005866537

`A040976(n+1)-(A040976(A000010(n+1))+1)`
-/

namespace A036553.P15331269426005866537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) - (A040976 (A000010 (n + 1)).toNat + 1)

end

end A036553.P15331269426005866537

namespace A036553

/-- `A040976(n+1)-(A040976(A000010(n+1))+1)` -/
def P15331269426005866537.Spec : Prop :=
  ∀ n, P15331269426005866537.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P9651947900782071794

`A052147(n+1)-(A052147(A000010(n+1))+1)`
-/

namespace A036553.P9651947900782071794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052147 (n + 1) - (A052147 (A000010 (n + 1)).toNat + 1)

end

end A036553.P9651947900782071794

namespace A036553

/-- `A052147(n+1)-(A052147(A000010(n+1))+1)` -/
def P9651947900782071794.Spec : Prop :=
  ∀ n, P9651947900782071794.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P2632407792417046958

`A006093(n+1)-A000040(A109606(n+1)+1)`
-/

namespace A036553.P2632407792417046958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - A000040 (A109606 (n + 1) + 1).toNat

end

end A036553.P2632407792417046958

namespace A036553

/-- `A006093(n+1)-A000040(A109606(n+1)+1)` -/
def P2632407792417046958.Spec : Prop :=
  ∀ n, P2632407792417046958.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P1473382380554332255

`A000040(n+1)-A008864(A109606(n+1)+1)`
-/

namespace A036553.P1473382380554332255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A008864 (A109606 (n + 1) + 1).toNat

end

end A036553.P1473382380554332255

namespace A036553

/-- `A000040(n+1)-A008864(A109606(n+1)+1)` -/
def P1473382380554332255.Spec : Prop :=
  ∀ n, P1473382380554332255.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P12383705180440452761

`A086801(n+1)-(A086801(A000010(n+1))+1)`
-/

namespace A036553.P12383705180440452761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (n + 1) - (A086801 (A000010 (n + 1)).toNat + 1)

end

end A036553.P12383705180440452761

namespace A036553

/-- `A086801(n+1)-(A086801(A000010(n+1))+1)` -/
def P12383705180440452761.Spec : Prop :=
  ∀ n, P12383705180440452761.a n = A036553 (n + 1)

end A036553

/-! ## A036553.P3565937446772854559

`A113935(n+1)-(A113935(A000010(n+1))+1)`
-/

namespace A036553.P3565937446772854559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113935 (n + 1) - (A113935 (A000010 (n + 1)).toNat + 1)

end

end A036553.P3565937446772854559

namespace A036553

/-- `A113935(n+1)-(A113935(A000010(n+1))+1)` -/
def P3565937446772854559.Spec : Prop :=
  ∀ n, P3565937446772854559.a n = A036553 (n + 1)

end A036553

/-!
# A036554: Numbers whose binary representation ends in an odd number of zeros.

The programs for A036554, the canonical program `A036554.P8175060370953883075` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036554 has offset 1).

The definition of A036554 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A072939, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A036554.P15491741348622103100

`A079523(n+1)+1`
-/

namespace A036554.P15491741348622103100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079523 (n + 1) + 1

end

end A036554.P15491741348622103100

namespace A036554

/-- `A079523(n+1)+1` -/
def P15491741348622103100.Spec : Prop :=
  ∀ n, P15491741348622103100.a n = A036554 (n + 1)

end A036554

/-! ## A036554.P8175060370953883075

`A072939(n+1)-1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A036554

/-- `A072939(n+1)-1` -/
def P8175060370953883075.Spec : Prop :=
  ∀ n, P8175060370953883075.a n = A036554 (n + 1)

theorem P8175060370953883075.correct : P8175060370953883075.Spec := by
  intro n
  simp only [A036554, Nat.add_sub_cancel]

end A036554

/-! ## A036554.P11498828769821652837

`2*A003159(n+1)`
-/

namespace A036554.P11498828769821652837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003159 (n + 1)

end

end A036554.P11498828769821652837

namespace A036554

/-- `2*A003159(n+1)` -/
def P11498828769821652837.Spec : Prop :=
  ∀ n, P11498828769821652837.a n = A036554 (n + 1)

end A036554

/-! ## A036554.P16647930106463104151

`A003158(n+1)-n`
-/

namespace A036554.P16647930106463104151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003158 (n + 1) - (n : ℤ)

end

end A036554.P16647930106463104151

namespace A036554

/-- `A003158(n+1)-n` -/
def P16647930106463104151.Spec : Prop :=
  ∀ n, P16647930106463104151.a n = A036554 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16647930106463104151.correct : P16647930106463104151.Spec := by
  intro n
  simp only [A036554, Nat.add_sub_cancel, A036554.P16647930106463104151.a, A036554.P8175060370953883075.a, A003158, A003158.P15521823830310252341.a, A072939, A072939.P3298129372781019083.f1, A072939.P3298129372781019083.f2, A072939.P3298129372781019083.a, A003157, A003157.P4569272790691930079.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036554

/-! ## A036554.P2525460599629182756

`A003156(n+1)+n+1`
-/

namespace A036554.P2525460599629182756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003156 (n + 1) + (n + 1 : ℤ)

end

end A036554.P2525460599629182756

namespace A036554

/-- `A003156(n+1)+n+1` -/
def P2525460599629182756.Spec : Prop :=
  ∀ n, P2525460599629182756.a n = A036554 (n + 1)

end A036554

/-! ## A036554.P2663407875809315387

`A003157(n+1)-(n+1)`
-/

namespace A036554.P2663407875809315387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003157 (n + 1) - (n + 1 : ℤ)

end

end A036554.P2663407875809315387

namespace A036554

/-- `A003157(n+1)-(n+1)` -/
def P2663407875809315387.Spec : Prop :=
  ∀ n, P2663407875809315387.a n = A036554 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2663407875809315387.correct : P2663407875809315387.Spec := by
  intro n
  simp only [A036554, Nat.add_sub_cancel, A036554.P2663407875809315387.a, A036554.P8175060370953883075.a, A003157, A003157.P4569272790691930079.a, A072939, A072939.P3298129372781019083.f1, A072939.P3298129372781019083.f2, A072939.P3298129372781019083.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036554

/-! ## A036554.P8942476526864403873

`comp[n*and(n, -n)]`
-/

namespace A036554.P8942476526864403873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.land (n : ℤ) (-(n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A036554.P8942476526864403873

namespace A036554

/-- `comp[n*and(n, -n)]` -/
def P8942476526864403873.Spec : Prop :=
  ∀ n, (P8942476526864403873.a n : ℤ) = A036554 (n + 1)

end A036554

/-! ## A036554.P16969175028683721629

`eq[2, and(n, -n)%3]`
-/

namespace A036554.P16969175028683721629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land (n : ℤ) (-(n : ℤ))) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A036554.P16969175028683721629

namespace A036554

/-- `eq[2, and(n, -n)%3]` -/
def P16969175028683721629.Spec : Prop :=
  ∀ n, (P16969175028683721629.a n : ℤ) = A036554 (n + 1)

end A036554

/-! ## A036554.P11353448294348384822

`eq[0, xor(n, n-1)%3]`
-/

namespace A036554.P11353448294348384822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.xor (n : ℤ) ((n : ℤ) - 1)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A036554.P11353448294348384822

namespace A036554

/-- `eq[0, xor(n, n-1)%3]` -/
def P11353448294348384822.Spec : Prop :=
  ∀ n, (P11353448294348384822.a n : ℤ) = A036554 (n + 1)

end A036554

/-! ## A036554.P18335598576196289633

`comp[or(n, val(n+2, 2))]+2`
-/

namespace A036554.P18335598576196289633
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (SequenceMachineLib.valuation (n + 2) 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 2

end

end A036554.P18335598576196289633

namespace A036554

/-- `comp[or(n, val(n+2, 2))]+2` -/
def P18335598576196289633.Spec : Prop :=
  ∀ n, (P18335598576196289633.a n : ℤ) = A036554 (n + 1)

end A036554

/-! ## A036554.P11935503864122935009

`lt[0, val(n+1, 2)%2]+1`
-/

namespace A036554.P11935503864122935009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2 % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A036554.P11935503864122935009

namespace A036554

/-- `lt[0, val(n+1, 2)%2]+1` -/
def P11935503864122935009.Spec : Prop :=
  ∀ n, (P11935503864122935009.a n : ℤ) = A036554 (n + 1)

end A036554

/-! ## A036554.P14169978104695683683

`lt[gcd(2, val(n+1, 2)), 2]+1`
-/

namespace A036554.P14169978104695683683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (SequenceMachineLib.valuation (n + 1) 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A036554.P14169978104695683683

namespace A036554

/-- `lt[gcd(2, val(n+1, 2)), 2]+1` -/
def P14169978104695683683.Spec : Prop :=
  ∀ n, (P14169978104695683683.a n : ℤ) = A036554 (n + 1)

end A036554

/-! ## A036554.P6104965558941678781

`∑[2*runs[or(n, n+1)%3]]`
-/

namespace A036554.P6104965558941678781
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 1) % 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036554.P6104965558941678781

namespace A036554

/-- `∑[2*runs[or(n, n+1)%3]]` -/
def P6104965558941678781.Spec : Prop :=
  ∀ n, (P6104965558941678781.a n : ℤ) = A036554 (n + 1)

end A036554

/-! ## A036554.P1912271380092533102

`comp[val(2-xor(n, -n), 6)+n]`
-/

namespace A036554.P1912271380092533102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (2 - Int.xor (n : ℤ) (-(n : ℤ))).toNat 6 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A036554.P1912271380092533102

namespace A036554

/-- `comp[val(2-xor(n, -n), 6)+n]` -/
def P1912271380092533102.Spec : Prop :=
  ∀ n, (P1912271380092533102.a n : ℤ) = A036554 (n + 1)

end A036554

/-! ## A036554.P1232666698805695542

`eq[1, and(val(n, 2), a(n-1)!)]` with `a(0)=0`
-/

namespace A036554.P1232666698805695542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  Nat.land (SequenceMachineLib.valuation n 2) (Nat.factorial (f2 (n - 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A036554.P1232666698805695542

namespace A036554

/-- `eq[1, and(val(n, 2), a(n-1)!)]` -/
def P1232666698805695542.Spec : Prop :=
  ∀ n, (P1232666698805695542.a n : ℤ) = A036554 (n + 1)

end A036554

/-! ## A036554.P3033906073246566463

`A162648(n+1)+2`
-/

namespace A036554.P3033906073246566463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162648 (n + 1) + 2

end

end A036554.P3033906073246566463

namespace A036554

/-- `A162648(n+1)+2` -/
def P3033906073246566463.Spec : Prop :=
  ∀ n, P3033906073246566463.a n = A036554 (n + 1)

end A036554

/-! ## A036554.P344302380413761294

`A108269(n+1)/2`
-/

namespace A036554.P344302380413761294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108269 (n + 1) : ℚ) / 2

end

end A036554.P344302380413761294

namespace A036554

/-- `A108269(n+1)/2` -/
def P344302380413761294.Spec : Prop :=
  ∀ n, P344302380413761294.a n = (A036554 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P344302380413761294.correct : P344302380413761294.Spec := by
  intro n
  simp only [A036554, Nat.add_sub_cancel, A036554.P344302380413761294.a, A036554.P8175060370953883075.a, A072939, A072939.P3298129372781019083.f1, A072939.P3298129372781019083.f2, A072939.P3298129372781019083.a, A108269, A108269.P11596501751048516182.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036554

/-! ## A036554.P159261569500244239

`∑[2*runs[A010060(n)]]`
-/

namespace A036554.P159261569500244239
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036554.P159261569500244239

namespace A036554

/-- `∑[2*runs[A010060(n)]]` -/
def P159261569500244239.Spec : Prop :=
  ∀ n, (P159261569500244239.a n : ℤ) = A036554 (n + 1)

end A036554

/-!
# A036555: Hamming weight of 3n: number of 1's in binary expansion of 3n.

The programs for A036555, the canonical program `A036555.P297954735964110707` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036555 has offset 0).

The definition of A036555 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036555.P297954735964110707

`A000120(3*n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A036555

/-- `A000120(3*n)` -/
def P297954735964110707.Spec : Prop :=
  ∀ n, P297954735964110707.a n = A036555 n

theorem P297954735964110707.correct : P297954735964110707.Spec := by
  intro n
  simp only [A036555]

end A036555

/-! ## A036555.P17784984704800451539

`log2(A134660(n))`
-/

namespace A036555.P17784984704800451539
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A134660 n : ℝ)

end

end A036555.P17784984704800451539

namespace A036555

/-- `log2(A134660(n))` -/
def P17784984704800451539.Spec : Prop :=
  ∀ n, P17784984704800451539.a n = (A036555 n : ℝ)

end A036555

/-! ## A036555.P119442907658831593

`∑{digits}[A190944(n), #]`
-/

namespace A036555.P119442907658831593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190944 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A036555.P119442907658831593

namespace A036555

/-- `∑{digits}[A190944(n), #]` -/
def P119442907658831593.Spec : Prop :=
  ∀ n, (P119442907658831593.a n : ℤ) = A036555 n

end A036555

/-! ## A036555.P10383214635584032654

`log2(A001316(3*n))`
-/

namespace A036555.P10383214635584032654
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A001316 (3 * n) : ℝ)

end

end A036555.P10383214635584032654

namespace A036555

/-- `log2(A001316(3*n))` -/
def P10383214635584032654.Spec : Prop :=
  ∀ n, P10383214635584032654.a n = (A036555 n : ℝ)

end A036555

/-! ## A036555.P9976746027563483838

`val(A001316(A008585(n)), 2)`
-/

namespace A036555.P9976746027563483838
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A001316 (A008585 n).toNat).toNat 2

end

end A036555.P9976746027563483838

namespace A036555

/-- `val(A001316(A008585(n)), 2)` -/
def P9976746027563483838.Spec : Prop :=
  ∀ n, (P9976746027563483838.a n : ℤ) = A036555 n

end A036555

/-! ## A036555.P8668970425314516562

`A334913(n)+A000120(n)`
-/

namespace A036555.P8668970425314516562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334913 n + A000120 n

end

end A036555.P8668970425314516562

namespace A036555

/-- `A334913(n)+A000120(n)` -/
def P8668970425314516562.Spec : Prop :=
  ∀ n, P8668970425314516562.a n = A036555 n

end A036555

/-! ## A036555.P2165345907870265327

`A371093(n)+A240883(n)`
-/

namespace A036555.P2165345907870265327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371093 n + A240883 n

end

end A036555.P2165345907870265327

namespace A036555

/-- `A371093(n)+A240883(n)` -/
def P2165345907870265327.Spec : Prop :=
  ∀ n, P2165345907870265327.a n = A036555 n

end A036555

/-! ## A036555.P7569840346074864591

`A324467(n)-A324466(n)`
-/

namespace A036555.P7569840346074864591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324467 n - A324466 n

end

end A036555.P7569840346074864591

namespace A036555

/-- `A324467(n)-A324466(n)` -/
def P7569840346074864591.Spec : Prop :=
  ∀ n, P7569840346074864591.a n = A036555 n

/-- Found by the tactic `unfold_references`. -/
theorem P7569840346074864591.correct : P7569840346074864591.Spec := by
  intro n
  simp only [A036555, Nat.add_sub_cancel, A036555.P7569840346074864591.a, A036555.P297954735964110707.a, A000120, A000120.P2816527436160941581.a, A324466, A324466.P7130179005898352832.a, A324467, A324467.P5582211504245019994.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036555

/-! ## A036555.P5218449124373338336

`A001222(A001316(2*n+n))`
-/

namespace A036555.P5218449124373338336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A001316 (2 * n + n)).toNat

end

end A036555.P5218449124373338336

namespace A036555

/-- `A001222(A001316(2*n+n))` -/
def P5218449124373338336.Spec : Prop :=
  ∀ n, P5218449124373338336.a n = A036555 n

end A036555

/-! ## A036555.P11883869366073961172

`3*n-A005187(A032766(n))`
-/

namespace A036555.P11883869366073961172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - A005187 (A032766 n).toNat

end

end A036555.P11883869366073961172

namespace A036555

/-- `3*n-A005187(A032766(n))` -/
def P11883869366073961172.Spec : Prop :=
  ∀ n, P11883869366073961172.a n = A036555 n

end A036555

/-! ## A036555.P14165457054699156464

`A001222(A268444(3*n))`
-/

namespace A036555.P14165457054699156464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A268444 (3 * n)).toNat

end

end A036555.P14165457054699156464

namespace A036555

/-- `A001222(A268444(3*n))` -/
def P14165457054699156464.Spec : Prop :=
  ∀ n, P14165457054699156464.a n = A036555 n

end A036555

/-! ## A036555.P7142753279482479173

`∑{e}[A134660(A134660(n)-1), #]`
-/

namespace A036555.P7142753279482479173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134660 (A134660 n - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A036555.P7142753279482479173

namespace A036555

/-- `∑{e}[A134660(A134660(n)-1), #]` -/
def P7142753279482479173.Spec : Prop :=
  ∀ n, (P7142753279482479173.a n : ℤ) = A036555 n

end A036555

/-! ## A036555.P10575354289187806996

`A240883(2*n)`
-/

namespace A036555.P10575354289187806996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240883 (2 * n)

end

end A036555.P10575354289187806996

namespace A036555

/-- `A240883(2*n)` -/
def P10575354289187806996.Spec : Prop :=
  ∀ n, P10575354289187806996.a n = A036555 n

end A036555

/-! ## A036555.P12725194609052096788

`A046818(2*n)-1`
-/

namespace A036555.P12725194609052096788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046818 (2 * n) - 1

end

end A036555.P12725194609052096788

namespace A036555

/-- `A046818(2*n)-1` -/
def P12725194609052096788.Spec : Prop :=
  ∀ n, P12725194609052096788.a n = A036555 n

end A036555

/-! ## A036555.P8184020460003962179

`val(A134660(2*n), 2)`
-/

namespace A036555.P8184020460003962179
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A134660 (2 * n)).toNat 2

end

end A036555.P8184020460003962179

namespace A036555

/-- `val(A134660(2*n), 2)` -/
def P8184020460003962179.Spec : Prop :=
  ∀ n, (P8184020460003962179.a n : ℤ) = A036555 n

end A036555

/-! ## A036555.P10342694457465868529

`A001222(A134660(2*n))`
-/

namespace A036555.P10342694457465868529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A134660 (2 * n)).toNat

end

end A036555.P10342694457465868529

namespace A036555

/-- `A001222(A134660(2*n))` -/
def P10342694457465868529.Spec : Prop :=
  ∀ n, P10342694457465868529.a n = A036555 n

end A036555

/-! ## A036555.P12075790898785889785

`log2(A351864(2*n))`
-/

namespace A036555.P12075790898785889785
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A351864 (2 * n) : ℝ)

end

end A036555.P12075790898785889785

namespace A036555

/-- `log2(A351864(2*n))` -/
def P12075790898785889785.Spec : Prop :=
  ∀ n, P12075790898785889785.a n = (A036555 n : ℝ)

end A036555

/-! ## A036555.P1973287284702281375

`A324467(3*n)/3`
-/

namespace A036555.P1973287284702281375
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324467 (3 * n) : ℚ) / 3

end

end A036555.P1973287284702281375

namespace A036555

/-- `A324467(3*n)/3` -/
def P1973287284702281375.Spec : Prop :=
  ∀ n, P1973287284702281375.a n = (A036555 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1973287284702281375.correct : P1973287284702281375.Spec := by
  intro n
  simp only [A036555, Nat.add_sub_cancel, A036555.P1973287284702281375.a, A036555.P297954735964110707.a, A000120, A000120.P2816527436160941581.a, A324467, A324467.P5582211504245019994.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036555

/-! ## A036555.P16650851959963753207

`A002487(A038573(3*n))`
-/

namespace A036555.P16650851959963753207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A038573 (3 * n)).toNat

end

end A036555.P16650851959963753207

namespace A036555

/-- `A002487(A038573(3*n))` -/
def P16650851959963753207.Spec : Prop :=
  ∀ n, P16650851959963753207.a n = A036555 n

end A036555

/-! ## A036555.P5592029524136200779

`A005811(A006068(3*n))`
-/

namespace A036555.P5592029524136200779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A006068 (3 * n)).toNat

end

end A036555.P5592029524136200779

namespace A036555

/-- `A005811(A006068(3*n))` -/
def P5592029524136200779.Spec : Prop :=
  ∀ n, P5592029524136200779.a n = A036555 n

end A036555

/-! ## A036555.P3868356495571076588

`val(C(4*n, n), 2)`
-/

namespace A036555.P3868356495571076588
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.choose (4 * n) n) 2

end

end A036555.P3868356495571076588

namespace A036555

/-- `val(C(4*n, n), 2)` -/
def P3868356495571076588.Spec : Prop :=
  ∀ n, (P3868356495571076588.a n : ℤ) = A036555 n

end A036555

/-!
# A036556: Integers which when multiplied by 3 have an odd number of 1's in their binary expansion (cf. A000069).

The programs for A036556, the canonical program `A036556.P10612096107422092398` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036556 has offset 1).

The definition of A036556 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A180963, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A036556.P7063952891236398420

`A180963(n+1)/3`
-/

namespace A036556.P7063952891236398420
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180963 (n + 1) : ℚ) / 3

end

end A036556.P7063952891236398420

namespace A036556

/-- `A180963(n+1)/3` -/
def P7063952891236398420.Spec : Prop :=
  ∀ n, P7063952891236398420.a n = (A036556 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7063952891236398420.correct : P7063952891236398420.Spec := by
  intro n
  simp only [A036556, Nat.add_sub_cancel, A036556.P7063952891236398420.a, A036556.P10612096107422092398.f1, A036556.P10612096107422092398.f2, A036556.P10612096107422092398.a, A180963, A180963.P13220022959502926567.a, A293162, A293162.P16567619776842325743.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036556

/-! ## A036556.P10612096107422092398

`lt[0, A293162(n)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A036556

/-- `lt[0, A293162(n)]` -/
def P10612096107422092398.Spec : Prop :=
  ∀ n, (P10612096107422092398.a n : ℤ) = A036556 (n + 1)

theorem P10612096107422092398.correct : P10612096107422092398.Spec := by
  intro n
  simp only [A036556, Nat.add_sub_cancel]

end A036556

/-! ## A036556.P11539660351473074581

`eq[A293162(n), A293668(n)]`
-/

namespace A036556.P11539660351473074581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293162 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293668 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A036556.P11539660351473074581

namespace A036556

/-- `eq[A293162(n), A293668(n)]` -/
def P11539660351473074581.Spec : Prop :=
  ∀ n, (P11539660351473074581.a n : ℤ) = A036556 (n + 1)

end A036556

/-! ## A036556.P3445244835170768618

`eq[A010060(n), A295889(n)]`
-/

namespace A036556.P3445244835170768618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295889 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A036556.P3445244835170768618

namespace A036556

/-- `eq[A010060(n), A295889(n)]` -/
def P3445244835170768618.Spec : Prop :=
  ∀ n, (P3445244835170768618.a n : ℤ) = A036556 (n + 1)

end A036556

/-! ## A036556.P18373214918387152033

`filter[A337250(n+1), A293162(#)]`
-/

namespace A036556.P18373214918387152033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337250 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A293162 (f1 j).toNat = 1) n)

end

end A036556.P18373214918387152033

namespace A036556

/-- `filter[A337250(n+1), A293162(#)]` -/
def P18373214918387152033.Spec : Prop :=
  ∀ n, P18373214918387152033.a n = A036556 (n + 1)

end A036556

/-! ## A036556.P7427448338676048729

`filter[A004780(n+1), A293162(#)]`
-/

namespace A036556.P7427448338676048729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004780 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A293162 (f1 j).toNat = 1) n)

end

end A036556.P7427448338676048729

namespace A036556

/-- `filter[A004780(n+1), A293162(#)]` -/
def P7427448338676048729.Spec : Prop :=
  ∀ n, P7427448338676048729.a n = A036556 (n + 1)

end A036556

/-! ## A036556.P13893840421062814928

`eq[1, A293162(2*n)]`
-/

namespace A036556.P13893840421062814928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293162 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A036556.P13893840421062814928

namespace A036556

/-- `eq[1, A293162(2*n)]` -/
def P13893840421062814928.Spec : Prop :=
  ∀ n, (P13893840421062814928.a n : ℤ) = A036556 (n + 1)

end A036556

/-! ## A036556.P2182105531108911685

`eq[1, A254379(3*n)]/2`
-/

namespace A036556.P2182105531108911685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254379 (3 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A036556.P2182105531108911685

namespace A036556

/-- `eq[1, A254379(3*n)]/2` -/
def P2182105531108911685.Spec : Prop :=
  ∀ n, P2182105531108911685.a n = (A036556 (n + 1) : ℚ)

end A036556

/-! ## A036556.P8399058238146839324

`eq[1, A316828(3*n)]/2`
-/

namespace A036556.P8399058238146839324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316828 (3 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A036556.P8399058238146839324

namespace A036556

/-- `eq[1, A316828(3*n)]/2` -/
def P8399058238146839324.Spec : Prop :=
  ∀ n, P8399058238146839324.a n = (A036556 (n + 1) : ℚ)

end A036556

/-! ## A036556.P13772787984961390098

`lt[1, A180938(3*(n+1))]+1`
-/

namespace A036556.P13772787984961390098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180938 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A036556.P13772787984961390098

namespace A036556

/-- `lt[1, A180938(3*(n+1))]+1` -/
def P13772787984961390098.Spec : Prop :=
  ∀ n, (P13772787984961390098.a n : ℤ) = A036556 (n + 1)

end A036556

/-! ## A036556.P7993072690133971993

`filter[A275974(n+1), A293162(#)]`
-/

namespace A036556.P7993072690133971993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275974 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A293162 (f1 j).toNat = 1) n)

end

end A036556.P7993072690133971993

namespace A036556

/-- `filter[A275974(n+1), A293162(#)]` -/
def P7993072690133971993.Spec : Prop :=
  ∀ n, P7993072690133971993.a n = A036556 (n + 1)

end A036556

/-! ## A036556.P13893611333810773085

`filter[A072823(n+1), A293162(#)]`
-/

namespace A036556.P13893611333810773085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072823 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A293162 (f1 j).toNat = 1) n)

end

end A036556.P13893611333810773085

namespace A036556

/-- `filter[A072823(n+1), A293162(#)]` -/
def P13893611333810773085.Spec : Prop :=
  ∀ n, P13893611333810773085.a n = A036556 (n + 1)

end A036556

/-! ## A036556.P8563096534073701957

`filter[A004169(n+1), A293162(#)]`
-/

namespace A036556.P8563096534073701957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004169 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A293162 (f1 j).toNat = 1) n)

end

end A036556.P8563096534073701957

namespace A036556

/-- `filter[A004169(n+1), A293162(#)]` -/
def P8563096534073701957.Spec : Prop :=
  ∀ n, P8563096534073701957.a n = A036556 (n + 1)

end A036556

/-! ## A036556.P11578005959311067168

`filter[A161989(n+1), A293162(#)]`
-/

namespace A036556.P11578005959311067168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161989 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A293162 (f1 j).toNat = 1) n)

end

end A036556.P11578005959311067168

namespace A036556

/-- `filter[A161989(n+1), A293162(#)]` -/
def P11578005959311067168.Spec : Prop :=
  ∀ n, P11578005959311067168.a n = A036556 (n + 1)

end A036556

/-! ## A036556.P14115236647226749804

`filter[A175382(n+1), A293162(#)]`
-/

namespace A036556.P14115236647226749804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175382 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A293162 (f1 j).toNat = 1) n)

end

end A036556.P14115236647226749804

namespace A036556

/-- `filter[A175382(n+1), A293162(#)]` -/
def P14115236647226749804.Spec : Prop :=
  ∀ n, P14115236647226749804.a n = A036556 (n + 1)

end A036556

/-! ## A036556.P5581364905576343913

`filter[A161992(n+1), A293162(#)]`
-/

namespace A036556.P5581364905576343913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161992 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A293162 (f1 j).toNat = 1) n)

end

end A036556.P5581364905576343913

namespace A036556

/-- `filter[A161992(n+1), A293162(#)]` -/
def P5581364905576343913.Spec : Prop :=
  ∀ n, P5581364905576343913.a n = A036556 (n + 1)

end A036556

/-! ## A036556.P10811449867505025305

`filter[A116451(n), A293162(#)]`
-/

namespace A036556.P10811449867505025305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116451 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A293162 (f1 j).toNat = 1) n)

end

end A036556.P10811449867505025305

namespace A036556

/-- `filter[A116451(n), A293162(#)]` -/
def P10811449867505025305.Spec : Prop :=
  ∀ n, P10811449867505025305.a n = A036556 (n + 1)

end A036556

/-! ## A036556.P11549551700944092143

`filter[A005767(n+1), A293162(#)]`
-/

namespace A036556.P11549551700944092143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005767 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A293162 (f1 j).toNat = 1) n)

end

end A036556.P11549551700944092143

namespace A036556

/-- `filter[A005767(n+1), A293162(#)]` -/
def P11549551700944092143.Spec : Prop :=
  ∀ n, P11549551700944092143.a n = A036556 (n + 1)

end A036556

/-! ## A036556.P18413139172874957212

`filter[A057716(n), A293162(#)]`
-/

namespace A036556.P18413139172874957212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057716 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A293162 (f1 j).toNat = 1) n)

end

end A036556.P18413139172874957212

namespace A036556

/-- `filter[A057716(n), A293162(#)]` -/
def P18413139172874957212.Spec : Prop :=
  ∀ n, P18413139172874957212.a n = A036556 (n + 1)

end A036556

/-! ## A036556.P14854001459568824861

`eq[2, A026492(n)]`
-/

namespace A036556.P14854001459568824861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026492 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A036556.P14854001459568824861

namespace A036556

/-- `eq[2, A026492(n)]` -/
def P14854001459568824861.Spec : Prop :=
  ∀ n, (P14854001459568824861.a n : ℤ) = A036556 (n + 1)

end A036556

/-!
# A036557: Number of multiples of 3 in 0..2^n-1 with an even sum of base-2 digits.

The programs for A036557, the canonical program `A036557.P2111267623093474615` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036557 has offset 0).

The definition of A036557 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036557.P2111267623093474615

`ogf((1-x-4x^2+3x^3+3x^4-x^5)/(1-2x-4x^2+8x^3+3x^4-6x^5))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036557

/-- `ogf((1-x-4x^2+3x^3+3x^4-x^5)/(1-2x-4x^2+8x^3+3x^4-6x^5))` -/
def P2111267623093474615.Spec : Prop :=
  ∀ n, P2111267623093474615.a n = A036557 n

theorem P2111267623093474615.correct : P2111267623093474615.Spec := by
  intro n
  simp only [A036557]

end A036557

/-! ## A036557.P11631772265376742522

`A087433(A110654(n))/A000034(n)`
-/

namespace A036557.P11631772265376742522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087433 (A110654 n).toNat : ℚ) / (A000034 n : ℚ)

end

end A036557.P11631772265376742522

namespace A036557

/-- `A087433(A110654(n))/A000034(n)` -/
def P11631772265376742522.Spec : Prop :=
  ∀ n, P11631772265376742522.a n = (A036557 n : ℚ)

end A036557

/-! ## A036557.P5078377804513150839

`A087433(A110654(n))/ratio[A016116(n)]`
-/

namespace A036557.P5078377804513150839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087433 (A110654 n).toNat : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A036557.P5078377804513150839

namespace A036557

/-- `A087433(A110654(n))/ratio[A016116(n)]` -/
def P5078377804513150839.Spec : Prop :=
  ∀ n, P5078377804513150839.a n = (A036557 n : ℚ)

end A036557

/-! ## A036557.P7846299954614001868

`A087433(A110654(n))/A014963(A006519(n+1))`
-/

namespace A036557.P7846299954614001868
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087433 (A110654 n).toNat : ℚ) / (A014963 (A006519 (n + 1)).toNat : ℚ)

end

end A036557.P7846299954614001868

namespace A036557

/-- `A087433(A110654(n))/A014963(A006519(n+1))` -/
def P7846299954614001868.Spec : Prop :=
  ∀ n, P7846299954614001868.a n = (A036557 n : ℚ)

end A036557

/-! ## A036557.P4902540527062892074

`(A182522(n)+A005578(n))/2`
-/

namespace A036557.P4902540527062892074
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182522 n + A005578 n : ℚ) / 2

end

end A036557.P4902540527062892074

namespace A036557

/-- `(A182522(n)+A005578(n))/2` -/
def P4902540527062892074.Spec : Prop :=
  ∀ n, P4902540527062892074.a n = (A036557 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4902540527062892074.correct : P4902540527062892074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036557] [A036557.P4902540527062892074.a, A036557.P2111267623093474615.a] [A005578, A005578.P2291364383458398663.a, A182522, A182522.P14682687547002529594.a]

end A036557

/-! ## A036557.P9497401046904645031

`A087433(A110654(n))/A006519(n²+1)`
-/

namespace A036557.P9497401046904645031
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A087433 (A110654 n).toNat : ℚ) / (A006519 (n ^ 2 + 1) : ℚ)

end

end A036557.P9497401046904645031

namespace A036557

/-- `A087433(A110654(n))/A006519(n²+1)` -/
def P9497401046904645031.Spec : Prop :=
  ∀ n, P9497401046904645031.a n = (A036557 n : ℚ)

end A036557

/-!
# A036558: Squared distances that can arise in any Barlow packing of spheres of diameter sqrt(3) (the scale being the simplest one that makes this an integer sequence).

The programs for A036558, there is no canonical definition to state claims against.
-/

/-! ## A036558.P10722244291819386751

`comp[A036559(1+n)]`
-/

namespace A036558.P10722244291819386751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036559 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A036558.P10722244291819386751

/-! ## A036558.P9369924914592383104

`comp[A036559(A366286(n))^(n%2)]`
-/

namespace A036558.P9369924914592383104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036559 (A366286 n).toNat ^ (n % 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A036558.P9369924914592383104

/-! ## A036558.P6220800399252148066

`lt[A346837(A003992(n)), A004012(n)]`
-/

namespace A036558.P6220800399252148066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346837 (A003992 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004012 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A036558.P6220800399252148066

/-! ## A036558.P14705289294989996226

`lt[A005928(A276086(n)), A004012(n)]`
-/

namespace A036558.P14705289294989996226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005928 (A276086 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004012 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A036558.P14705289294989996226

/-!
# A036559: Squared distances that cannot arise in any Barlow packing of spheres of diameter sqrt(3) (the scale being the simplest one that makes this an integer sequence).

The programs for A036559, there is no canonical definition to state claims against.
-/

/-! ## A036559.P16605773644032622168

`comp[A036558(n)]`
-/

namespace A036559.P16605773644032622168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036558 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A036559.P16605773644032622168

/-! ## A036559.P15966489692280764246

`lt[char[A036558(n)]*A008574(n), 1]`
-/

namespace A036559.P15966489692280764246
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036558 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A008574 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A036559.P15966489692280764246

/-! ## A036559.P8172521724088889955

`lt[char[A036558(n)]*A017581(n), 1]`
-/

namespace A036559.P8172521724088889955
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036558 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A017581 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A036559.P8172521724088889955

/-! ## A036559.P14402127592200813296

`lt[char[A036558(n)]*A026215(n+1), 1]`
-/

namespace A036559.P14402127592200813296
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036558 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A026215 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A036559.P14402127592200813296

/-! ## A036559.P16327772367701671984

`lt[A160239(n+1)/8*char[A036558(n)], 1]`
-/

namespace A036559.P16327772367701671984
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036558 n

open Classical in
def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A160239 (n + 1) : ℚ) / 8 * ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℚ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℚ)) n

end

end A036559.P16327772367701671984

/-! ## A036559.P6142721690055687826

`lt[char[A036558(n)]*A285879(4*(n+1)), 1]`
-/

namespace A036559.P6142721690055687826
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036558 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A285879 (4 * (n + 1))

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A036559.P6142721690055687826

/-! ## A036559.P17283166350862955818

`lt[char[A036558(n)]*A163511(4*n+3), 1]`
-/

namespace A036559.P17283166350862955818
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036558 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A163511 (4 * n + 3)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A036559.P17283166350862955818

/-!
# A036560: StirlingS2[ n,m ] triangle summed down the columns.

The programs for A036560, the canonical program `A036560.P4992347056908953605` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036560 has offset 0).

The definition of A036560 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4028 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A036560.P4992347056908953605

`A008277(1+n)+T(n-1,k)` with `a(0)=0`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A036560

/-- `A008277(1+n)+T(n-1,k)` -/
def P4992347056908953605.Spec : Prop :=
  ∀ n, P4992347056908953605.a n = A036560 n

theorem P4992347056908953605.correct : P4992347056908953605.Spec := by
  intro n
  simp only [A036560]

end A036560

/-! ## A036560.P7881275855219293660

`A048993(comp[∑[n]])+T(n-1,k)` with `a(0)=0`
-/

namespace A036560.P7881275855219293660
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A048993 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + SequenceMachineLib.triUp a n

end

end A036560.P7881275855219293660

namespace A036560

/-- `A048993(comp[∑[n]])+T(n-1,k)` -/
def P7881275855219293660.Spec : Prop :=
  ∀ n, P7881275855219293660.a n = A036560 n

end A036560

/-! ## A036560.P7247627821039446229

`A137649(1+n)-char[∑[n]]`
-/

namespace A036560.P7247627821039446229
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137649 (1 + n) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A036560.P7247627821039446229

namespace A036560

/-- `A137649(1+n)-char[∑[n]]` -/
def P7247627821039446229.Spec : Prop :=
  ∀ n, P7247627821039446229.a n = A036560 n

end A036560

/-! ## A036560.P17709244701828690236

`abs(A137649(n+1)-A198954(n))`
-/

namespace A036560.P17709244701828690236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A137649 (n + 1) - A198954 n|

end

end A036560.P17709244701828690236

namespace A036560

/-- `abs(A137649(n+1)-A198954(n))` -/
def P17709244701828690236.Spec : Prop :=
  ∀ n, P17709244701828690236.a n = A036560 n

end A036560

/-! ## A036560.P16125159689844714785

`A238303(n)+A137649(n+1)-2`
-/

namespace A036560.P16125159689844714785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238303 n + (A137649 (n + 1) - 2)

end

end A036560.P16125159689844714785

namespace A036560

/-- `A238303(n)+A137649(n+1)-2` -/
def P16125159689844714785.Spec : Prop :=
  ∀ n, P16125159689844714785.a n = A036560 n

end A036560

/-! ## A036560.P7308048255504389924

`T(n-1,k)+abs(A080417(1+n))` with `a(0)=0`
-/

namespace A036560.P7308048255504389924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triUp a n + |A080417 (1 + n)|

end

end A036560.P7308048255504389924

namespace A036560

/-- `T(n-1,k)+abs(A080417(1+n))` -/
def P7308048255504389924.Spec : Prop :=
  ∀ n, P7308048255504389924.a n = A036560 n

end A036560

/-! ## A036560.P4272899340445485825

`A285012(comp[A061885(n)])+T(n-1,k)` with `a(0)=0`
-/

namespace A036560.P4272899340445485825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061885 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A285012 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) + SequenceMachineLib.triUp a n

end

end A036560.P4272899340445485825

namespace A036560

/-- `A285012(comp[A061885(n)])+T(n-1,k)` -/
def P4272899340445485825.Spec : Prop :=
  ∀ n, P4272899340445485825.a n = A036560 n

end A036560

/-! ## A036560.P16484694829220174440

`(A107893(n+1)-A010054(n))/A233543(n)`
-/

namespace A036560.P16484694829220174440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107893 (n + 1) - A010054 n : ℚ) / (A233543 n : ℚ)

end

end A036560.P16484694829220174440

namespace A036560

/-- `(A107893(n+1)-A010054(n))/A233543(n)` -/
def P16484694829220174440.Spec : Prop :=
  ∀ n, P16484694829220174440.a n = (A036560 n : ℚ)

end A036560

/-! ## A036560.P68208123352119613

`(A107893(n+1)-abs(A197870(n)))/A233543(n)`
-/

namespace A036560.P68208123352119613
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107893 (n + 1) - |A197870 n| : ℚ) / (A233543 n : ℚ)

end

end A036560.P68208123352119613

namespace A036560

/-- `(A107893(n+1)-abs(A197870(n)))/A233543(n)` -/
def P68208123352119613.Spec : Prop :=
  ∀ n, P68208123352119613.a n = (A036560 n : ℚ)

end A036560

/-! ## A036560.P16556656137725555196

`abs((A107893(n+1)-A198954(n))/A233543(n))`
-/

namespace A036560.P16556656137725555196
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A107893 (n + 1) - A198954 n : ℚ) / (A233543 n : ℚ)|

end

end A036560.P16556656137725555196

namespace A036560

/-- `abs((A107893(n+1)-A198954(n))/A233543(n))` -/
def P16556656137725555196.Spec : Prop :=
  ∀ n, P16556656137725555196.a n = (A036560 n : ℚ)

end A036560

/-! ## A036560.P3487947476133603953

`A107893(n+1)/A002262(n)!-A010054(n)`
-/

namespace A036560.P3487947476133603953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107893 (n + 1) : ℚ) / (Nat.factorial (A002262 n).toNat : ℚ) - (A010054 n : ℚ)

end

end A036560.P3487947476133603953

namespace A036560

/-- `A107893(n+1)/A002262(n)!-A010054(n)` -/
def P3487947476133603953.Spec : Prop :=
  ∀ n, P3487947476133603953.a n = (A036560 n : ℚ)

end A036560

/-! ## A036560.P1303002449349413836

`A107893(n+1)/A002262(n)!-abs(A197870(n))`
-/

namespace A036560.P1303002449349413836
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107893 (n + 1) : ℚ) / (Nat.factorial (A002262 n).toNat : ℚ) - (|A197870 n| : ℚ)

end

end A036560.P1303002449349413836

namespace A036560

/-- `A107893(n+1)/A002262(n)!-abs(A197870(n))` -/
def P1303002449349413836.Spec : Prop :=
  ∀ n, P1303002449349413836.a n = (A036560 n : ℚ)

end A036560

/-!
# A036561: Nicomachus triangle read by rows, T(n, k) = 2^(n - k)*3^k, for 0 <= k <= n.

The programs for A036561, the canonical program `A036561.P15934191307956815672` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036561 has offset 0).

The definition of A036561 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A036561.anchor (n : ℕ) : (A036561 n : ℚ) = (2 : ℚ) ^ ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ) : ℤ) * (3 ^ SequenceMachineLib.triCol n : ℚ)` in `Proof.A036.A036561`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A036561.P12362790573910414496

`2^(row(n)-col(n))*3^col(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A036561.P12362790573910414496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (3 ^ SequenceMachineLib.triCol n : ℚ)

end

end A036561.P12362790573910414496

namespace A036561

/-- `2^(row(n)-col(n))*3^col(n)` -/
def P12362790573910414496.Spec : Prop :=
  ∀ n, P12362790573910414496.a n = (A036561 n : ℚ)

end A036561

/-! ## A036561.P15934191307956815672

`2^(row(n)+1-(col(n)+1))*3^col(n)`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036561

/-- `2^(row(n)+1-(col(n)+1))*3^col(n)` -/
def P15934191307956815672.Spec : Prop :=
  ∀ n, P15934191307956815672.a n = (A036561 n : ℚ)

end A036561

/-! ## A036561.P7490084913005378529

`2^(A004736(n+1)-1)*3^(A002260(n+1)-1)`
-/

namespace A036561.P7490084913005378529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A004736 (n + 1) - 1 : ℤ) * (3 : ℚ) ^ (A002260 (n + 1) - 1 : ℤ)

end

end A036561.P7490084913005378529

namespace A036561

/-- `2^(A004736(n+1)-1)*3^(A002260(n+1)-1)` -/
def P7490084913005378529.Spec : Prop :=
  ∀ n, P7490084913005378529.a n = (A036561 n : ℚ)

end A036561

/-! ## A036561.P16202649304911395090

`A013620(C(row(n)+1, 2)+col(n))/A007318(C(row(n)+1, 2)+col(n))`
-/

namespace A036561.P16202649304911395090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013620 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) : ℚ) / (A007318 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) : ℚ)

end

end A036561.P16202649304911395090

namespace A036561

/-- `A013620(C(row(n)+1, 2)+col(n))/A007318(C(row(n)+1, 2)+col(n))` -/
def P16202649304911395090.Spec : Prop :=
  ∀ n, P16202649304911395090.a n = (A036561 n : ℚ)

end A036561

/-! ## A036561.P13870078076210987040

`gcd(2*T(n-1,k), 3*T(n-1,k-1))` with `a(0)=1`
-/

namespace A036561.P13870078076210987040
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd (2 * SequenceMachineLib.triUp a n) (3 * SequenceMachineLib.triUpLeft a n)

end

end A036561.P13870078076210987040

namespace A036561

/-- `gcd(2*T(n-1,k), 3*T(n-1,k-1))` -/
def P13870078076210987040.Spec : Prop :=
  ∀ n, (P13870078076210987040.a n : ℤ) = A036561 n

end A036561

/-! ## A036561.P2814148179989806400

`or(2*T(n-1,k), 3*T(n-1,k-1))` with `a(0)=1`
-/

namespace A036561.P2814148179989806400
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (2 * SequenceMachineLib.triUp a n) (3 * SequenceMachineLib.triUpLeft a n)

end

end A036561.P2814148179989806400

namespace A036561

/-- `or(2*T(n-1,k), 3*T(n-1,k-1))` -/
def P2814148179989806400.Spec : Prop :=
  ∀ n, (P2814148179989806400.a n : ℤ) = A036561 n

end A036561

/-! ## A036561.P8356793312979622067

`(3/2)^col(n)*2^row(n)`
-/

namespace A036561.P8356793312979622067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 : ℚ) / 2) ^ SequenceMachineLib.triCol n * (2 ^ SequenceMachineLib.triRow n : ℚ)

end

end A036561.P8356793312979622067

namespace A036561

/-- `(3/2)^col(n)*2^row(n)` -/
def P8356793312979622067.Spec : Prop :=
  ∀ n, P8356793312979622067.a n = (A036561 n : ℚ)

end A036561

/-! ## A036561.P3271899575826612400

`T(n-1,k-1)+2*(T(row(n)-1, T(n-1,k-1))+T(n-1,k-1))` with `a(0)=1`
-/

namespace A036561.P3271899575826612400
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + 2 * (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) + SequenceMachineLib.triUpLeft a n)

end

end A036561.P3271899575826612400

namespace A036561

/-- `T(n-1,k-1)+2*(T(row(n)-1, T(n-1,k-1))+T(n-1,k-1))` -/
def P3271899575826612400.Spec : Prop :=
  ∀ n, (P3271899575826612400.a n : ℤ) = A036561 n

end A036561

/-! ## A036561.P14447702997297927682

`A230445(n)+1`
-/

namespace A036561.P14447702997297927682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230445 n + 1

end

end A036561.P14447702997297927682

namespace A036561

/-- `A230445(n)+1` -/
def P14447702997297927682.Spec : Prop :=
  ∀ n, P14447702997297927682.a n = A036561 n

end A036561

/-! ## A036561.P671475016956299699

`ceil(A094615(n)/2)`
-/

namespace A036561.P671475016956299699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A094615 n : ℚ) / 2⌉

end

end A036561.P671475016956299699

namespace A036561

/-- `ceil(A094615(n)/2)` -/
def P671475016956299699.Spec : Prop :=
  ∀ n, P671475016956299699.a n = A036561 n

end A036561

/-! ## A036561.P13896888538851767244

`A094617(n+1)-1`
-/

namespace A036561.P13896888538851767244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094617 (n + 1) - 1

end

end A036561.P13896888538851767244

namespace A036561

/-- `A094617(n+1)-1` -/
def P13896888538851767244.Spec : Prop :=
  ∀ n, P13896888538851767244.a n = A036561 n

end A036561

/-! ## A036561.P893864182840780604

`A081954(n+1)/2`
-/

namespace A036561.P893864182840780604
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081954 (n + 1) : ℚ) / 2

end

end A036561.P893864182840780604

namespace A036561

/-- `A081954(n+1)/2` -/
def P893864182840780604.Spec : Prop :=
  ∀ n, P893864182840780604.a n = (A036561 n : ℚ)

end A036561

/-! ## A036561.P16686449789422837205

`A094615(n)-A230445(n)`
-/

namespace A036561.P16686449789422837205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094615 n - A230445 n

end

end A036561.P16686449789422837205

namespace A036561

/-- `A094615(n)-A230445(n)` -/
def P16686449789422837205.Spec : Prop :=
  ∀ n, P16686449789422837205.a n = A036561 n

end A036561

/-! ## A036561.P15813743637354312907

`A013620(n)/A007318(n)`
-/

namespace A036561.P15813743637354312907
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013620 n : ℚ) / (A007318 n : ℚ)

end

end A036561.P15813743637354312907

namespace A036561

/-- `A013620(n)/A007318(n)` -/
def P15813743637354312907.Spec : Prop :=
  ∀ n, P15813743637354312907.a n = (A036561 n : ℚ)

end A036561

/-! ## A036561.P7204835918474981265

`xor(A130330(n), A230445(n))`
-/

namespace A036561.P7204835918474981265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A130330 n) (A230445 n)

end

end A036561.P7204835918474981265

namespace A036561

/-- `xor(A130330(n), A230445(n))` -/
def P7204835918474981265.Spec : Prop :=
  ∀ n, P7204835918474981265.a n = A036561 n

end A036561

/-! ## A036561.P5698593379942072820

`A013620(n)/(A014473(n)+1)`
-/

namespace A036561.P5698593379942072820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013620 n : ℚ) / (A014473 n + 1 : ℚ)

end

end A036561.P5698593379942072820

namespace A036561

/-- `A013620(n)/(A014473(n)+1)` -/
def P5698593379942072820.Spec : Prop :=
  ∀ n, P5698593379942072820.a n = (A036561 n : ℚ)

end A036561

/-! ## A036561.P7400817921967779994

`2*A013620(n)/A028326(n)`
-/

namespace A036561.P7400817921967779994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A013620 n : ℚ) / (A028326 n : ℚ))

end

end A036561.P7400817921967779994

namespace A036561

/-- `2*A013620(n)/A028326(n)` -/
def P7400817921967779994.Spec : Prop :=
  ∀ n, P7400817921967779994.a n = (A036561 n : ℚ)

end A036561

/-! ## A036561.P14375818782401216130

`lcm(A013610(n), A038207(n))/A007318(n)`
-/

namespace A036561.P14375818782401216130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A013610 n) (A038207 n) : ℚ) / (A007318 n : ℚ)

end

end A036561.P14375818782401216130

namespace A036561

/-- `lcm(A013610(n), A038207(n))/A007318(n)` -/
def P14375818782401216130.Spec : Prop :=
  ∀ n, P14375818782401216130.a n = (A036561 n : ℚ)

end A036561

/-! ## A036561.P1593861374452994535

`A175840(A061579(n))`
-/

namespace A036561.P1593861374452994535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175840 (A061579 n).toNat

end

end A036561.P1593861374452994535

namespace A036561

/-- `A175840(A061579(n))` -/
def P1593861374452994535.Spec : Prop :=
  ∀ n, P1593861374452994535.a n = A036561 n

end A036561

/-! ## A036561.P3824744155451753310

`A082234(A056023(n+1))`
-/

namespace A036561.P3824744155451753310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082234 (A056023 (n + 1)).toNat

end

end A036561.P3824744155451753310

namespace A036561

/-- `A082234(A056023(n+1))` -/
def P3824744155451753310.Spec : Prop :=
  ∀ n, P3824744155451753310.a n = A036561 n

end A036561

/-!
# A036562: a(n) = 4^(n+1) + 3*2^n + 1.

The programs for A036562, there is no canonical definition to state claims against.
-/

/-! ## A036562.P4564472831579256445

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=8, a(2)=23, a(3)=77`
-/

namespace A036562.P4564472831579256445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8, 23, 77] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A036562.P4564472831579256445

/-! ## A036562.P13223624059947123143

`or(1, 2^n)²-floor(2^(n-1))`
-/

namespace A036562.P13223624059947123143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (2 ^ n) ^ 2 : ℤ) - ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A036562.P13223624059947123143

/-! ## A036562.P12350843604893980834

`(2^n+1)²-floor(sqrt(a(n-1)))` with `a(0)=1`
-/

namespace A036562.P12350843604893980834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((2 ^ n + 1) ^ 2 : ℤ) - Int.sqrt (a (n - 1))

end

end A036562.P12350843604893980834

/-! ## A036562.P7100061006584599690

`xor(4^n, A003945(n))+1`
-/

namespace A036562.P7100061006584599690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (4 ^ n : ℤ) (A003945 n) + 1

end

end A036562.P7100061006584599690

/-! ## A036562.P7561232590923360576

`A083318(n)²-floor(2^(n-1))`
-/

namespace A036562.P7561232590923360576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083318 n ^ 2 - ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A036562.P7561232590923360576

/-! ## A036562.P4698258730092039699

`ceil(A000051(n)²-sqrt(a(n-1)))` with `a(0)=1`
-/

namespace A036562.P4698258730092039699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(A000051 n ^ 2 : ℝ) - Real.sqrt (a (n - 1) : ℝ)⌉

end

end A036562.P4698258730092039699

/-! ## A036562.P13448846871886145890

`A343176(n)-A000038(n)`
-/

namespace A036562.P13448846871886145890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343176 n - A000038 n

end

end A036562.P13448846871886145890

/-! ## A036562.P11888417507966653669

`and(A260196(n), A343176(n))`
-/

namespace A036562.P11888417507966653669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A260196 n) (A343176 n)

end

end A036562.P11888417507966653669

/-! ## A036562.P9708796940742339768

`A135092(n)+A000225(n)²`
-/

namespace A036562.P9708796940742339768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135092 n + A000225 n ^ 2

end

end A036562.P9708796940742339768

/-! ## A036562.P9888746781229478915

`A135576(n+1)+A131577(n)`
-/

namespace A036562.P9888746781229478915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135576 (n + 1) + A131577 n

end

end A036562.P9888746781229478915

/-! ## A036562.P13071181756234297653

`and(A153881(n+1), A343176(n))`
-/

namespace A036562.P13071181756234297653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A153881 (n + 1)) (A343176 n)

end

end A036562.P13071181756234297653

/-! ## A036562.P16816521813224678667

`Δ[A154118(n)]+A000225(n)²`
-/

namespace A036562.P16816521813224678667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154118 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + A000225 n ^ 2

end

end A036562.P16816521813224678667

/-! ## A036562.P6251214445780759197

`A004119(n)+record[A137206(n)²]`
-/

namespace A036562.P6251214445780759197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137206 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004119 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A036562.P6251214445780759197

/-! ## A036562.P5290084891421131113

`A135092(n)+(1-A000079(n))²`
-/

namespace A036562.P5290084891421131113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135092 n + (1 - A000079 n) ^ 2

end

end A036562.P5290084891421131113

/-! ## A036562.P6612866742391376038

`(A155559(n)+1)²-A131577(n)`
-/

namespace A036562.P6612866742391376038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A155559 n + 1) ^ 2 - A131577 n

end

end A036562.P6612866742391376038

/-! ## A036562.P8441805491398494066

`A004119(n)+(2*A131577(n))²`
-/

namespace A036562.P8441805491398494066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004119 n + (2 * A131577 n) ^ 2

end

end A036562.P8441805491398494066

/-! ## A036562.P16642579180677746701

`A257418(2*n+1)-and(2, A257418(2*n))`
-/

namespace A036562.P16642579180677746701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257418 (2 * n + 1) - Int.land 2 (A257418 (2 * n))

end

end A036562.P16642579180677746701

/-! ## A036562.P6290146244102754307

`(A131577(n)+A094373(n))²-A131577(n)`
-/

namespace A036562.P6290146244102754307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A131577 n + A094373 n) ^ 2 - A131577 n

end

end A036562.P6290146244102754307

/-! ## A036562.P13453153839004120846

`A343176(n)%A187560(n)`
-/

namespace A036562.P13453153839004120846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A343176 n) (A187560 n)

end

end A036562.P13453153839004120846

/-! ## A036562.P14554611594826003796

`A343176(n)%A020728(n)`
-/

namespace A036562.P14554611594826003796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A343176 n) (A020728 n)

end

end A036562.P14554611594826003796

/-!
# A036563: a(n) = 2^n - 3.

The programs for A036563, the canonical program `A036563.P16747850807333830855` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036563 has offset 0).

The definition of A036563 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n-3` (program `A036563.P16747850807333830855`, by `A036563.P16747850807333830855.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A036563.P16747850807333830855

`2^n-3`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036563

/-- `2^n-3` -/
def P16747850807333830855.Spec : Prop :=
  ∀ n, P16747850807333830855.a n = A036563 n

theorem P16747850807333830855.correct : P16747850807333830855.Spec := by
  intro n
  simp only [A036563]

end A036563

/-!
# A036564: a(n) = 2^n - 45 with n>5, a(5)=1.

The programs for A036564, the canonical program `A036564.P4236670108932900943` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036564 has offset 5).

The definition of A036564 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036564.P4236670108932900943

`ogf((1+16x+28x^2)/(1-3x+2x^2))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036564

/-- `ogf((1+16x+28x^2)/(1-3x+2x^2))` -/
def P4236670108932900943.Spec : Prop :=
  ∀ n, P4236670108932900943.a n = A036564 (n + 5)

theorem P4236670108932900943.correct : P4236670108932900943.Spec := by
  intro n
  simp only [A036564, Nat.add_sub_cancel]

end A036564

/-! ## A036564.P2254098814012666517

`∑[2*a(n-1)]` with `a(0)=1, a(1)=18, a(2)=64`
-/

namespace A036564.P2254098814012666517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 18, 64] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036564.P2254098814012666517

namespace A036564

/-- `∑[2*a(n-1)]` -/
def P2254098814012666517.Spec : Prop :=
  ∀ n, (P2254098814012666517.a n : ℤ) = A036564 (n + 5)

/-- Found by the tactic `keepers_merged`. -/
theorem P2254098814012666517.correct : P2254098814012666517.Spec := by
  sequence_tactic Tactics.keepers_merged [A036564] [A036564.P2254098814012666517.f1, A036564.P2254098814012666517.a, A036564.P4236670108932900943.a] []

end A036564

/-! ## A036564.P1316844146856537439

`a(n-1)+a(n-1)+45` with `a(0)=1, a(1)=19`
-/

namespace A036564.P1316844146856537439
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 19] fun n a =>
  a (n - 1) + (a (n - 1) + 45)

end

end A036564.P1316844146856537439

namespace A036564

/-- `a(n-1)+a(n-1)+45` -/
def P1316844146856537439.Spec : Prop :=
  ∀ n, (P1316844146856537439.a n : ℤ) = A036564 (n + 5)

/-- Found by the tactic `generating_function`. -/
theorem P1316844146856537439.correct : P1316844146856537439.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036564, Nat.add_sub_cancel, A036564.P1316844146856537439.a, A036564.P4236670108932900943.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A036564

/-! ## A036564.P4237292288712472023

`∑[2^n*A113311(n)²]`
-/

namespace A036564.P4237292288712472023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A113311 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036564.P4237292288712472023

namespace A036564

/-- `∑[2^n*A113311(n)²]` -/
def P4237292288712472023.Spec : Prop :=
  ∀ n, P4237292288712472023.a n = A036564 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4237292288712472023.correct : P4237292288712472023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036564] [A036564.P4237292288712472023.f1, A036564.P4237292288712472023.a, A036564.P4236670108932900943.a] [A113311, A113311.P2953933866117321831.a]

end A036564

/-! ## A036564.P4806160659650168554

`A166118(1+n)-A040182(n)`
-/

namespace A036564.P4806160659650168554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166118 (1 + n) - A040182 n

end

end A036564.P4806160659650168554

namespace A036564

/-- `A166118(1+n)-A040182(n)` -/
def P4806160659650168554.Spec : Prop :=
  ∀ n, P4806160659650168554.a n = A036564 (n + 5)

end A036564

/-! ## A036564.P3556275053233517037

`∑[A113311(n)²*A000079(n)]`
-/

namespace A036564.P3556275053233517037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113311 n ^ 2 * A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036564.P3556275053233517037

namespace A036564

/-- `∑[A113311(n)²*A000079(n)]` -/
def P3556275053233517037.Spec : Prop :=
  ∀ n, P3556275053233517037.a n = A036564 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3556275053233517037.correct : P3556275053233517037.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036564] [A036564.P3556275053233517037.f1, A036564.P3556275053233517037.a, A036564.P4236670108932900943.a] [A000079, A000079.P10855139691139572931.a, A113311, A113311.P2953933866117321831.a]

end A036564

/-! ## A036564.P6920826571619028097

`∑[A113311(n)²*A011782(n+1)]`
-/

namespace A036564.P6920826571619028097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113311 n ^ 2 * A011782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036564.P6920826571619028097

namespace A036564

/-- `∑[A113311(n)²*A011782(n+1)]` -/
def P6920826571619028097.Spec : Prop :=
  ∀ n, P6920826571619028097.a n = A036564 (n + 5)

end A036564

/-! ## A036564.P16643073026813637270

`A159742(n+1)-25%A159742(n+1)`
-/

namespace A036564.P16643073026813637270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159742 (n + 1) - Int.tmod 25 (A159742 (n + 1))

end

end A036564.P16643073026813637270

namespace A036564

/-- `A159742(n+1)-25%A159742(n+1)` -/
def P16643073026813637270.Spec : Prop :=
  ∀ n, P16643073026813637270.a n = A036564 (n + 5)

end A036564

/-! ## A036564.P538619009279391320

`A017197(n)+record[A000079(n)-A017197(n)]`
-/

namespace A036564.P538619009279391320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - A017197 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017197 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A036564.P538619009279391320

namespace A036564

/-- `A017197(n)+record[A000079(n)-A017197(n)]` -/
def P538619009279391320.Spec : Prop :=
  ∀ n, P538619009279391320.a n = A036564 (n + 5)

end A036564

/-! ## A036564.P10154957029573744936

`A017209(n)+record[A000079(n)-A017209(n)]`
-/

namespace A036564.P10154957029573744936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - A017209 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017209 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A036564.P10154957029573744936

namespace A036564

/-- `A017209(n)+record[A000079(n)-A017209(n)]` -/
def P10154957029573744936.Spec : Prop :=
  ∀ n, P10154957029573744936.a n = A036564 (n + 5)

end A036564

/-!
# A036565: Triangle of numbers in which i-th row is {2^(i-j)*7^j, 0<=j<=i}; i >= 0.

The programs for A036565, the canonical program `A036565.P6808793362176662829` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036565 has offset 0).

The definition of A036565 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7258 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A036565.P4983000193603588417

`gcd(7*T(n-1,k-1), 4*T(n-1,k)/2)` with `a(0)=1`
-/

namespace A036565.P4983000193603588417
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.gcd (7 * SequenceMachineLib.triUpLeft a n : ℤ) (SequenceMachineLib.roundAway ((4 * SequenceMachineLib.triUp a n : ℚ) / 2))

end

end A036565.P4983000193603588417

namespace A036565

/-- `gcd(7*T(n-1,k-1), 4*T(n-1,k)/2)` -/
def P4983000193603588417.Spec : Prop :=
  ∀ n, (P4983000193603588417.a n : ℤ) = A036565 n

end A036565

/-! ## A036565.P10589158483524006671

`7^col(n)*A130321(n)`
-/

namespace A036565.P10589158483524006671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 ^ SequenceMachineLib.triCol n : ℤ) * A130321 n

end

end A036565.P10589158483524006671

namespace A036565

/-- `7^col(n)*A130321(n)` -/
def P10589158483524006671.Spec : Prop :=
  ∀ n, P10589158483524006671.a n = A036565 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10589158483524006671.correct : P10589158483524006671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036565] [A036565.P10589158483524006671.a, A036565.P6808793362176662829.a] [A000420, A000420.P3695589171832359676.a, A002262, A002262.P17823619022233514403.a, A130321, A130321.P54397649261359622.a]

end A036565

/-! ## A036565.P6808793362176662829

`A000420(A002262(n))*A130321(n)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A036565

/-- `A000420(A002262(n))*A130321(n)` -/
def P6808793362176662829.Spec : Prop :=
  ∀ n, P6808793362176662829.a n = A036565 n

theorem P6808793362176662829.correct : P6808793362176662829.Spec := by
  intro n
  simp only [A036565]

end A036565

/-! ## A036565.P11796630979178940163

`A013614(n)/A007318(n)²*A038207(n)`
-/

namespace A036565.P11796630979178940163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013614 n : ℚ) / (A007318 n ^ 2 : ℚ) * (A038207 n : ℚ)

end

end A036565.P11796630979178940163

namespace A036565

/-- `A013614(n)/A007318(n)²*A038207(n)` -/
def P11796630979178940163.Spec : Prop :=
  ∀ n, P11796630979178940163.a n = (A036565 n : ℚ)

end A036565

/-! ## A036565.P10080541874459594568

`A013623(n)/A007318(n)`
-/

namespace A036565.P10080541874459594568
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013623 n : ℚ) / (A007318 n : ℚ)

end

end A036565.P10080541874459594568

namespace A036565

/-- `A013623(n)/A007318(n)` -/
def P10080541874459594568.Spec : Prop :=
  ∀ n, P10080541874459594568.a n = (A036565 n : ℚ)

end A036565

/-! ## A036565.P1641595915736708237

`lcm(A013614(n), A038207(n))/A007318(n)`
-/

namespace A036565.P1641595915736708237
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A013614 n) (A038207 n) : ℚ) / (A007318 n : ℚ)

end

end A036565.P1641595915736708237

namespace A036565

/-- `lcm(A013614(n), A038207(n))/A007318(n)` -/
def P1641595915736708237.Spec : Prop :=
  ∀ n, P1641595915736708237.a n = (A036565 n : ℚ)

end A036565

/-! ## A036565.P2853246280231761976

`A013625(n)/A038207(n)`
-/

namespace A036565.P2853246280231761976
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013625 n : ℚ) / (A038207 n : ℚ)

end

end A036565.P2853246280231761976

namespace A036565

/-- `A013625(n)/A038207(n)` -/
def P2853246280231761976.Spec : Prop :=
  ∀ n, P2853246280231761976.a n = (A036565 n : ℚ)

end A036565

/-! ## A036565.P3516835065763121774

`A013625(n)/gcd(A013625(n), A038215(n))`
-/

namespace A036565.P3516835065763121774
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013625 n : ℚ) / (Int.gcd (A013625 n) (A038215 n) : ℚ)

end

end A036565.P3516835065763121774

namespace A036565

/-- `A013625(n)/gcd(A013625(n), A038215(n))` -/
def P3516835065763121774.Spec : Prop :=
  ∀ n, P3516835065763121774.a n = (A036565 n : ℚ)

end A036565

/-! ## A036565.P16534294403210642900

`A013627(n)/A027465(n)`
-/

namespace A036565.P16534294403210642900
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013627 n : ℚ) / (A027465 n : ℚ)

end

end A036565.P16534294403210642900

namespace A036565

/-- `A013627(n)/A027465(n)` -/
def P16534294403210642900.Spec : Prop :=
  ∀ n, P16534294403210642900.a n = (A036565 n : ℚ)

end A036565

/-! ## A036565.P6331246952949203688

`A038285(n)/A038231(n)`
-/

namespace A036565.P6331246952949203688
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038285 n : ℚ) / (A038231 n : ℚ)

end

end A036565.P6331246952949203688

namespace A036565

/-- `A038285(n)/A038231(n)` -/
def P6331246952949203688.Spec : Prop :=
  ∀ n, P6331246952949203688.a n = (A036565 n : ℚ)

end A036565

/-! ## A036565.P12871047644560897872

`A013627(n)/gcd(A013627(n), A027467(n))`
-/

namespace A036565.P12871047644560897872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013627 n : ℚ) / (Int.gcd (A013627 n) (A027467 n) : ℚ)

end

end A036565.P12871047644560897872

namespace A036565

/-- `A013627(n)/gcd(A013627(n), A027467(n))` -/
def P12871047644560897872.Spec : Prop :=
  ∀ n, P12871047644560897872.a n = (A036565 n : ℚ)

end A036565

/-! ## A036565.P18439821097429372933

`A038309(n)/A038243(n)`
-/

namespace A036565.P18439821097429372933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038309 n : ℚ) / (A038243 n : ℚ)

end

end A036565.P18439821097429372933

namespace A036565

/-- `A038309(n)/A038243(n)` -/
def P18439821097429372933.Spec : Prop :=
  ∀ n, P18439821097429372933.a n = (A036565 n : ℚ)

end A036565

/-! ## A036565.P16524013666672774543

`A038333(n)/A038255(n)`
-/

namespace A036565.P16524013666672774543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038333 n : ℚ) / (A038255 n : ℚ)

end

end A036565.P16524013666672774543

namespace A036565

/-- `A038333(n)/A038255(n)` -/
def P16524013666672774543.Spec : Prop :=
  ∀ n, P16524013666672774543.a n = (A036565 n : ℚ)

end A036565

/-! ## A036565.P15944996411056136187

`A130321(n)*A166661(A059268(n))`
-/

namespace A036565.P15944996411056136187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 n * A166661 (A059268 n).toNat

end

end A036565.P15944996411056136187

namespace A036565

/-- `A130321(n)*A166661(A059268(n))` -/
def P15944996411056136187.Spec : Prop :=
  ∀ n, P15944996411056136187.a n = A036565 n

end A036565

/-! ## A036565.P5491537754927271634

`A165828(A059268(n))/A059268(n)*A137688(n)`
-/

namespace A036565.P5491537754927271634
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165828 (A059268 n).toNat : ℚ) / (A059268 n : ℚ) * (A137688 n : ℚ)

end

end A036565.P5491537754927271634

namespace A036565

/-- `A165828(A059268(n))/A059268(n)*A137688(n)` -/
def P5491537754927271634.Spec : Prop :=
  ∀ n, P5491537754927271634.a n = (A036565 n : ℚ)

end A036565

/-!
# A036566: Numbers of form 7^i*8^j with i, j >= 0, sorted.

The programs for A036566, there is no canonical definition to state claims against.
-/

/-! ## A036566.P10249404344219754471

`7^A025669(n+1)*8^A025675(n+1)`
-/

namespace A036566.P10249404344219754471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 : ℚ) ^ (A025669 (n + 1) : ℤ) * (8 : ℚ) ^ (A025675 (n + 1) : ℤ)

end

end A036566.P10249404344219754471

/-! ## A036566.P5560451373769831451

`A038274(n)/A001281(A028326(n))`
-/

namespace A036566.P5560451373769831451
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038274 n : ℚ) / (A001281 (A028326 n).toNat : ℚ)

end

end A036566.P5560451373769831451

/-! ## A036566.P4964751673199692228

`A038274(n)/A058207(A131063(n))`
-/

namespace A036566.P4964751673199692228
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038274 n : ℚ) / (A058207 (A131063 n).toNat : ℚ)

end

end A036566.P4964751673199692228

/-! ## A036566.P12446739302539250025

`A038274(n)/A058207(A131113(n))`
-/

namespace A036566.P12446739302539250025
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038274 n : ℚ) / (A058207 (A131113 n).toNat : ℚ)

end

end A036566.P12446739302539250025

/-! ## A036566.P15087546870988193585

`A000578(A059268(n))*A166661(A130321(n))`
-/

namespace A036566.P15087546870988193585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A059268 n).toNat * A166661 (A130321 n).toNat

end

end A036566.P15087546870988193585

/-!
# A036567: Basic numbers used in Sedgewick-Incerpi upper bound for shell sort.

The programs for A036567, there is no canonical definition to state claims against.
-/

/-! ## A036567.P15849357132416031806

`ratio[A036569(A000217(n)-n)]`
-/

namespace A036567.P15849357132416031806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036569 (A000217 n - (n : ℤ)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A036567.P15849357132416031806

/-! ## A036567.P6917701417378681770

`or(A276596(n+1)%4, A025048(2*(n+1)))`
-/

namespace A036567.P6917701417378681770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (A276596 (n + 1)) 4) (A025048 (2 * (n + 1)))

end

end A036567.P6917701417378681770

/-! ## A036567.P9558547495600477258

`A308187(A005315(n))+A025048(2*(n+1))`
-/

namespace A036567.P9558547495600477258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308187 (A005315 n).toNat + A025048 (2 * (n + 1))

end

end A036567.P9558547495600477258

/-! ## A036567.P15009595946127775667

`A122840(A007141(n+1))+A025048(2*(n+1))`
-/

namespace A036567.P15009595946127775667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122840 (A007141 (n + 1)).toNat + A025048 (2 * (n + 1))

end

end A036567.P15009595946127775667

/-!
# A036569: Increments used in Sedgewick-Incerpi upper bound for shell sort.

The programs for A036569, there is no canonical definition to state claims against.
-/

/-! ## A036569.P13653612366527624514

`record[A300841(A018296(n+1))]`
-/

namespace A036569.P13653612366527624514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300841 (A018296 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A036569.P13653612366527624514

/-! ## A036569.P631892449651332325

`filter[A029466(n+1), A336923(#)]`
-/

namespace A036569.P631892449651332325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029466 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336923 (f1 j).toNat = 1) n)

end

end A036569.P631892449651332325

/-! ## A036569.P10532520252458347144

`∩[A029466(n+1), A054784(n+1)]`
-/

namespace A036569.P10532520252458347144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029466 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054784 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036569.P10532520252458347144

/-!
# A036570: Primes p such that (p+1)/2 and (p+2)/3 are also primes.

The programs for A036570, there is no canonical definition to state claims against.
-/

/-! ## A036570.P1942448523504914903

`A278583(1+n)+1`
-/

namespace A036570.P1942448523504914903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278583 (1 + n) + 1

end

end A036570.P1942448523504914903

/-! ## A036570.P13784688745357879473

`∩[A005383(n+1), A350675(n+1)]`
-/

namespace A036570.P13784688745357879473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350675 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P13784688745357879473

/-! ## A036570.P6584509980502605323

`∩[A079147(n+1), A350675(n+1)]`
-/

namespace A036570.P6584509980502605323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079147 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350675 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P6584509980502605323

/-! ## A036570.P13429983858228836730

`∩[A171262(n+1), A350675(n+1)]`
-/

namespace A036570.P13429983858228836730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171262 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350675 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P13429983858228836730

/-! ## A036570.P4451639385097545032

`∩[A217466(n+1), A350675(n+1)]`
-/

namespace A036570.P4451639385097545032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217466 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350675 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P4451639385097545032

/-! ## A036570.P11173015988832378100

`∩[A216822(n+1), A350675(n+1)]`
-/

namespace A036570.P11173015988832378100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216822 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350675 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P11173015988832378100

/-! ## A036570.P14278864325594663515

`∩[A057920(n+1), A350675(n+1)]`
-/

namespace A036570.P14278864325594663515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350675 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P14278864325594663515

/-! ## A036570.P9080425805153762669

`∩[A348659(n+1), A350675(n+1)]`
-/

namespace A036570.P9080425805153762669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348659 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350675 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P9080425805153762669

/-! ## A036570.P2754132569011430625

`∩[A005383(n+1), A091180(n+1)]`
-/

namespace A036570.P2754132569011430625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P2754132569011430625

/-! ## A036570.P11882540058792041554

`∩[A048968(n+1), A091180(n+1)]`
-/

namespace A036570.P11882540058792041554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048968 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P11882540058792041554

/-! ## A036570.P5006560815301139316

`∩[A057920(n+1), A091180(n+1)]`
-/

namespace A036570.P5006560815301139316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P5006560815301139316

/-! ## A036570.P2805756741273139627

`∩[A064519(n+1), A091180(n+1)]`
-/

namespace A036570.P2805756741273139627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P2805756741273139627

/-! ## A036570.P16222783991956282915

`∩[A079147(n+1), A091180(n+1)]`
-/

namespace A036570.P16222783991956282915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079147 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P16222783991956282915

/-! ## A036570.P1048218533571508529

`∩[A091180(n+1), A171262(n+1)]`
-/

namespace A036570.P1048218533571508529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091180 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171262 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P1048218533571508529

/-! ## A036570.P14115913884294516581

`∩[A091180(n+1), A192577(n+1)]`
-/

namespace A036570.P14115913884294516581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091180 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192577 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P14115913884294516581

/-! ## A036570.P460793820053377064

`∩[A091180(n+1), A265396(n+1)]`
-/

namespace A036570.P460793820053377064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091180 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P460793820053377064

/-! ## A036570.P8218386471731549233

`∩[A091180(n+1), A348659(n+1)]`
-/

namespace A036570.P8218386471731549233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091180 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348659 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P8218386471731549233

/-! ## A036570.P9629861646823244686

`∩[A091180(n+1), A350675(n+1)]`
-/

namespace A036570.P9629861646823244686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091180 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350675 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P9629861646823244686

/-! ## A036570.P12227249171711016205

`∩[A005383(n+1), A119705(n+1)]`
-/

namespace A036570.P12227249171711016205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119705 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P12227249171711016205

/-! ## A036570.P5059723972880994550

`∩[A048968(n+1), A119705(n+1)]`
-/

namespace A036570.P5059723972880994550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048968 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119705 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A036570.P5059723972880994550

/-!
# A036571: Binary packing of Connell sequence (shifted once right).

The programs for A036571, the canonical program `A036571.P7046767105541076495` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036571 has offset 0).

The definition of A036571 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036571.P7046767105541076495

`a(n-1)+2^(2*n-floor(1/2*(1+sqrt(8*n-7)))-1)` with `a(0)=0`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036571

/-- `a(n-1)+2^(2*n-floor(1/2*(1+sqrt(8*n-7)))-1)` -/
def P7046767105541076495.Spec : Prop :=
  ∀ n, P7046767105541076495.a n = (A036571 n : ℚ)

end A036571

/-! ## A036571.P11057555653362119916

`∑[A131577(A056847(2*n))]`
-/

namespace A036571.P11057555653362119916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (A056847 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036571.P11057555653362119916

namespace A036571

/-- `∑[A131577(A056847(2*n))]` -/
def P11057555653362119916.Spec : Prop :=
  ∀ n, P11057555653362119916.a n = A036571 n

end A036571

/-! ## A036571.P15897184111221918880

`∑[A131577(record[n-A068527(n)])]`
-/

namespace A036571.P15897184111221918880
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A068527 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036571.P15897184111221918880

namespace A036571

/-- `∑[A131577(record[n-A068527(n)])]` -/
def P15897184111221918880.Spec : Prop :=
  ∀ n, P15897184111221918880.a n = A036571 n

end A036571

/-! ## A036571.P4227094214743893858

`∑[A131577(2*n-A123578(n))]`
-/

namespace A036571.P4227094214743893858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 ((2 * n : ℤ) - A123578 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036571.P4227094214743893858

namespace A036571

/-- `∑[A131577(2*n-A123578(n))]` -/
def P4227094214743893858.Spec : Prop :=
  ∀ n, P4227094214743893858.a n = A036571 n

end A036571

/-! ## A036571.P7053876648124283830

`∑[A034008(1-A123578(n)+n+n)]`
-/

namespace A036571.P7053876648124283830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 (1 - A123578 n + (n : ℤ) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036571.P7053876648124283830

namespace A036571

/-- `∑[A034008(1-A123578(n)+n+n)]` -/
def P7053876648124283830.Spec : Prop :=
  ∀ n, P7053876648124283830.a n = A036571 n

end A036571

/-!
# A036572: Number of tetrahedra in largest triangulation of polygonal prism with regular polygonal base.

The programs for A036572, the canonical program `A036572.P184159588589478786` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036572 has offset 3).

The definition of A036572 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036572.P5921137930104915504

`ogf((3-2x^2)/(1-2x+2x^3-x^4))`
-/

namespace A036572.P5921137930104915504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, -2] [1, -2, 0, 2, -1] n

end

end A036572.P5921137930104915504

namespace A036572

/-- `ogf((3-2x^2)/(1-2x+2x^3-x^4))` -/
def P5921137930104915504.Spec : Prop :=
  ∀ n, P5921137930104915504.a n = A036572 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P5921137930104915504.correct : P5921137930104915504.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036572, Nat.add_sub_cancel, A036572.P5921137930104915504.a, A036572.P184159588589478786.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A036572

/-! ## A036572.P16547317900023360449

`ceil(((n+3)*(n+3)+6*(n+3)-16)/4)`
-/

namespace A036572.P16547317900023360449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((n + 3) * (n + 3) + 6 * (n + 3) : ℤ) - 16 : ℚ) / 4⌉

end

end A036572.P16547317900023360449

namespace A036572

/-- `ceil(((n+3)*(n+3)+6*(n+3)-16)/4)` -/
def P16547317900023360449.Spec : Prop :=
  ∀ n, P16547317900023360449.a n = A036572 (n + 3)

end A036572

/-! ## A036572.P184159588589478786

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=3, a(1)=6, a(2)=10, a(3)=14`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036572

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P184159588589478786.Spec : Prop :=
  ∀ n, P184159588589478786.a n = A036572 (n + 3)

theorem P184159588589478786.correct : P184159588589478786.Spec := by
  intro n
  simp only [A036572, Nat.add_sub_cancel]

end A036572

/-! ## A036572.P10405732659604096015

`A004116(n+3)-3`
-/

namespace A036572.P10405732659604096015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004116 (n + 3) - 3

end

end A036572.P10405732659604096015

namespace A036572

/-- `A004116(n+3)-3` -/
def P10405732659604096015.Spec : Prop :=
  ∀ n, P10405732659604096015.a n = A036572 (n + 3)

end A036572

/-! ## A036572.P11216056555486942240

`∑[(or(1, n)+5)/2]`
-/

namespace A036572.P11216056555486942240
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n + 5 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036572.P11216056555486942240

namespace A036572

/-- `∑[(or(1, n)+5)/2]` -/
def P11216056555486942240.Spec : Prop :=
  ∀ n, P11216056555486942240.a n = (A036572 (n + 3) : ℚ)

end A036572

/-! ## A036572.P12344515842617925521

`round(∑[∑[cos(n)²]+2])`
-/

namespace A036572.P12344515842617925521
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (n : ℝ) ^ 2

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A036572.P12344515842617925521

namespace A036572

/-- `round(∑[∑[cos(n)²]+2])` -/
def P12344515842617925521.Spec : Prop :=
  ∀ n, P12344515842617925521.a n = A036572 (n + 3)

end A036572

/-! ## A036572.P10227305780928942386

`∑[a(n-2)+1]` with `a(0)=3, a(1)=3`
-/

namespace A036572.P10227305780928942386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 3] fun n f1 =>
  f1 (n - 2) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036572.P10227305780928942386

namespace A036572

/-- `∑[a(n-2)+1]` -/
def P10227305780928942386.Spec : Prop :=
  ∀ n, (P10227305780928942386.a n : ℤ) = A036572 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P10227305780928942386.correct : P10227305780928942386.Spec := by
  sequence_tactic Tactics.keepers_merged [A036572] [A036572.P10227305780928942386.f1, A036572.P10227305780928942386.a, A036572.P184159588589478786.a] []

end A036572

/-! ## A036572.P15978187798923833974

`∑[∑[floor(acot(a(n-1)))]]` with `a(0)=3`
-/

namespace A036572.P15978187798923833974
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  ⌊SequenceMachineLib.acot (f2 (n - 1) : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036572.P15978187798923833974

namespace A036572

/-- `∑[∑[floor(acot(a(n-1)))]]` -/
def P15978187798923833974.Spec : Prop :=
  ∀ n, P15978187798923833974.a n = A036572 (n + 3)

end A036572

/-! ## A036572.P1483636142124991249

`a(n-2)+5+n` with `a(0)=3, a(1)=6`
-/

namespace A036572.P1483636142124991249
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 6] fun n a =>
  a (n - 2) + 5 + n

end

end A036572.P1483636142124991249

namespace A036572

/-- `a(n-2)+5+n` -/
def P1483636142124991249.Spec : Prop :=
  ∀ n, (P1483636142124991249.a n : ℤ) = A036572 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P1483636142124991249.correct : P1483636142124991249.Spec := by
  sequence_tactic Tactics.keepers_merged [A036572] [A036572.P1483636142124991249.a, A036572.P184159588589478786.a] []

end A036572

/-! ## A036572.P12241021987624357709

`∑[∑[1-a(n-1)]]` with `a(0)=3, a(1)=0`
-/

namespace A036572.P12241021987624357709
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 0] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036572.P12241021987624357709

namespace A036572

/-- `∑[∑[1-a(n-1)]]` -/
def P12241021987624357709.Spec : Prop :=
  ∀ n, P12241021987624357709.a n = A036572 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P12241021987624357709.correct : P12241021987624357709.Spec := by
  sequence_tactic Tactics.keepers_merged [A036572] [A036572.P12241021987624357709.f2, A036572.P12241021987624357709.f1, A036572.P12241021987624357709.a, A036572.P184159588589478786.a] []

end A036572

/-! ## A036572.P6973862672678830043

`∑[∑[gcd(2, n)]]-∑[n-1]`
-/

namespace A036572.P6973862672678830043
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f3 j

end

end A036572.P6973862672678830043

namespace A036572

/-- `∑[∑[gcd(2, n)]]-∑[n-1]` -/
def P6973862672678830043.Spec : Prop :=
  ∀ n, P6973862672678830043.a n = A036572 (n + 3)

end A036572

/-! ## A036572.P7395428953203931041

`∑[n+3]-∑[∑[n%2]]`
-/

namespace A036572.P7395428953203931041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A036572.P7395428953203931041

namespace A036572

/-- `∑[n+3]-∑[∑[n%2]]` -/
def P7395428953203931041.Spec : Prop :=
  ∀ n, P7395428953203931041.a n = A036572 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P7395428953203931041.correct : P7395428953203931041.Spec := by
  sequence_tactic Tactics.keepers_merged [A036572] [A036572.P7395428953203931041.f1, A036572.P7395428953203931041.f3, A036572.P7395428953203931041.f2, A036572.P7395428953203931041.a, A036572.P184159588589478786.a] []

end A036572

/-! ## A036572.P5488901356049736643

`∑[n+3]-∑[∑[and(1, n)]]`
-/

namespace A036572.P5488901356049736643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A036572.P5488901356049736643

namespace A036572

/-- `∑[n+3]-∑[∑[and(1, n)]]` -/
def P5488901356049736643.Spec : Prop :=
  ∀ n, P5488901356049736643.a n = A036572 (n + 3)

end A036572

/-! ## A036572.P3271834871388857543

`round(∑[∑[sin(n+1)²]+2])`
-/

namespace A036572.P3271834871388857543
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sin (n + 1 : ℝ) ^ 2

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A036572.P3271834871388857543

namespace A036572

/-- `round(∑[∑[sin(n+1)²]+2])` -/
def P3271834871388857543.Spec : Prop :=
  ∀ n, P3271834871388857543.a n = A036572 (n + 3)

end A036572

/-! ## A036572.P2029848059602852058

`∑[∑[∑[ogf((3-2x^2)/(1+x))]]]`
-/

namespace A036572.P2029848059602852058
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, -2] [1, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036572.P2029848059602852058

namespace A036572

/-- `∑[∑[∑[ogf((3-2x^2)/(1+x))]]]` -/
def P2029848059602852058.Spec : Prop :=
  ∀ n, P2029848059602852058.a n = A036572 (n + 3)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2029848059602852058.correct : P2029848059602852058.Spec := by
  sequence_tactic Tactics.offset_window_closers [A036572] [A036572.P2029848059602852058.f3, A036572.P2029848059602852058.f2, A036572.P2029848059602852058.f1, A036572.P2029848059602852058.a, A036572.P184159588589478786.a] []

end A036572

/-! ## A036572.P15319029562062633684

`C(n+3, 2)-floor(((n-1)/2)²)`
-/

namespace A036572.P15319029562062633684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 3) 2 : ℤ) - ⌊(((n : ℤ) - 1 : ℚ) / 2) ^ 2⌋

end

end A036572.P15319029562062633684

namespace A036572

/-- `C(n+3, 2)-floor(((n-1)/2)²)` -/
def P15319029562062633684.Spec : Prop :=
  ∀ n, P15319029562062633684.a n = A036572 (n + 3)

end A036572

/-! ## A036572.P4272525868360798563

`∑[∑[and(1, n+1)]+1]+n+1`
-/

namespace A036572.P4272525868360798563
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A036572.P4272525868360798563

namespace A036572

/-- `∑[∑[and(1, n+1)]+1]+n+1` -/
def P4272525868360798563.Spec : Prop :=
  ∀ n, (P4272525868360798563.a n : ℤ) = A036572 (n + 3)

end A036572

/-! ## A036572.P5417734719555839932

`3-floor((1-n)/2-a(n-1))` with `a(0)=3`
-/

namespace A036572.P5417734719555839932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  3 - ⌊(1 - (n : ℤ) : ℚ) / 2 - (a (n - 1) : ℚ)⌋

end

end A036572.P5417734719555839932

namespace A036572

/-- `3-floor((1-n)/2-a(n-1))` -/
def P5417734719555839932.Spec : Prop :=
  ∀ n, P5417734719555839932.a n = A036572 (n + 3)

end A036572

/-! ## A036572.P5314212922902958109

`∪[(n+2)*(n+3), (n+2)²]+n-1`
-/

namespace A036572.P5314212922902958109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * (n + 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n : ℤ) + ((n : ℤ) - 1)

end

end A036572.P5314212922902958109

namespace A036572

/-- `∪[(n+2)*(n+3), (n+2)²]+n-1` -/
def P5314212922902958109.Spec : Prop :=
  ∀ n, P5314212922902958109.a n = A036572 (n + 3)

end A036572

/-!
# A036573: Size of maximal triangulation of an n-antiprism with regular polygonal base.

The programs for A036573, the canonical program `A036573.P12277375506103141661` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036573 has offset 3).

The definition of A036573 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036573.P12005700702865372866

`ogf((4-4x^2+x^3)/(1-2x+2x^3-x^4))`
-/

namespace A036573.P12005700702865372866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 0, -4, 1] [1, -2, 0, 2, -1] n

end

end A036573.P12005700702865372866

namespace A036573

/-- `ogf((4-4x^2+x^3)/(1-2x+2x^3-x^4))` -/
def P12005700702865372866.Spec : Prop :=
  ∀ n, P12005700702865372866.a n = A036573 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P12005700702865372866.correct : P12005700702865372866.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A036573, Nat.add_sub_cancel, A036573.P12005700702865372866.a, A036573.P12277375506103141661.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A036573

/-! ## A036573.P8749601925674252355

`floor(((n+3)²+8*(n+3)-16)/4)`
-/

namespace A036573.P8749601925674252355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((n + 3) ^ 2 + 8 * (n + 3) : ℤ) - 16 : ℚ) / 4⌋

end

end A036573.P8749601925674252355

namespace A036573

/-- `floor(((n+3)²+8*(n+3)-16)/4)` -/
def P8749601925674252355.Spec : Prop :=
  ∀ n, P8749601925674252355.a n = A036573 (n + 3)

end A036573

/-! ## A036573.P12277375506103141661

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=4, a(1)=8, a(2)=12, a(3)=17`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036573

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P12277375506103141661.Spec : Prop :=
  ∀ n, P12277375506103141661.a n = A036573 (n + 3)

theorem P12277375506103141661.correct : P12277375506103141661.Spec := by
  intro n
  simp only [A036573, Nat.add_sub_cancel]

end A036573

/-! ## A036573.P2692020253273410260

`1+∑[3+∑[n%2]]`
-/

namespace A036573.P2692020253273410260
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036573.P2692020253273410260

namespace A036573

/-- `1+∑[3+∑[n%2]]` -/
def P2692020253273410260.Spec : Prop :=
  ∀ n, (P2692020253273410260.a n : ℤ) = A036573 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P2692020253273410260.correct : P2692020253273410260.Spec := by
  sequence_tactic Tactics.keepers_merged [A036573] [A036573.P2692020253273410260.f2, A036573.P2692020253273410260.f1, A036573.P2692020253273410260.a, A036573.P12277375506103141661.a] []

end A036573

/-! ## A036573.P7835249031071846640

`∑[∑[and(1, n)]+3]+1`
-/

namespace A036573.P7835249031071846640
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A036573.P7835249031071846640

namespace A036573

/-- `∑[∑[and(1, n)]+3]+1` -/
def P7835249031071846640.Spec : Prop :=
  ∀ n, (P7835249031071846640.a n : ℤ) = A036573 (n + 3)

end A036573

/-! ## A036573.P16208067832087709524

`∑[1+a(n-2)]` with `a(0)=4, a(1)=4, a(2)=4`
-/

namespace A036573.P16208067832087709524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 4, 4] fun n f1 =>
  1 + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036573.P16208067832087709524

namespace A036573

/-- `∑[1+a(n-2)]` -/
def P16208067832087709524.Spec : Prop :=
  ∀ n, (P16208067832087709524.a n : ℤ) = A036573 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P16208067832087709524.correct : P16208067832087709524.Spec := by
  sequence_tactic Tactics.keepers_merged [A036573] [A036573.P16208067832087709524.f1, A036573.P16208067832087709524.a, A036573.P12277375506103141661.a] []

end A036573

/-! ## A036573.P12418642281412700212

`a(n-2)+6+n` with `a(0)=4, a(1)=8`
-/

namespace A036573.P12418642281412700212
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 8] fun n a =>
  a (n - 2) + 6 + n

end

end A036573.P12418642281412700212

namespace A036573

/-- `a(n-2)+6+n` -/
def P12418642281412700212.Spec : Prop :=
  ∀ n, (P12418642281412700212.a n : ℤ) = A036573 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P12418642281412700212.correct : P12418642281412700212.Spec := by
  sequence_tactic Tactics.keepers_merged [A036573] [A036573.P12418642281412700212.a, A036573.P12277375506103141661.a] []

end A036573

/-! ## A036573.P15905732833809646486

`∑[∑[1-a(n-1)]]` with `a(0)=4, a(1)=0, a(2)=0`
-/

namespace A036573.P15905732833809646486
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 0, 0] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036573.P15905732833809646486

namespace A036573

/-- `∑[∑[1-a(n-1)]]` -/
def P15905732833809646486.Spec : Prop :=
  ∀ n, P15905732833809646486.a n = A036573 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P15905732833809646486.correct : P15905732833809646486.Spec := by
  sequence_tactic Tactics.keepers_merged [A036573] [A036573.P15905732833809646486.f2, A036573.P15905732833809646486.f1, A036573.P15905732833809646486.a, A036573.P12277375506103141661.a] []

end A036573

/-! ## A036573.P14529392500184406316

`4-floor((2-n)/2-a(n-1))` with `a(0)=4`
-/

namespace A036573.P14529392500184406316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  4 - ⌊(2 - (n : ℤ) : ℚ) / 2 - (a (n - 1) : ℚ)⌋

end

end A036573.P14529392500184406316

namespace A036573

/-- `4-floor((2-n)/2-a(n-1))` -/
def P14529392500184406316.Spec : Prop :=
  ∀ n, P14529392500184406316.a n = A036573 (n + 3)

end A036573

/-! ## A036573.P8854319511157154978

`∑[A065033(n)+3]`
-/

namespace A036573.P8854319511157154978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036573.P8854319511157154978

namespace A036573

/-- `∑[A065033(n)+3]` -/
def P8854319511157154978.Spec : Prop :=
  ∀ n, P8854319511157154978.a n = A036573 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8854319511157154978.correct : P8854319511157154978.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036573] [A036573.P8854319511157154978.f1, A036573.P8854319511157154978.a, A036573.P12277375506103141661.a] [A065033, A065033.P13150710762287634520.a]

end A036573

/-! ## A036573.P2185101771702132110

`A190091(n+1)+2`
-/

namespace A036573.P2185101771702132110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190091 (n + 1) + 2

end

end A036573.P2185101771702132110

namespace A036573

/-- `A190091(n+1)+2` -/
def P2185101771702132110.Spec : Prop :=
  ∀ n, P2185101771702132110.a n = A036573 (n + 3)

end A036573

/-! ## A036573.P9185434268015255935

`∑[A140106(n+1)+4]`
-/

namespace A036573.P9185434268015255935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (n + 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036573.P9185434268015255935

namespace A036573

/-- `∑[A140106(n+1)+4]` -/
def P9185434268015255935.Spec : Prop :=
  ∀ n, P9185434268015255935.a n = A036573 (n + 3)

end A036573

/-! ## A036573.P13870828870256595447

`A033638(n+1)+3*(n+1)`
-/

namespace A036573.P13870828870256595447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033638 (n + 1) + (3 * (n + 1) : ℤ)

end

end A036573.P13870828870256595447

namespace A036573

/-- `A033638(n+1)+3*(n+1)` -/
def P13870828870256595447.Spec : Prop :=
  ∀ n, P13870828870256595447.a n = A036573 (n + 3)

end A036573

/-! ## A036573.P665323487215908345

`A035104(n)+A010702(n)`
-/

namespace A036573.P665323487215908345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035104 n + A010702 n

end

end A036573.P665323487215908345

namespace A036573

/-- `A035104(n)+A010702(n)` -/
def P665323487215908345.Spec : Prop :=
  ∀ n, P665323487215908345.a n = A036573 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P665323487215908345.correct : P665323487215908345.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036573] [A036573.P665323487215908345.a, A036573.P12277375506103141661.a] [A010702, A010702.P17030898990559455855.a, A035104, A035104.P13366377584109428424.a]

end A036573

/-! ## A036573.P5078108432226306166

`∑[A080513(A028310(n))+2]`
-/

namespace A036573.P5078108432226306166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (A028310 n).toNat + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036573.P5078108432226306166

namespace A036573

/-- `∑[A080513(A028310(n))+2]` -/
def P5078108432226306166.Spec : Prop :=
  ∀ n, P5078108432226306166.a n = A036573 (n + 3)

end A036573

/-! ## A036573.P6972607798730238798

`A078476(n+1)+A040006(n)`
-/

namespace A036573.P6972607798730238798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078476 (n + 1) + A040006 n

end

end A036573.P6972607798730238798

namespace A036573

/-- `A078476(n+1)+A040006(n)` -/
def P6972607798730238798.Spec : Prop :=
  ∀ n, P6972607798730238798.a n = A036573 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6972607798730238798.correct : P6972607798730238798.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036573] [A036573.P6972607798730238798.a, A036573.P12277375506103141661.a] [A040006, A040006.P13128849029103673888.a, A078476, A078476.P15043509866121774640.a]

end A036573

/-! ## A036573.P2866551274410190227

`A290743(n+1)+A016789(n)`
-/

namespace A036573.P2866551274410190227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290743 (n + 1) + A016789 n

end

end A036573.P2866551274410190227

namespace A036573

/-- `A290743(n+1)+A016789(n)` -/
def P2866551274410190227.Spec : Prop :=
  ∀ n, P2866551274410190227.a n = A036573 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2866551274410190227.correct : P2866551274410190227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036573] [A036573.P2866551274410190227.a, A036573.P12277375506103141661.a] [A016789, A016789.P8277564872725303677.a, A290743, A290743.P8327156519044207070.a]

end A036573

/-! ## A036573.P7628729859200332900

`A099776(n+1)-A271937(n)`
-/

namespace A036573.P7628729859200332900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099776 (n + 1) - A271937 n

end

end A036573.P7628729859200332900

namespace A036573

/-- `A099776(n+1)-A271937(n)` -/
def P7628729859200332900.Spec : Prop :=
  ∀ n, P7628729859200332900.a n = A036573 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7628729859200332900.correct : P7628729859200332900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036573] [A036573.P7628729859200332900.a, A036573.P12277375506103141661.a] [A099776, A099776.P2051460282799887681.a, A271937, A271937.P15721437272510489553.a]

end A036573

/-! ## A036573.P14902679482003010562

`A080513(n)+A036572(n+3)`
-/

namespace A036573.P14902679482003010562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 n + A036572 (n + 3)

end

end A036573.P14902679482003010562

namespace A036573

/-- `A080513(n)+A036572(n+3)` -/
def P14902679482003010562.Spec : Prop :=
  ∀ n, P14902679482003010562.a n = A036573 (n + 3)

end A036573

/-! ## A036573.P16828702813087528161

`∑[∑[(A105812(n)+A059841(n))²]]`
-/

namespace A036573.P16828702813087528161
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A105812 n + A059841 n) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036573.P16828702813087528161

namespace A036573

/-- `∑[∑[(A105812(n)+A059841(n))²]]` -/
def P16828702813087528161.Spec : Prop :=
  ∀ n, P16828702813087528161.a n = A036573 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16828702813087528161.correct : P16828702813087528161.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036573] [A036573.P16828702813087528161.f2, A036573.P16828702813087528161.f1, A036573.P16828702813087528161.a, A036573.P12277375506103141661.a] [A059841, A059841.P7264174615531153985.a, A105812, A105812.P7161717771964409208.a]

end A036573

/-!
# A036577: Ternary Thue-Morse sequence: closed under a->abc, b->ac, c->b.

The programs for A036577, the canonical program `A036577.P861720372246105226` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036577 has offset 1).

The definition of A036577 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036577.P861720372246105226

`A029883(n+1)+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A036577

/-- `A029883(n+1)+1` -/
def P861720372246105226.Spec : Prop :=
  ∀ n, P861720372246105226.a n = A036577 (n + 1)

theorem P861720372246105226.correct : P861720372246105226.Spec := by
  intro n
  simp only [A036577, Nat.add_sub_cancel]

end A036577

/-! ## A036577.P13586303303670198682

`A036585(n+1)-1`
-/

namespace A036577.P13586303303670198682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036585 (n + 1) - 1

end

end A036577.P13586303303670198682

namespace A036577

/-- `A036585(n+1)-1` -/
def P13586303303670198682.Spec : Prop :=
  ∀ n, P13586303303670198682.a n = A036577 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13586303303670198682.correct : P13586303303670198682.Spec := by
  intro n
  simp only [A036577, Nat.add_sub_cancel, A036577.P13586303303670198682.a, A036577.P861720372246105226.a, A029883, A029883.P16402799982168113119.a, A036585, A036585.P17220132576541787484.a, A001969, A001969.P9139304774861292784.a, A007413, A007413.P5220170299432131247.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036577

/-! ## A036577.P1511471358471504443

`3-A007413(n+1)`
-/

namespace A036577.P1511471358471504443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A007413 (n + 1)

end

end A036577.P1511471358471504443

namespace A036577

/-- `3-A007413(n+1)` -/
def P1511471358471504443.Spec : Prop :=
  ∀ n, P1511471358471504443.a n = A036577 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1511471358471504443.correct : P1511471358471504443.Spec := by
  intro n
  simp only [A036577, Nat.add_sub_cancel, A036577.P1511471358471504443.a, A036577.P861720372246105226.a, A007413, A007413.P5220170299432131247.a, A029883, A029883.P16402799982168113119.a, A036585, A036585.P17220132576541787484.a, A001969, A001969.P9139304774861292784.a, A010060, A010060.P3080921269106500717.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036577

/-! ## A036577.P3120783418718247658

`1+A010060(n+1)-A010060(n)`
-/

namespace A036577.P3120783418718247658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A010060 (n + 1) - A010060 n

end

end A036577.P3120783418718247658

namespace A036577

/-- `1+A010060(n+1)-A010060(n)` -/
def P3120783418718247658.Spec : Prop :=
  ∀ n, P3120783418718247658.a n = A036577 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3120783418718247658.correct : P3120783418718247658.Spec := by
  intro n
  simp only [A036577, Nat.add_sub_cancel, A036577.P3120783418718247658.a, A036577.P861720372246105226.a, A010060, A010060.P3080921269106500717.a, A029883, A029883.P16402799982168113119.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A007413, A007413.P5220170299432131247.a, A005187, A005187.P3874015513960485494.a, A036585, A036585.P17220132576541787484.a, A001969, A001969.P9139304774861292784.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036577

/-! ## A036577.P4963252712041534431

`A115384(2*(n+1))-A115384(2*(n+1)-2)`
-/

namespace A036577.P4963252712041534431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115384 (2 * (n + 1)) - A115384 (2 * (n + 1) - 2)

end

end A036577.P4963252712041534431

namespace A036577

/-- `A115384(2*(n+1))-A115384(2*(n+1)-2)` -/
def P4963252712041534431.Spec : Prop :=
  ∀ n, P4963252712041534431.a n = A036577 (n + 1)

end A036577

/-! ## A036577.P16766665693133599805

`floor(ratio[2/a(and(n, n-1))])` with `a(0)=1`
-/

namespace A036577.P16766665693133599805
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  2 / f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) / f1 n⌋

end

end A036577.P16766665693133599805

namespace A036577

/-- `floor(ratio[2/a(and(n, n-1))])` -/
def P16766665693133599805.Spec : Prop :=
  ∀ n, P16766665693133599805.a n = A036577 (n + 1)

end A036577

/-! ## A036577.P18020323682046730635

`1-Δ[1-a(and(n, n-1))]` with `a(0)=1`
-/

namespace A036577.P18020323682046730635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  1 - f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A036577.P18020323682046730635

namespace A036577

/-- `1-Δ[1-a(and(n, n-1))]` -/
def P18020323682046730635.Spec : Prop :=
  ∀ n, P18020323682046730635.a n = A036577 (n + 1)

end A036577

/-! ## A036577.P2971736919393997616

`1-Δ[(a(floor(n/2))+n)%2]` with `a(0)=1`
-/

namespace A036577.P2971736919393997616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  (f1 ⌊(n : ℚ) / 2⌋.toNat + n) % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A036577.P2971736919393997616

namespace A036577

/-- `1-Δ[(a(floor(n/2))+n)%2]` -/
def P2971736919393997616.Spec : Prop :=
  ∀ n, P2971736919393997616.a n = A036577 (n + 1)

end A036577

/-! ## A036577.P8026879372865919960

`floor(ratio[gcd(2, val(n*a(n-1), 2))])` with `a(0)=1`
-/

namespace A036577.P8026879372865919960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.gcd 2 (SequenceMachineLib.valuation (n * f1 (n - 1)) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋

end

end A036577.P8026879372865919960

namespace A036577

/-- `floor(ratio[gcd(2, val(n*a(n-1), 2))])` -/
def P8026879372865919960.Spec : Prop :=
  ∀ n, P8026879372865919960.a n = A036577 (n + 1)

end A036577

/-! ## A036577.P17924502937092936795

`A316826(n+1)`
-/

namespace A036577.P17924502937092936795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316826 (n + 1)

end

end A036577.P17924502937092936795

namespace A036577

/-- `A316826(n+1)` -/
def P17924502937092936795.Spec : Prop :=
  ∀ n, P17924502937092936795.a n = A036577 (n + 1)

end A036577

/-! ## A036577.P13748468670775480676

`2-A036580(n)`
-/

namespace A036577.P13748468670775480676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A036580 n

end

end A036577.P13748468670775480676

namespace A036577

/-- `2-A036580(n)` -/
def P13748468670775480676.Spec : Prop :=
  ∀ n, P13748468670775480676.a n = A036577 (n + 1)

end A036577

/-! ## A036577.P13779675366601125705

`floor(ratio[A001285(n)])`
-/

namespace A036577.P13779675366601125705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋

end

end A036577.P13779675366601125705

namespace A036577

/-- `floor(ratio[A001285(n)])` -/
def P13779675366601125705.Spec : Prop :=
  ∀ n, P13779675366601125705.a n = A036577 (n + 1)

end A036577

/-! ## A036577.P7169391900698916822

`Δ[A010060(n)]+1`
-/

namespace A036577.P7169391900698916822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A036577.P7169391900698916822

namespace A036577

/-- `Δ[A010060(n)]+1` -/
def P7169391900698916822.Spec : Prop :=
  ∀ n, P7169391900698916822.a n = A036577 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7169391900698916822.correct : P7169391900698916822.Spec := by
  intro n
  simp only [A036577, Nat.add_sub_cancel, A036577.P7169391900698916822.f1, A036577.P7169391900698916822.a, A036577.P861720372246105226.a, A010060, A010060.P3080921269106500717.a, A029883, A029883.P16402799982168113119.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A007413, A007413.P5220170299432131247.a, A005187, A005187.P3874015513960485494.a, A036585, A036585.P17220132576541787484.a, A001969, A001969.P9139304774861292784.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036577

/-! ## A036577.P10500001006094908418

`1-Δ[A010059(n)]`
-/

namespace A036577.P10500001006094908418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A036577.P10500001006094908418

namespace A036577

/-- `1-Δ[A010059(n)]` -/
def P10500001006094908418.Spec : Prop :=
  ∀ n, P10500001006094908418.a n = A036577 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10500001006094908418.correct : P10500001006094908418.Spec := by
  intro n
  simp only [A036577, Nat.add_sub_cancel, A036577.P10500001006094908418.f1, A036577.P10500001006094908418.a, A036577.P861720372246105226.a, A010059, A010059.P6338678923093357896.a, A029883, A029883.P16402799982168113119.a, A007413, A007413.P5220170299432131247.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A036585, A036585.P17220132576541787484.a, A001969, A001969.P9139304774861292784.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036577

/-! ## A036577.P15913175056147056410

`runs[A268395(n)]-1`
-/

namespace A036577.P15913175056147056410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268395 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) - 1

end

end A036577.P15913175056147056410

namespace A036577

/-- `runs[A268395(n)]-1` -/
def P15913175056147056410.Spec : Prop :=
  ∀ n, P15913175056147056410.a n = A036577 (n + 1)

end A036577

/-! ## A036577.P4653347144110416513

`4-A354384(n+1)`
-/

namespace A036577.P4653347144110416513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A354384 (n + 1)

end

end A036577.P4653347144110416513

namespace A036577

/-- `4-A354384(n+1)` -/
def P4653347144110416513.Spec : Prop :=
  ∀ n, P4653347144110416513.a n = A036577 (n + 1)

end A036577

/-! ## A036577.P12953737643300157320

`A005679(n+1)%3`
-/

namespace A036577.P12953737643300157320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005679 (n + 1)) 3

end

end A036577.P12953737643300157320

namespace A036577

/-- `A005679(n+1)%3` -/
def P12953737643300157320.Spec : Prop :=
  ∀ n, P12953737643300157320.a n = A036577 (n + 1)

end A036577

/-! ## A036577.P12474574866855359104

`A005681(n+1)%3`
-/

namespace A036577.P12474574866855359104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005681 (n + 1)) 3

end

end A036577.P12474574866855359104

namespace A036577

/-- `A005681(n+1)%3` -/
def P12474574866855359104.Spec : Prop :=
  ∀ n, P12474574866855359104.a n = A036577 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12474574866855359104.correct : P12474574866855359104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A036577] [A036577.P12474574866855359104.a, A036577.P861720372246105226.a] [A005681, A005681.P11362584673414120459.a, A029883, A029883.P16402799982168113119.a, A007413, A007413.P5220170299432131247.a, A010060, A010060.P3080921269106500717.a, A268676, A268676.P8159254776456483871.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A036585, A036585.P17220132576541787484.a, A106400, A106400.P11201390576172776043.a, A001969, A001969.P9139304774861292784.a, A005187, A005187.P3874015513960485494.a]

end A036577

/-! ## A036577.P4513155752351415540

`A316344(n)+A159075(n)`
-/

namespace A036577.P4513155752351415540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316344 n + A159075 n

end

end A036577.P4513155752351415540

namespace A036577

/-- `A316344(n)+A159075(n)` -/
def P4513155752351415540.Spec : Prop :=
  ∀ n, P4513155752351415540.a n = A036577 (n + 1)

end A036577

/-!
# A036578: Ternary Thue-Morse sequence: closed under a->abc, b->ac, c->b.

The programs for A036578, the canonical program `A036578.P17041184954175712032` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036578 has offset 0).

The definition of A036578 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A036578.P5336810695215219686

`(2-char[xor(n, 2*n)])*xor(n, n+1)%3`
-/

namespace A036578.P5336810695215219686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * ((Nat.xor n (n + 1) % 3 : ℕ) : ℤ)

end

end A036578.P5336810695215219686

namespace A036578

/-- `(2-char[xor(n, 2*n)])*xor(n, n+1)%3` -/
def P5336810695215219686.Spec : Prop :=
  ∀ n, P5336810695215219686.a n = A036578 n

end A036578

/-! ## A036578.P14128015555591707253

`(1-val(n+1, 2)%2)*gcd(2, ∑[val(n+1, 2)+1])`
-/

namespace A036578.P14128015555591707253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((SequenceMachineLib.valuation (n + 1) 2 % 2 : ℕ) : ℤ)) * (Nat.gcd 2 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A036578.P14128015555591707253

namespace A036578

/-- `(1-val(n+1, 2)%2)*gcd(2, ∑[val(n+1, 2)+1])` -/
def P14128015555591707253.Spec : Prop :=
  ∀ n, P14128015555591707253.a n = A036578 n

end A036578

/-! ## A036578.P3818974284108947403

`((xor(n, n+1)+3)*2^(n-∑[val(n+1, 2)]))%3`
-/

namespace A036578.P3818974284108947403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((Nat.xor n (n + 1) + 3 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))) 3

end

end A036578.P3818974284108947403

namespace A036578

/-- `((xor(n, n+1)+3)*2^(n-∑[val(n+1, 2)]))%3` -/
def P3818974284108947403.Spec : Prop :=
  ∀ n, P3818974284108947403.a n = A036578 n

end A036578

/-! ## A036578.P12066827025158560642

`2-A036579(n)`
-/

namespace A036578.P12066827025158560642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A036579 n

end

end A036578.P12066827025158560642

namespace A036578

/-- `2-A036579(n)` -/
def P12066827025158560642.Spec : Prop :=
  ∀ n, P12066827025158560642.a n = A036578 n

/-- Found by the tactic `unfold_references`. -/
theorem P12066827025158560642.correct : P12066827025158560642.Spec := by
  intro n
  simp only [A036578, Nat.add_sub_cancel, A036578.P12066827025158560642.a, A036578.P17041184954175712032.a, A005679, A005679.P11330707442932993347.f1, A005679.P11330707442932993347.a, A036579, A036579.P9011421768844623426.a, A000032, A000032.P8352177345629330861.a, A010059, A010059.P6338678923093357896.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036578

/-! ## A036578.P7971961823748861677

`3-A036582(n)`
-/

namespace A036578.P7971961823748861677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A036582 n

end

end A036578.P7971961823748861677

namespace A036578

/-- `3-A036582(n)` -/
def P7971961823748861677.Spec : Prop :=
  ∀ n, P7971961823748861677.a n = A036578 n

/-- Found by the tactic `unfold_references`. -/
theorem P7971961823748861677.correct : P7971961823748861677.Spec := by
  intro n
  simp only [A036578, Nat.add_sub_cancel, A036578.P7971961823748861677.a, A036578.P17041184954175712032.a, A005679, A005679.P11330707442932993347.f1, A005679.P11330707442932993347.a, A036582, A036582.P18337015569781502361.a, A000032, A000032.P8352177345629330861.a, A010059, A010059.P6338678923093357896.a, A036579, A036579.P9011421768844623426.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036578

/-! ## A036578.P18084744745606101946

`A036583(n)%3`
-/

namespace A036578.P18084744745606101946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036583 n) 3

end

end A036578.P18084744745606101946

namespace A036578

/-- `A036583(n)%3` -/
def P18084744745606101946.Spec : Prop :=
  ∀ n, P18084744745606101946.a n = A036578 n

end A036578

/-! ## A036578.P13738124400433776393

`A245188(n)%3`
-/

namespace A036578.P13738124400433776393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A245188 n) 3

end

end A036578.P13738124400433776393

namespace A036578

/-- `A245188(n)%3` -/
def P13738124400433776393.Spec : Prop :=
  ∀ n, P13738124400433776393.a n = A036578 n

end A036578

/-! ## A036578.P5228208727991915275

`C(2, A036581(n)²)`
-/

namespace A036578.P5228208727991915275
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A036581 n ^ 2).toNat

end

end A036578.P5228208727991915275

namespace A036578

/-- `C(2, A036581(n)²)` -/
def P5228208727991915275.Spec : Prop :=
  ∀ n, (P5228208727991915275.a n : ℤ) = A036578 n

end A036578

/-! ## A036578.P8998451401764360483

`a(A036580(n))` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A036578.P8998451401764360483
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  a (A036580 n).toNat

end

end A036578.P8998451401764360483

namespace A036578

/-- `a(A036580(n))` -/
def P8998451401764360483.Spec : Prop :=
  ∀ n, (P8998451401764360483.a n : ℤ) = A036578 n

end A036578

/-! ## A036578.P17041184954175712032

`A005679(n+1)-1`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A036578

/-- `A005679(n+1)-1` -/
def P17041184954175712032.Spec : Prop :=
  ∀ n, P17041184954175712032.a n = A036578 n

theorem P17041184954175712032.correct : P17041184954175712032.Spec := by
  intro n
  simp only [A036578]

end A036578

/-! ## A036578.P6012920362633942178

`A361145(n+1)%3`
-/

namespace A036578.P6012920362633942178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A361145 (n + 1)) 3

end

end A036578.P6012920362633942178

namespace A036578

/-- `A361145(n+1)%3` -/
def P6012920362633942178.Spec : Prop :=
  ∀ n, P6012920362633942178.a n = A036578 n

end A036578

/-! ## A036578.P593901166237745276

`val(A354384(n+1), 2)`
-/

namespace A036578.P593901166237745276
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A354384 (n + 1)).toNat 2

end

end A036578.P593901166237745276

namespace A036578

/-- `val(A354384(n+1), 2)` -/
def P593901166237745276.Spec : Prop :=
  ∀ n, (P593901166237745276.a n : ℤ) = A036578 n

end A036578

/-! ## A036578.P15940126515070041580

`C(2, (3-A036584(n))²)`
-/

namespace A036578.P15940126515070041580
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 ((3 - A036584 n) ^ 2).toNat

end

end A036578.P15940126515070041580

namespace A036578

/-- `C(2, (3-A036584(n))²)` -/
def P15940126515070041580.Spec : Prop :=
  ∀ n, (P15940126515070041580.a n : ℤ) = A036578 n

end A036578

/-! ## A036578.P17381881730019950499

`(A036585(n+1)+1)%3`
-/

namespace A036578.P17381881730019950499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036585 (n + 1) + 1) 3

end

end A036578.P17381881730019950499

namespace A036578

/-- `(A036585(n+1)+1)%3` -/
def P17381881730019950499.Spec : Prop :=
  ∀ n, P17381881730019950499.a n = A036578 n

end A036578

/-! ## A036578.P12406505883518946780

`(A036577(n+1)+2)%3`
-/

namespace A036578.P12406505883518946780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036577 (n + 1) + 2) 3

end

end A036578.P12406505883518946780

namespace A036578

/-- `(A036577(n+1)+2)%3` -/
def P12406505883518946780.Spec : Prop :=
  ∀ n, P12406505883518946780.a n = A036578 n

end A036578

/-! ## A036578.P13161799768941608807

`2-A007413(n+1)%3`
-/

namespace A036578.P13161799768941608807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - Int.tmod (A007413 (n + 1)) 3

end

end A036578.P13161799768941608807

namespace A036578

/-- `2-A007413(n+1)%3` -/
def P13161799768941608807.Spec : Prop :=
  ∀ n, P13161799768941608807.a n = A036578 n

end A036578

/-! ## A036578.P3408819907620589382

`A080425(A233775(n+1))`
-/

namespace A036578.P3408819907620589382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080425 (A233775 (n + 1)).toNat

end

end A036578.P3408819907620589382

namespace A036578

/-- `A080425(A233775(n+1))` -/
def P3408819907620589382.Spec : Prop :=
  ∀ n, P3408819907620589382.a n = A036578 n

end A036578

/-! ## A036578.P17075671020582175881

`A036586(a(A036586(n)))` with `a(0)=1`
-/

namespace A036578.P17075671020582175881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A036586 (a (A036586 n).toNat).toNat

end

end A036578.P17075671020582175881

namespace A036578

/-- `A036586(a(A036586(n)))` -/
def P17075671020582175881.Spec : Prop :=
  ∀ n, P17075671020582175881.a n = A036578 n

end A036578

/-! ## A036578.P5954278241036716458

`A289813(2-Δ[A010060(n)])`
-/

namespace A036578.P5954278241036716458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289813 (2 - (f1 (n + 1) - f1 n)).toNat

end

end A036578.P5954278241036716458

namespace A036578

/-- `A289813(2-Δ[A010060(n)])` -/
def P5954278241036716458.Spec : Prop :=
  ∀ n, P5954278241036716458.a n = A036578 n

end A036578

/-!
# A036579: Ternary Thue-Morse sequence: closed under a->abc, b->ac, c->b.

The programs for A036579, the canonical program `A036579.P9011421768844623426` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036579 has offset 0).

The definition of A036579 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A036579.P8034144731693232841

`Δ[comp[xor(2*n, n)]]%3`
-/

namespace A036579.P8034144731693232841
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) 3

end

end A036579.P8034144731693232841

namespace A036579

/-- `Δ[comp[xor(2*n, n)]]%3` -/
def P8034144731693232841.Spec : Prop :=
  ∀ n, P8034144731693232841.a n = A036579 n

end A036579

/-! ## A036579.P16814097852565892279

`2-(2-char[xor(n, 2*n)])*xor(n, n+1)%3`
-/

namespace A036579.P16814097852565892279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * ((Nat.xor n (n + 1) % 3 : ℕ) : ℤ)

end

end A036579.P16814097852565892279

namespace A036579

/-- `2-(2-char[xor(n, 2*n)])*xor(n, n+1)%3` -/
def P16814097852565892279.Spec : Prop :=
  ∀ n, P16814097852565892279.a n = A036579 n

end A036579

/-! ## A036579.P15718216583360582959

`2-((xor(n, n+1)+3)*2^(n-∑[val(n+1, 2)]))%3`
-/

namespace A036579.P15718216583360582959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - Int.tmod (SequenceMachineLib.roundAway ((Nat.xor n (n + 1) + 3 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))) 3

end

end A036579.P15718216583360582959

namespace A036579

/-- `2-((xor(n, n+1)+3)*2^(n-∑[val(n+1, 2)]))%3` -/
def P15718216583360582959.Spec : Prop :=
  ∀ n, P15718216583360582959.a n = A036579 n

end A036579

/-! ## A036579.P10297778737937346523

`A036582(n)-1`
-/

namespace A036579.P10297778737937346523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036582 n - 1

end

end A036579.P10297778737937346523

namespace A036579

/-- `A036582(n)-1` -/
def P10297778737937346523.Spec : Prop :=
  ∀ n, P10297778737937346523.a n = A036579 n

/-- Found by the tactic `unfold_references`. -/
theorem P10297778737937346523.correct : P10297778737937346523.Spec := by
  intro n
  simp only [A036579, Nat.add_sub_cancel, A036579.P10297778737937346523.a, A036579.P9011421768844623426.a, A036578, A036578.P17041184954175712032.a, A036582, A036582.P18337015569781502361.a, A005679, A005679.P11330707442932993347.f1, A005679.P11330707442932993347.a, A000032, A000032.P8352177345629330861.a, A010059, A010059.P6338678923093357896.a, A010060, A010060.P3080921269106500717.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036579

/-! ## A036579.P9011421768844623426

`2-A036578(n)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A036579

/-- `2-A036578(n)` -/
def P9011421768844623426.Spec : Prop :=
  ∀ n, P9011421768844623426.a n = A036579 n

theorem P9011421768844623426.correct : P9011421768844623426.Spec := by
  intro n
  simp only [A036579]

end A036579

/-! ## A036579.P4029288891005367156

`C(2, A036580(n)²)`
-/

namespace A036579.P4029288891005367156
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A036580 n ^ 2).toNat

end

end A036579.P4029288891005367156

namespace A036579

/-- `C(2, A036580(n)²)` -/
def P4029288891005367156.Spec : Prop :=
  ∀ n, (P4029288891005367156.a n : ℤ) = A036579 n

end A036579

/-! ## A036579.P1808765441425414915

`ceil(acot(Δ[A001285(n)]))`
-/

namespace A036579.P1808765441425414915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (f1 (n + 1) - f1 n : ℝ)⌉

end

end A036579.P1808765441425414915

namespace A036579

/-- `ceil(acot(Δ[A001285(n)]))` -/
def P1808765441425414915.Spec : Prop :=
  ∀ n, P1808765441425414915.a n = A036579 n

end A036579

/-! ## A036579.P10666122296099990479

`ceil(acot(Δ[A010060(n)]))`
-/

namespace A036579.P10666122296099990479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (f1 (n + 1) - f1 n : ℝ)⌉

end

end A036579.P10666122296099990479

namespace A036579

/-- `ceil(acot(Δ[A010060(n)]))` -/
def P10666122296099990479.Spec : Prop :=
  ∀ n, P10666122296099990479.a n = A036579 n

end A036579

/-! ## A036579.P10075275991287627572

`3-A005679(n+1)`
-/

namespace A036579.P10075275991287627572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A005679 (n + 1)

end

end A036579.P10075275991287627572

namespace A036579

/-- `3-A005679(n+1)` -/
def P10075275991287627572.Spec : Prop :=
  ∀ n, P10075275991287627572.a n = A036579 n

/-- Found by the tactic `unfold_references`. -/
theorem P10075275991287627572.correct : P10075275991287627572.Spec := by
  intro n
  simp only [A036579, Nat.add_sub_cancel, A036579.P10075275991287627572.a, A036579.P9011421768844623426.a, A005679, A005679.P11330707442932993347.f1, A005679.P11330707442932993347.a, A036578, A036578.P17041184954175712032.a, A000032, A000032.P8352177345629330861.a, A010059, A010059.P6338678923093357896.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036579

/-! ## A036579.P15212593653442628492

`A007413(n+1)%3`
-/

namespace A036579.P15212593653442628492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007413 (n + 1)) 3

end

end A036579.P15212593653442628492

namespace A036579

/-- `A007413(n+1)%3` -/
def P15212593653442628492.Spec : Prop :=
  ∀ n, P15212593653442628492.a n = A036579 n

end A036579

/-! ## A036579.P17554760402496867060

`2-a(A036581(n))` with `a(0)=1, a(1)=2`
-/

namespace A036579.P17554760402496867060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 - a (A036581 n).toNat

end

end A036579.P17554760402496867060

namespace A036579

/-- `2-a(A036581(n))` -/
def P17554760402496867060.Spec : Prop :=
  ∀ n, P17554760402496867060.a n = A036579 n

end A036579

/-! ## A036579.P778281281006397966

`a(a(A036586(n)))` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A036579.P778281281006397966
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 0] fun n a =>
  a (a (A036586 n).toNat)

end

end A036579.P778281281006397966

namespace A036579

/-- `a(a(A036586(n)))` -/
def P778281281006397966.Spec : Prop :=
  ∀ n, (P778281281006397966.a n : ℤ) = A036579 n

end A036579

/-! ## A036579.P1532346717674914581

`Δ[A000069(n+1)]%3`
-/

namespace A036579.P1532346717674914581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 3

end

end A036579.P1532346717674914581

namespace A036579

/-- `Δ[A000069(n+1)]%3` -/
def P1532346717674914581.Spec : Prop :=
  ∀ n, P1532346717674914581.a n = A036579 n

end A036579

/-! ## A036579.P5851956167296378320

`ceil(acot(Δ[A000120(n)%2]))`
-/

namespace A036579.P5851956167296378320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (f1 (n + 1) - f1 n : ℝ)⌉

end

end A036579.P5851956167296378320

namespace A036579

/-- `ceil(acot(Δ[A000120(n)%2]))` -/
def P5851956167296378320.Spec : Prop :=
  ∀ n, P5851956167296378320.a n = A036579 n

end A036579

/-! ## A036579.P4642502562180561663

`2-val(A354384(n+1), 2)`
-/

namespace A036579.P4642502562180561663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (SequenceMachineLib.valuation (A354384 (n + 1)).toNat 2 : ℤ)

end

end A036579.P4642502562180561663

namespace A036579

/-- `2-val(A354384(n+1), 2)` -/
def P4642502562180561663.Spec : Prop :=
  ∀ n, P4642502562180561663.a n = A036579 n

end A036579

/-! ## A036579.P7208454537502592935

`C(2, (3-A036585(n+1))²)`
-/

namespace A036579.P7208454537502592935
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 ((3 - A036585 (n + 1)) ^ 2).toNat

end

end A036579.P7208454537502592935

namespace A036579

/-- `C(2, (3-A036585(n+1))²)` -/
def P7208454537502592935.Spec : Prop :=
  ∀ n, (P7208454537502592935.a n : ℤ) = A036579 n

end A036579

/-! ## A036579.P3372548675637690958

`A036583(n)-A036580(n)`
-/

namespace A036579.P3372548675637690958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036583 n - A036580 n

end

end A036579.P3372548675637690958

namespace A036579

/-- `A036583(n)-A036580(n)` -/
def P3372548675637690958.Spec : Prop :=
  ∀ n, P3372548675637690958.a n = A036579 n

end A036579

/-! ## A036579.P1185183812533654762

`A001513(n)%A036582(n)`
-/

namespace A036579.P1185183812533654762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001513 n) (A036582 n)

end

end A036579.P1185183812533654762

namespace A036579

/-- `A001513(n)%A036582(n)` -/
def P1185183812533654762.Spec : Prop :=
  ∀ n, P1185183812533654762.a n = A036579 n

end A036579

/-! ## A036579.P432616741326854584

`A001538(n)%A036582(n)`
-/

namespace A036579.P432616741326854584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001538 n) (A036582 n)

end

end A036579.P432616741326854584

namespace A036579

/-- `A001538(n)%A036582(n)` -/
def P432616741326854584.Spec : Prop :=
  ∀ n, P432616741326854584.a n = A036579 n

end A036579

/-!
# A036580: Ternary Thue-Morse sequence: closed under a->abc, b->ac, c->b.

The programs for A036580, the canonical program `A036580.P11850950840423485464` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036580 has offset 0).

The definition of A036580 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A036580.P18193924537975047246

`1+Δ[char[xor(2*n, n)]]`
-/

namespace A036580.P18193924537975047246
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A036580.P18193924537975047246

namespace A036580

/-- `1+Δ[char[xor(2*n, n)]]` -/
def P18193924537975047246.Spec : Prop :=
  ∀ n, P18193924537975047246.a n = A036580 n

end A036580

/-! ## A036580.P544089150851203409

`Δ[comp[xor(2*n, n)]]-1`
-/

namespace A036580.P544089150851203409
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A036580.P544089150851203409

namespace A036580

/-- `Δ[comp[xor(2*n, n)]]-1` -/
def P544089150851203409.Spec : Prop :=
  ∀ n, P544089150851203409.a n = A036580 n

end A036580

/-! ## A036580.P620021871702233710

`17%Δ[comp[xor(2*n, n)]]`
-/

namespace A036580.P620021871702233710
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 17 ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A036580.P620021871702233710

namespace A036580

/-- `17%Δ[comp[xor(2*n, n)]]` -/
def P620021871702233710.Spec : Prop :=
  ∀ n, P620021871702233710.a n = A036580 n

end A036580

/-! ## A036580.P15491512866706743190

`Δ[ceil(comp[xor(n, 2*n)]/2)]`
-/

namespace A036580.P15491512866706743190
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A036580.P15491512866706743190

namespace A036580

/-- `Δ[ceil(comp[xor(n, 2*n)]/2)]` -/
def P15491512866706743190.Spec : Prop :=
  ∀ n, P15491512866706743190.a n = A036580 n

end A036580

/-! ## A036580.P1219941327463747941

`C(2, Δ[comp[xor(1+2*n, n)]])`
-/

namespace A036580.P1219941327463747941
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (1 + 2 * n) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A036580.P1219941327463747941

namespace A036580

/-- `C(2, Δ[comp[xor(1+2*n, n)]])` -/
def P1219941327463747941.Spec : Prop :=
  ∀ n, (P1219941327463747941.a n : ℤ) = A036580 n

end A036580

/-! ## A036580.P9625341468479307710

`1-Δ[xor(1, char[xor(n, 2*n)])]`
-/

namespace A036580.P9625341468479307710
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A036580.P9625341468479307710

namespace A036580

/-- `1-Δ[xor(1, char[xor(n, 2*n)])]` -/
def P9625341468479307710.Spec : Prop :=
  ∀ n, P9625341468479307710.a n = A036580 n

end A036580

/-! ## A036580.P13144913587038609168

`xor(3, Δ[comp[xor(2*n+1, n)]])`
-/

namespace A036580.P13144913587038609168
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n + 1) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A036580.P13144913587038609168

namespace A036580

/-- `xor(3, Δ[comp[xor(2*n+1, n)]])` -/
def P13144913587038609168.Spec : Prop :=
  ∀ n, P13144913587038609168.a n = A036580 n

end A036580

/-! ## A036580.P11850950840423485464

`Δ[1-a(and(n, n-1))]+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A036580

/-- `Δ[1-a(and(n, n-1))]+1` -/
def P11850950840423485464.Spec : Prop :=
  ∀ n, P11850950840423485464.a n = A036580 n

theorem P11850950840423485464.correct : P11850950840423485464.Spec := by
  intro n
  simp only [A036580]

end A036580

/-! ## A036580.P9844076820349653305

`1-Δ[3-a(and(n, n-1))]` with `a(0)=1`
-/

namespace A036580.P9844076820349653305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  3 - f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A036580.P9844076820349653305

namespace A036580

/-- `1-Δ[3-a(and(n, n-1))]` -/
def P9844076820349653305.Spec : Prop :=
  ∀ n, P9844076820349653305.a n = A036580 n

end A036580

/-! ## A036580.P12189954475438405402

`floor(ratio[2/a(and(n, n-1))])` with `a(0)=2, a(1)=1`
-/

namespace A036580.P12189954475438405402
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  2 / f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) / f1 n⌋

end

end A036580.P12189954475438405402

namespace A036580

/-- `floor(ratio[2/a(and(n, n-1))])` -/
def P12189954475438405402.Spec : Prop :=
  ∀ n, P12189954475438405402.a n = A036580 n

end A036580

/-! ## A036580.P6095722263578422452

`Δ[(a(floor(n/2))+n)%2]+1` with `a(0)=1`
-/

namespace A036580.P6095722263578422452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  (f1 ⌊(n : ℚ) / 2⌋.toNat + n) % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1

end

end A036580.P6095722263578422452

namespace A036580

/-- `Δ[(a(floor(n/2))+n)%2]+1` -/
def P6095722263578422452.Spec : Prop :=
  ∀ n, P6095722263578422452.a n = A036580 n

end A036580

/-! ## A036580.P3711477865856804856

`1-Δ[gcd(2, val(n*a(n-1), 2))]` with `a(0)=1`
-/

namespace A036580.P3711477865856804856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.gcd 2 (SequenceMachineLib.valuation (n * f1 (n - 1)) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A036580.P3711477865856804856

namespace A036580

/-- `1-Δ[gcd(2, val(n*a(n-1), 2))]` -/
def P3711477865856804856.Spec : Prop :=
  ∀ n, P3711477865856804856.a n = A036580 n

end A036580

/-! ## A036580.P5557234661235048116

`(a(floor((n-1)/2))+a(n-1)+1)%4` with `a(0)=0`
-/

namespace A036580.P5557234661235048116
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (a ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat + (a (n - 1) + 1)) % 4

end

end A036580.P5557234661235048116

namespace A036580

/-- `(a(floor((n-1)/2))+a(n-1)+1)%4` -/
def P5557234661235048116.Spec : Prop :=
  ∀ n, (P5557234661235048116.a n : ℤ) = A036580 n

end A036580

/-! ## A036580.P6711335473799210250

`and(3, a(floor((n-1)/2))+a(n-1)+1)` with `a(0)=0`
-/

namespace A036580.P6711335473799210250
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.land 3 (a ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat + (a (n - 1) + 1))

end

end A036580.P6711335473799210250

namespace A036580

/-- `and(3, a(floor((n-1)/2))+a(n-1)+1)` -/
def P6711335473799210250.Spec : Prop :=
  ∀ n, (P6711335473799210250.a n : ℤ) = A036580 n

end A036580

/-! ## A036580.P4283965868124598536

`A036584(n)%3`
-/

namespace A036580.P4283965868124598536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036584 n) 3

end

end A036580.P4283965868124598536

namespace A036580

/-- `A036584(n)%3` -/
def P4283965868124598536.Spec : Prop :=
  ∀ n, P4283965868124598536.a n = A036580 n

end A036580

/-! ## A036580.P8153239327799030849

`Δ[A010059(n)]+1`
-/

namespace A036580.P8153239327799030849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A036580.P8153239327799030849

namespace A036580

/-- `Δ[A010059(n)]+1` -/
def P8153239327799030849.Spec : Prop :=
  ∀ n, P8153239327799030849.a n = A036580 n

end A036580

/-! ## A036580.P12481867504964239191

`1-Δ[A001285(n)]`
-/

namespace A036580.P12481867504964239191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A036580.P12481867504964239191

namespace A036580

/-- `1-Δ[A001285(n)]` -/
def P12481867504964239191.Spec : Prop :=
  ∀ n, P12481867504964239191.a n = A036580 n

end A036580

/-! ## A036580.P1107548941972255004

`1-Δ[A010060(n)]`
-/

namespace A036580.P1107548941972255004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A036580.P1107548941972255004

namespace A036580

/-- `1-Δ[A010060(n)]` -/
def P1107548941972255004.Spec : Prop :=
  ∀ n, P1107548941972255004.a n = A036580 n

end A036580

/-! ## A036580.P7256928731975834430

`A007413(n+1)-1`
-/

namespace A036580.P7256928731975834430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007413 (n + 1) - 1

end

end A036580.P7256928731975834430

namespace A036580

/-- `A007413(n+1)-1` -/
def P7256928731975834430.Spec : Prop :=
  ∀ n, P7256928731975834430.a n = A036580 n

end A036580

/-!
# A036581: Ternary Thue-Morse sequence: closed under a->abc, b->ac, c->b.

The programs for A036581, the canonical program `A036581.P16384260264226216548` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036581 has offset 0).

The definition of A036581 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A036581.P12408594885552672900

`Δ[comp[xor(1+2*n, n)]]%3`
-/

namespace A036581.P12408594885552672900
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (1 + 2 * n) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) 3

end

end A036581.P12408594885552672900

namespace A036581

/-- `Δ[comp[xor(1+2*n, n)]]%3` -/
def P12408594885552672900.Spec : Prop :=
  ∀ n, P12408594885552672900.a n = A036581 n

end A036581

/-! ## A036581.P17305602658051669543

`a(1-Δ[1-a(and(n, n-1))])` with `a(0)=0, a(1)=2, a(2)=1`
-/

namespace A036581.P17305602658051669543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 1] fun n f1 =>
  1 - f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 1] fun n a =>
  a (1 - (f1 (n + 1) - f1 n)).toNat

end

end A036581.P17305602658051669543

namespace A036581

/-- `a(1-Δ[1-a(and(n, n-1))])` -/
def P17305602658051669543.Spec : Prop :=
  ∀ n, (P17305602658051669543.a n : ℤ) = A036581 n

end A036581

/-! ## A036581.P8814023520112409756

`A036583(n)-1`
-/

namespace A036581.P8814023520112409756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036583 n - 1

end

end A036581.P8814023520112409756

namespace A036581

/-- `A036583(n)-1` -/
def P8814023520112409756.Spec : Prop :=
  ∀ n, P8814023520112409756.a n = A036581 n

/-- Found by the tactic `unfold_references`. -/
theorem P8814023520112409756.correct : P8814023520112409756.Spec := by
  intro n
  simp only [A036581, Nat.add_sub_cancel, A036581.P8814023520112409756.a, A036581.P16384260264226216548.a, A036580, A036580.P11850950840423485464.f1, A036580.P11850950840423485464.a, A036583, A036583.P6799421790634942612.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036581

/-! ## A036581.P9640463751815227045

`2-A036586(n)`
-/

namespace A036581.P9640463751815227045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A036586 n

end

end A036581.P9640463751815227045

namespace A036581

/-- `2-A036586(n)` -/
def P9640463751815227045.Spec : Prop :=
  ∀ n, P9640463751815227045.a n = A036581 n

/-- Found by the tactic `unfold_references`. -/
theorem P9640463751815227045.correct : P9640463751815227045.Spec := by
  intro n
  simp only [A036581, Nat.add_sub_cancel, A036581.P9640463751815227045.a, A036581.P16384260264226216548.a, A036580, A036580.P11850950840423485464.f1, A036580.P11850950840423485464.a, A036586, A036586.P6008186881590982081.a, A036584, A036584.P6783415784682243525.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036581

/-! ## A036581.P299351352275013771

`3-A036584(n)`
-/

namespace A036581.P299351352275013771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A036584 n

end

end A036581.P299351352275013771

namespace A036581

/-- `3-A036584(n)` -/
def P299351352275013771.Spec : Prop :=
  ∀ n, P299351352275013771.a n = A036581 n

/-- Found by the tactic `unfold_references`. -/
theorem P299351352275013771.correct : P299351352275013771.Spec := by
  intro n
  simp only [A036581, Nat.add_sub_cancel, A036581.P299351352275013771.a, A036581.P16384260264226216548.a, A036580, A036580.P11850950840423485464.f1, A036580.P11850950840423485464.a, A036584, A036584.P6783415784682243525.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036581

/-! ## A036581.P13993358063567083681

`runs[A268395(n)]%3`
-/

namespace A036581.P13993358063567083681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268395 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n) % 3

end

end A036581.P13993358063567083681

namespace A036581

/-- `runs[A268395(n)]%3` -/
def P13993358063567083681.Spec : Prop :=
  ∀ n, (P13993358063567083681.a n : ℤ) = A036581 n

end A036581

/-! ## A036581.P16384260264226216548

`a(A036580(n))` with `a(0)=0, a(1)=2, a(2)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A036581

/-- `a(A036580(n))` -/
def P16384260264226216548.Spec : Prop :=
  ∀ n, (P16384260264226216548.a n : ℤ) = A036581 n

theorem P16384260264226216548.correct : P16384260264226216548.Spec := by
  intro n
  simp only [A036581]

end A036581

/-! ## A036581.P10064622925224843893

`A036585(n+1)%3`
-/

namespace A036581.P10064622925224843893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036585 (n + 1)) 3

end

end A036581.P10064622925224843893

namespace A036581

/-- `A036585(n+1)%3` -/
def P10064622925224843893.Spec : Prop :=
  ∀ n, P10064622925224843893.a n = A036581 n

end A036581

/-! ## A036581.P12494617960501599111

`C(2, A316826(n+1)²)`
-/

namespace A036581.P12494617960501599111
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A316826 (n + 1) ^ 2).toNat

end

end A036581.P12494617960501599111

namespace A036581

/-- `C(2, A316826(n+1)²)` -/
def P12494617960501599111.Spec : Prop :=
  ∀ n, (P12494617960501599111.a n : ℤ) = A036581 n

end A036581

/-! ## A036581.P3790316301562499706

`10%A007413(n+1)²`
-/

namespace A036581.P3790316301562499706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 10 (A007413 (n + 1) ^ 2)

end

end A036581.P3790316301562499706

namespace A036581

/-- `10%A007413(n+1)²` -/
def P3790316301562499706.Spec : Prop :=
  ∀ n, P3790316301562499706.a n = A036581 n

end A036581

/-! ## A036581.P10337586631778972611

`ceil(acot(Δ[2/A001285(n)]))`
-/

namespace A036581.P10337586631778972611
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A001285 n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (f1 (n + 1) - f1 n : ℝ)⌉

end

end A036581.P10337586631778972611

namespace A036581

/-- `ceil(acot(Δ[2/A001285(n)]))` -/
def P10337586631778972611.Spec : Prop :=
  ∀ n, P10337586631778972611.a n = A036581 n

end A036581

/-! ## A036581.P4991520911935007450

`(Δ[A000120(n)%2]+2)%3`
-/

namespace A036581.P4991520911935007450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n + 2) 3

end

end A036581.P4991520911935007450

namespace A036581

/-- `(Δ[A000120(n)%2]+2)%3` -/
def P4991520911935007450.Spec : Prop :=
  ∀ n, P4991520911935007450.a n = A036581 n

end A036581

/-! ## A036581.P16491206176821266166

`A001513(n)%A036583(n)`
-/

namespace A036581.P16491206176821266166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001513 n) (A036583 n)

end

end A036581.P16491206176821266166

namespace A036581

/-- `A001513(n)%A036583(n)` -/
def P16491206176821266166.Spec : Prop :=
  ∀ n, P16491206176821266166.a n = A036581 n

end A036581

/-! ## A036581.P17500000953293906589

`A001538(n)%A036583(n)`
-/

namespace A036581.P17500000953293906589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001538 n) (A036583 n)

end

end A036581.P17500000953293906589

namespace A036581

/-- `A001538(n)%A036583(n)` -/
def P17500000953293906589.Spec : Prop :=
  ∀ n, P17500000953293906589.a n = A036581 n

end A036581

/-! ## A036581.P12100774933983447445

`A002148(n)%A036583(n)`
-/

namespace A036581.P12100774933983447445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002148 n) (A036583 n)

end

end A036581.P12100774933983447445

namespace A036581

/-- `A002148(n)%A036583(n)` -/
def P12100774933983447445.Spec : Prop :=
  ∀ n, P12100774933983447445.a n = A036581 n

end A036581

/-! ## A036581.P11708843394095205671

`A004538(n)%A036583(n)`
-/

namespace A036581.P11708843394095205671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004538 n) (A036583 n)

end

end A036581.P11708843394095205671

namespace A036581

/-- `A004538(n)%A036583(n)` -/
def P11708843394095205671.Spec : Prop :=
  ∀ n, P11708843394095205671.a n = A036581 n

end A036581

/-! ## A036581.P10576726940809124050

`A010686(n)%A036583(n)`
-/

namespace A036581.P10576726940809124050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A010686 n) (A036583 n)

end

end A036581.P10576726940809124050

namespace A036581

/-- `A010686(n)%A036583(n)` -/
def P10576726940809124050.Spec : Prop :=
  ∀ n, P10576726940809124050.a n = A036581 n

end A036581

/-! ## A036581.P16408122283449949682

`A010703(n)%A036583(n)`
-/

namespace A036581.P16408122283449949682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A010703 n) (A036583 n)

end

end A036581.P16408122283449949682

namespace A036581

/-- `A010703(n)%A036583(n)` -/
def P16408122283449949682.Spec : Prop :=
  ∀ n, P16408122283449949682.a n = A036581 n

end A036581

/-! ## A036581.P5149332918335385472

`A016969(n)%A036583(n)`
-/

namespace A036581.P5149332918335385472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016969 n) (A036583 n)

end

end A036581.P5149332918335385472

namespace A036581

/-- `A016969(n)%A036583(n)` -/
def P5149332918335385472.Spec : Prop :=
  ∀ n, P5149332918335385472.a n = A036581 n

end A036581

/-!
# A036582: Ternary Thue-Morse sequence: closed under a->abc, b->ac, c->b.

The programs for A036582, the canonical program `A036582.P18337015569781502361` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036582 has offset 0).

The definition of A036582 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A036582.P15233698121032903669

`1+Δ[comp[xor(n, 2*n)]]%3`
-/

namespace A036582.P15233698121032903669
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.tmod ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) 3

end

end A036582.P15233698121032903669

namespace A036582

/-- `1+Δ[comp[xor(n, 2*n)]]%3` -/
def P15233698121032903669.Spec : Prop :=
  ∀ n, P15233698121032903669.a n = A036582 n

end A036582

/-! ## A036582.P13466572959303266806

`3-(2-char[xor(n, 2*n)])*xor(n, n+1)%3`
-/

namespace A036582.P13466572959303266806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * ((Nat.xor n (n + 1) % 3 : ℕ) : ℤ)

end

end A036582.P13466572959303266806

namespace A036582

/-- `3-(2-char[xor(n, 2*n)])*xor(n, n+1)%3` -/
def P13466572959303266806.Spec : Prop :=
  ∀ n, P13466572959303266806.a n = A036582 n

end A036582

/-! ## A036582.P15672433014302230302

`3-((xor(n, n+1)+3)*2^(n-∑[val(n+1, 2)]))%3`
-/

namespace A036582.P15672433014302230302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - Int.tmod (SequenceMachineLib.roundAway ((Nat.xor n (n + 1) + 3 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ))) 3

end

end A036582.P15672433014302230302

namespace A036582

/-- `3-((xor(n, n+1)+3)*2^(n-∑[val(n+1, 2)]))%3` -/
def P15672433014302230302.Spec : Prop :=
  ∀ n, P15672433014302230302.a n = A036582 n

end A036582

/-! ## A036582.P18337015569781502361

`A036579(n)+1`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A036582

/-- `A036579(n)+1` -/
def P18337015569781502361.Spec : Prop :=
  ∀ n, P18337015569781502361.a n = A036582 n

theorem P18337015569781502361.correct : P18337015569781502361.Spec := by
  intro n
  simp only [A036582]

end A036582

/-! ## A036582.P6959109480407847770

`3-A036578(n)`
-/

namespace A036582.P6959109480407847770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A036578 n

end

end A036582.P6959109480407847770

namespace A036582

/-- `3-A036578(n)` -/
def P6959109480407847770.Spec : Prop :=
  ∀ n, P6959109480407847770.a n = A036582 n

/-- Found by the tactic `unfold_references`. -/
theorem P6959109480407847770.correct : P6959109480407847770.Spec := by
  intro n
  simp only [A036582, Nat.add_sub_cancel, A036582.P6959109480407847770.a, A036582.P18337015569781502361.a, A036578, A036578.P17041184954175712032.a, A036579, A036579.P9011421768844623426.a, A005679, A005679.P11330707442932993347.f1, A005679.P11330707442932993347.a, A000032, A000032.P8352177345629330861.a, A010059, A010059.P6338678923093357896.a, A010060, A010060.P3080921269106500717.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036582

/-! ## A036582.P2196519294554082707

`a(A036580(n))` with `a(0)=2, a(1)=3, a(2)=1`
-/

namespace A036582.P2196519294554082707
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 1] fun n a =>
  a (A036580 n).toNat

end

end A036582.P2196519294554082707

namespace A036582

/-- `a(A036580(n))` -/
def P2196519294554082707.Spec : Prop :=
  ∀ n, (P2196519294554082707.a n : ℤ) = A036582 n

end A036582

/-! ## A036582.P7355036476923175932

`4-A005679(n+1)`
-/

namespace A036582.P7355036476923175932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A005679 (n + 1)

end

end A036582.P7355036476923175932

namespace A036582

/-- `4-A005679(n+1)` -/
def P7355036476923175932.Spec : Prop :=
  ∀ n, P7355036476923175932.a n = A036582 n

/-- Found by the tactic `unfold_references`. -/
theorem P7355036476923175932.correct : P7355036476923175932.Spec := by
  intro n
  simp only [A036582, Nat.add_sub_cancel, A036582.P7355036476923175932.a, A036582.P18337015569781502361.a, A005679, A005679.P11330707442932993347.f1, A005679.P11330707442932993347.a, A036579, A036579.P9011421768844623426.a, A000032, A000032.P8352177345629330861.a, A010059, A010059.P6338678923093357896.a, A036578, A036578.P17041184954175712032.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036582

/-! ## A036582.P15849784648895165918

`a(A036584(n))` with `a(0)=2, a(1)=3, a(2)=1, a(3)=2`
-/

namespace A036582.P15849784648895165918
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 1, 2] fun n a =>
  a (A036584 n).toNat

end

end A036582.P15849784648895165918

namespace A036582

/-- `a(A036584(n))` -/
def P15849784648895165918.Spec : Prop :=
  ∀ n, (P15849784648895165918.a n : ℤ) = A036582 n

end A036582

/-! ## A036582.P4881539583902350748

`ceil(acot(Δ[A001285(n)]))+1`
-/

namespace A036582.P4881539583902350748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (f1 (n + 1) - f1 n : ℝ)⌉ + 1

end

end A036582.P4881539583902350748

namespace A036582

/-- `ceil(acot(Δ[A001285(n)]))+1` -/
def P4881539583902350748.Spec : Prop :=
  ∀ n, P4881539583902350748.a n = A036582 n

end A036582

/-! ## A036582.P1377509171553419608

`ceil(acot(Δ[A010060(n)]))+1`
-/

namespace A036582.P1377509171553419608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (f1 (n + 1) - f1 n : ℝ)⌉ + 1

end

end A036582.P1377509171553419608

namespace A036582

/-- `ceil(acot(Δ[A010060(n)]))+1` -/
def P1377509171553419608.Spec : Prop :=
  ∀ n, P1377509171553419608.a n = A036582 n

end A036582

/-! ## A036582.P6667645381118883681

`A007413(n+1)%3+1`
-/

namespace A036582.P6667645381118883681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007413 (n + 1)) 3 + 1

end

end A036582.P6667645381118883681

namespace A036582

/-- `A007413(n+1)%3+1` -/
def P6667645381118883681.Spec : Prop :=
  ∀ n, P6667645381118883681.a n = A036582 n

end A036582

/-! ## A036582.P5047990341788707862

`A276445(Δ[A010060(n)]+2)`
-/

namespace A036582.P5047990341788707862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276445 (f1 (n + 1) - f1 n + 2).toNat

end

end A036582.P5047990341788707862

namespace A036582

/-- `A276445(Δ[A010060(n)]+2)` -/
def P5047990341788707862.Spec : Prop :=
  ∀ n, P5047990341788707862.a n = A036582 n

end A036582

/-! ## A036582.P8333630350630503454

`A014963(9-Δ[A001285(n)])`
-/

namespace A036582.P8333630350630503454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (9 - (f1 (n + 1) - f1 n)).toNat

end

end A036582.P8333630350630503454

namespace A036582

/-- `A014963(9-Δ[A001285(n)])` -/
def P8333630350630503454.Spec : Prop :=
  ∀ n, P8333630350630503454.a n = A036582 n

end A036582

/-! ## A036582.P14535148158845545936

`A010882(A233775(n+1)-1)`
-/

namespace A036582.P14535148158845545936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010882 (A233775 (n + 1) - 1).toNat

end

end A036582.P14535148158845545936

namespace A036582

/-- `A010882(A233775(n+1)-1)` -/
def P14535148158845545936.Spec : Prop :=
  ∀ n, P14535148158845545936.a n = A036582 n

end A036582

/-! ## A036582.P1313283127921648727

`A036583(n)+A029883(n+1)`
-/

namespace A036582.P1313283127921648727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036583 n + A029883 (n + 1)

end

end A036582.P1313283127921648727

namespace A036582

/-- `A036583(n)+A029883(n+1)` -/
def P1313283127921648727.Spec : Prop :=
  ∀ n, P1313283127921648727.a n = A036582 n

end A036582

/-! ## A036582.P1896065743206237771

`A036581(n)+A036577(n+1)`
-/

namespace A036582.P1896065743206237771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036581 n + A036577 (n + 1)

end

end A036582.P1896065743206237771

namespace A036582

/-- `A036581(n)+A036577(n+1)` -/
def P1896065743206237771.Spec : Prop :=
  ∀ n, P1896065743206237771.a n = A036582 n

end A036582

/-! ## A036582.P6613272358607858185

`A036583(n)+1-A036580(n)`
-/

namespace A036582.P6613272358607858185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036583 n + (1 - A036580 n)

end

end A036582.P6613272358607858185

namespace A036582

/-- `A036583(n)+1-A036580(n)` -/
def P6613272358607858185.Spec : Prop :=
  ∀ n, P6613272358607858185.a n = A036582 n

end A036582

/-! ## A036582.P14789924652327305531

`gcd(A036586(n), A354384(n+1))`
-/

namespace A036582.P14789924652327305531
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A036586 n) (A354384 (n + 1))

end

end A036582.P14789924652327305531

namespace A036582

/-- `gcd(A036586(n), A354384(n+1))` -/
def P14789924652327305531.Spec : Prop :=
  ∀ n, (P14789924652327305531.a n : ℤ) = A036582 n

end A036582

/-! ## A036582.P16883471965681367966

`xor(A007413(n+1), A036584(n))`
-/

namespace A036582.P16883471965681367966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A007413 (n + 1)) (A036584 n)

end

end A036582.P16883471965681367966

namespace A036582

/-- `xor(A007413(n+1), A036584(n))` -/
def P16883471965681367966.Spec : Prop :=
  ∀ n, P16883471965681367966.a n = A036582 n

end A036582

/-! ## A036582.P969735175453645212

`A004736((2-Δ[A010059(n)])²)`
-/

namespace A036582.P969735175453645212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 ((2 - (f1 (n + 1) - f1 n)) ^ 2).toNat

end

end A036582.P969735175453645212

namespace A036582

/-- `A004736((2-Δ[A010059(n)])²)` -/
def P969735175453645212.Spec : Prop :=
  ∀ n, P969735175453645212.a n = A036582 n

end A036582

/-!
# A036583: Ternary Thue-Morse sequence: closed under a->abc, b->ac, c->b.

The programs for A036583, the canonical program `A036583.P6799421790634942612` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036583 has offset 0).

The definition of A036583 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A036583.P6799421790634942612

`A036581(n)+1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A036583

/-- `A036581(n)+1` -/
def P6799421790634942612.Spec : Prop :=
  ∀ n, P6799421790634942612.a n = A036583 n

theorem P6799421790634942612.correct : P6799421790634942612.Spec := by
  intro n
  simp only [A036583]

end A036583

/-! ## A036583.P7474750926875089209

`3-A036586(n)`
-/

namespace A036583.P7474750926875089209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A036586 n

end

end A036583.P7474750926875089209

namespace A036583

/-- `3-A036586(n)` -/
def P7474750926875089209.Spec : Prop :=
  ∀ n, P7474750926875089209.a n = A036583 n

/-- Found by the tactic `unfold_references`. -/
theorem P7474750926875089209.correct : P7474750926875089209.Spec := by
  intro n
  simp only [A036583, Nat.add_sub_cancel, A036583.P7474750926875089209.a, A036583.P6799421790634942612.a, A036581, A036581.P16384260264226216548.a, A036586, A036586.P6008186881590982081.a, A036580, A036580.P11850950840423485464.f1, A036580.P11850950840423485464.a, A036584, A036584.P6783415784682243525.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036583

/-! ## A036583.P8708637213269604007

`4-A036584(n)`
-/

namespace A036583.P8708637213269604007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A036584 n

end

end A036583.P8708637213269604007

namespace A036583

/-- `4-A036584(n)` -/
def P8708637213269604007.Spec : Prop :=
  ∀ n, P8708637213269604007.a n = A036583 n

/-- Found by the tactic `unfold_references`. -/
theorem P8708637213269604007.correct : P8708637213269604007.Spec := by
  intro n
  simp only [A036583, Nat.add_sub_cancel, A036583.P8708637213269604007.a, A036583.P6799421790634942612.a, A036581, A036581.P16384260264226216548.a, A036584, A036584.P6783415784682243525.a, A036580, A036580.P11850950840423485464.f1, A036580.P11850950840423485464.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036583

/-! ## A036583.P13967528936992432038

`a(A036580(n))` with `a(0)=1, a(1)=3, a(2)=2`
-/

namespace A036583.P13967528936992432038
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 2] fun n a =>
  a (A036580 n).toNat

end

end A036583.P13967528936992432038

namespace A036583

/-- `a(A036580(n))` -/
def P13967528936992432038.Spec : Prop :=
  ∀ n, (P13967528936992432038.a n : ℤ) = A036583 n

end A036583

/-! ## A036583.P12024453255510190317

`Δ[A074938(n)/2]%6`
-/

namespace A036583.P12024453255510190317
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074938 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)) 6

end

end A036583.P12024453255510190317

namespace A036583

/-- `Δ[A074938(n)/2]%6` -/
def P12024453255510190317.Spec : Prop :=
  ∀ n, P12024453255510190317.a n = A036583 n

end A036583

/-! ## A036583.P14443747208033325746

`A036585(n+1)%3+1`
-/

namespace A036583.P14443747208033325746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036585 (n + 1)) 3 + 1

end

end A036583.P14443747208033325746

namespace A036583

/-- `A036585(n+1)%3+1` -/
def P14443747208033325746.Spec : Prop :=
  ∀ n, P14443747208033325746.a n = A036583 n

end A036583

/-! ## A036583.P13346723261121818090

`(A036577(n+1)+1)%3+1`
-/

namespace A036583.P13346723261121818090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036577 (n + 1) + 1) 3 + 1

end

end A036583.P13346723261121818090

namespace A036583

/-- `(A036577(n+1)+1)%3+1` -/
def P13346723261121818090.Spec : Prop :=
  ∀ n, P13346723261121818090.a n = A036583 n

end A036583

/-! ## A036583.P6253930198520449846

`A036580(n)+A036579(n)`
-/

namespace A036583.P6253930198520449846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036580 n + A036579 n

end

end A036583.P6253930198520449846

namespace A036583

/-- `A036580(n)+A036579(n)` -/
def P6253930198520449846.Spec : Prop :=
  ∀ n, P6253930198520449846.a n = A036583 n

end A036583

/-! ## A036583.P7533647313182098969

`A276445(2-Δ[A010060(n)])`
-/

namespace A036583.P7533647313182098969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276445 (2 - (f1 (n + 1) - f1 n)).toNat

end

end A036583.P7533647313182098969

namespace A036583

/-- `A276445(2-Δ[A010060(n)])` -/
def P7533647313182098969.Spec : Prop :=
  ∀ n, P7533647313182098969.a n = A036583 n

end A036583

/-! ## A036583.P283174946925725656

`A130784(A233775(n+1)+1)`
-/

namespace A036583.P283174946925725656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130784 (A233775 (n + 1) + 1).toNat

end

end A036583.P283174946925725656

namespace A036583

/-- `A130784(A233775(n+1)+1)` -/
def P283174946925725656.Spec : Prop :=
  ∀ n, P283174946925725656.a n = A036583 n

end A036583

/-! ## A036583.P6474526774874417391

`A036582(n)-A029883(n+1)`
-/

namespace A036583.P6474526774874417391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036582 n - A029883 (n + 1)

end

end A036583.P6474526774874417391

namespace A036583

/-- `A036582(n)-A029883(n+1)` -/
def P6474526774874417391.Spec : Prop :=
  ∀ n, P6474526774874417391.a n = A036583 n

end A036583

/-! ## A036583.P9148770156110190570

`A354384(n+1)-A036578(n)`
-/

namespace A036583.P9148770156110190570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354384 (n + 1) - A036578 n

end

end A036583.P9148770156110190570

namespace A036583

/-- `A354384(n+1)-A036578(n)` -/
def P9148770156110190570.Spec : Prop :=
  ∀ n, P9148770156110190570.a n = A036583 n

end A036583

/-! ## A036583.P16251059714026955200

`A004736((Δ[A010059(n)]+2)²)`
-/

namespace A036583.P16251059714026955200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 ((f1 (n + 1) - f1 n + 2) ^ 2).toNat

end

end A036583.P16251059714026955200

namespace A036583

/-- `A004736((Δ[A010059(n)]+2)²)` -/
def P16251059714026955200.Spec : Prop :=
  ∀ n, P16251059714026955200.a n = A036583 n

end A036583

/-! ## A036583.P17091556805239655600

`A001222(Δ[A000069(n+1)]+6)`
-/

namespace A036583.P17091556805239655600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (f1 (n + 1) - f1 n + 6).toNat

end

end A036583.P17091556805239655600

namespace A036583

/-- `A001222(Δ[A000069(n+1)]+6)` -/
def P17091556805239655600.Spec : Prop :=
  ∀ n, P17091556805239655600.a n = A036583 n

end A036583

/-! ## A036583.P8938358466374119934

`A014963(6/Δ[A000069(n+1)])`
-/

namespace A036583.P8938358466374119934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (SequenceMachineLib.roundAway (6 / (f1 (n + 1) - f1 n : ℚ))).toNat

end

end A036583.P8938358466374119934

namespace A036583

/-- `A014963(6/Δ[A000069(n+1)])` -/
def P8938358466374119934.Spec : Prop :=
  ∀ n, P8938358466374119934.a n = A036583 n

end A036583

/-! ## A036583.P2281439941667964426

`A085068(1-Δ[A000120(n)%2])`
-/

namespace A036583.P2281439941667964426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085068 (1 - (f1 (n + 1) - f1 n)).toNat

end

end A036583.P2281439941667964426

namespace A036583

/-- `A085068(1-Δ[A000120(n)%2])` -/
def P2281439941667964426.Spec : Prop :=
  ∀ n, P2281439941667964426.a n = A036583 n

end A036583

/-! ## A036583.P13508472363279438662

`A000041(xor(1, Δ[A000069(n+1)]))`
-/

namespace A036583.P13508472363279438662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (Int.xor 1 (f1 (n + 1) - f1 n)).toNat

end

end A036583.P13508472363279438662

namespace A036583

/-- `A000041(xor(1, Δ[A000069(n+1)]))` -/
def P13508472363279438662.Spec : Prop :=
  ∀ n, P13508472363279438662.a n = A036583 n

end A036583

/-! ## A036583.P7809821076305998425

`A007413(n+1)+A036582(n)-2`
-/

namespace A036583.P7809821076305998425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007413 (n + 1) + (A036582 n - 2)

end

end A036583.P7809821076305998425

namespace A036583

/-- `A007413(n+1)+A036582(n)-2` -/
def P7809821076305998425.Spec : Prop :=
  ∀ n, P7809821076305998425.a n = A036583 n

end A036583

/-! ## A036583.P641181264555612127

`xor(A005679(n+1), A036585(n+1))`
-/

namespace A036583.P641181264555612127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A005679 (n + 1)) (A036585 (n + 1))

end

end A036583.P641181264555612127

namespace A036583

/-- `xor(A005679(n+1), A036585(n+1))` -/
def P641181264555612127.Spec : Prop :=
  ∀ n, P641181264555612127.a n = A036583 n

end A036583

/-! ## A036583.P7857621190270123542

`A036582(n)+A001285(n)-A001285(n+1)`
-/

namespace A036583.P7857621190270123542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036582 n + A001285 n - A001285 (n + 1)

end

end A036583.P7857621190270123542

namespace A036583

/-- `A036582(n)+A001285(n)-A001285(n+1)` -/
def P7857621190270123542.Spec : Prop :=
  ∀ n, P7857621190270123542.a n = A036583 n

end A036583

/-!
# A036584: Ternary Thue-Morse sequence: closed under a->abc, b->ac, c->b.

The programs for A036584, the canonical program `A036584.P6783415784682243525` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036584 has offset 0).

The definition of A036584 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A036584.P7404630885433084289

`A036586(n)+1`
-/

namespace A036584.P7404630885433084289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036586 n + 1

end

end A036584.P7404630885433084289

namespace A036584

/-- `A036586(n)+1` -/
def P7404630885433084289.Spec : Prop :=
  ∀ n, P7404630885433084289.a n = A036584 n

/-- Found by the tactic `unfold_references`. -/
theorem P7404630885433084289.correct : P7404630885433084289.Spec := by
  intro n
  simp only [A036584, Nat.add_sub_cancel, A036584.P7404630885433084289.a, A036584.P6783415784682243525.a, A036581, A036581.P16384260264226216548.a, A036586, A036586.P6008186881590982081.a, A036580, A036580.P11850950840423485464.f1, A036580.P11850950840423485464.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036584

/-! ## A036584.P6783415784682243525

`3-A036581(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A036584

/-- `3-A036581(n)` -/
def P6783415784682243525.Spec : Prop :=
  ∀ n, P6783415784682243525.a n = A036584 n

theorem P6783415784682243525.correct : P6783415784682243525.Spec := by
  intro n
  simp only [A036584]

end A036584

/-! ## A036584.P7446892373116133676

`4-A036583(n)`
-/

namespace A036584.P7446892373116133676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A036583 n

end

end A036584.P7446892373116133676

namespace A036584

/-- `4-A036583(n)` -/
def P7446892373116133676.Spec : Prop :=
  ∀ n, P7446892373116133676.a n = A036584 n

/-- Found by the tactic `unfold_references`. -/
theorem P7446892373116133676.correct : P7446892373116133676.Spec := by
  intro n
  simp only [A036584, Nat.add_sub_cancel, A036584.P7446892373116133676.a, A036584.P6783415784682243525.a, A036581, A036581.P16384260264226216548.a, A036583, A036583.P6799421790634942612.a, A036580, A036580.P11850950840423485464.f1, A036580.P11850950840423485464.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036584

/-! ## A036584.P12514682047772285443

`a(A036580(n))` with `a(0)=3, a(1)=1, a(2)=2`
-/

namespace A036584.P12514682047772285443
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 1, 2] fun n a =>
  a (A036580 n).toNat

end

end A036584.P12514682047772285443

namespace A036584

/-- `a(A036580(n))` -/
def P12514682047772285443.Spec : Prop :=
  ∀ n, (P12514682047772285443.a n : ℤ) = A036584 n

end A036584

/-! ## A036584.P3903071110823032931

`7%(A036578(n)+3)`
-/

namespace A036584.P3903071110823032931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 7 (A036578 n + 3)

end

end A036584.P3903071110823032931

namespace A036584

/-- `7%(A036578(n)+3)` -/
def P3903071110823032931.Spec : Prop :=
  ∀ n, P3903071110823032931.a n = A036584 n

end A036584

/-! ## A036584.P10099702666738611028

`A233775(n+1)%3+1`
-/

namespace A036584.P10099702666738611028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A233775 (n + 1)) 3 + 1

end

end A036584.P10099702666738611028

namespace A036584

/-- `A233775(n+1)%3+1` -/
def P10099702666738611028.Spec : Prop :=
  ∀ n, P10099702666738611028.a n = A036584 n

end A036584

/-! ## A036584.P1923295525754000866

`(9-Δ[A001285(n)])%3+1`
-/

namespace A036584.P1923295525754000866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (9 - (f1 (n + 1) - f1 n)) 3 + 1

end

end A036584.P1923295525754000866

namespace A036584

/-- `(9-Δ[A001285(n)])%3+1` -/
def P1923295525754000866.Spec : Prop :=
  ∀ n, P1923295525754000866.a n = A036584 n

end A036584

/-! ## A036584.P12031626111725576735

`a(A007413(n+1)-1)` with `a(0)=3, a(1)=1, a(2)=2`
-/

namespace A036584.P12031626111725576735
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 1, 2] fun n a =>
  a (A007413 (n + 1) - 1).toNat

end

end A036584.P12031626111725576735

namespace A036584

/-- `a(A007413(n+1)-1)` -/
def P12031626111725576735.Spec : Prop :=
  ∀ n, (P12031626111725576735.a n : ℤ) = A036584 n

end A036584

/-! ## A036584.P2261482285634546773

`A010882(A233775(n+1))`
-/

namespace A036584.P2261482285634546773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010882 (A233775 (n + 1)).toNat

end

end A036584.P2261482285634546773

namespace A036584

/-- `A010882(A233775(n+1))` -/
def P2261482285634546773.Spec : Prop :=
  ∀ n, P2261482285634546773.a n = A036584 n

end A036584

/-! ## A036584.P17787019271266466525

`A000032(Δ[A001285(n)]+1)`
-/

namespace A036584.P17787019271266466525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (f1 (n + 1) - f1 n + 1).toNat

end

end A036584.P17787019271266466525

namespace A036584

/-- `A000032(Δ[A001285(n)]+1)` -/
def P17787019271266466525.Spec : Prop :=
  ∀ n, P17787019271266466525.a n = A036584 n

end A036584

/-! ## A036584.P11427966011206095245

`A117407(2-Δ[A010059(n)])`
-/

namespace A036584.P11427966011206095245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117407 (2 - (f1 (n + 1) - f1 n)).toNat

end

end A036584.P11427966011206095245

namespace A036584

/-- `A117407(2-Δ[A010059(n)])` -/
def P11427966011206095245.Spec : Prop :=
  ∀ n, P11427966011206095245.a n = A036584 n

end A036584

/-! ## A036584.P7216075579655105450

`A004736(3-Δ[A010059(n)])`
-/

namespace A036584.P7216075579655105450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (3 - (f1 (n + 1) - f1 n)).toNat

end

end A036584.P7216075579655105450

namespace A036584

/-- `A004736(3-Δ[A010059(n)])` -/
def P7216075579655105450.Spec : Prop :=
  ∀ n, P7216075579655105450.a n = A036584 n

end A036584

/-! ## A036584.P1244700969850057165

`A001222(Δ[A010060(n)]+7)`
-/

namespace A036584.P1244700969850057165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (f1 (n + 1) - f1 n + 7).toNat

end

end A036584.P1244700969850057165

namespace A036584

/-- `A001222(Δ[A010060(n)]+7)` -/
def P1244700969850057165.Spec : Prop :=
  ∀ n, P1244700969850057165.a n = A036584 n

end A036584

/-! ## A036584.P15872585002171782600

`A036578(n)+A036577(n+1)`
-/

namespace A036584.P15872585002171782600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036578 n + A036577 (n + 1)

end

end A036584.P15872585002171782600

namespace A036584

/-- `A036578(n)+A036577(n+1)` -/
def P15872585002171782600.Spec : Prop :=
  ∀ n, P15872585002171782600.a n = A036584 n

end A036584

/-! ## A036584.P7859246982691209523

`A316826(n+1)+A036578(n)`
-/

namespace A036584.P7859246982691209523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316826 (n + 1) + A036578 n

end

end A036584.P7859246982691209523

namespace A036584

/-- `A316826(n+1)+A036578(n)` -/
def P7859246982691209523.Spec : Prop :=
  ∀ n, P7859246982691209523.a n = A036584 n

end A036584

/-! ## A036584.P7584215668370855395

`xor(A007413(n+1), A036582(n))`
-/

namespace A036584.P7584215668370855395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A007413 (n + 1)) (A036582 n)

end

end A036584.P7584215668370855395

namespace A036584

/-- `xor(A007413(n+1), A036582(n))` -/
def P7584215668370855395.Spec : Prop :=
  ∀ n, P7584215668370855395.a n = A036584 n

end A036584

/-! ## A036584.P17800157245246917255

`A161916(2-floor(ratio[A001285(n)]))`
-/

namespace A036584.P17800157245246917255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161916 (2 - ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋).toNat

end

end A036584.P17800157245246917255

namespace A036584

/-- `A161916(2-floor(ratio[A001285(n)]))` -/
def P17800157245246917255.Spec : Prop :=
  ∀ n, P17800157245246917255.a n = A036584 n

end A036584

/-! ## A036584.P12746986485641370894

`A036583(xor(n, xor(n, A036583(n))))`
-/

namespace A036584.P12746986485641370894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036583 (Int.xor (n : ℤ) (Int.xor (n : ℤ) (A036583 n))).toNat

end

end A036584.P12746986485641370894

namespace A036584

/-- `A036583(xor(n, xor(n, A036583(n))))` -/
def P12746986485641370894.Spec : Prop :=
  ∀ n, P12746986485641370894.a n = A036584 n

end A036584

/-! ## A036584.P14036811508314157781

`A029883(n+1)+A005679(n+1)`
-/

namespace A036584.P14036811508314157781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029883 (n + 1) + A005679 (n + 1)

end

end A036584.P14036811508314157781

namespace A036584

/-- `A029883(n+1)+A005679(n+1)` -/
def P14036811508314157781.Spec : Prop :=
  ∀ n, P14036811508314157781.a n = A036584 n

end A036584

/-! ## A036584.P6497182243418260238

`xor(A005679(n+1), A035263(n+1))`
-/

namespace A036584.P6497182243418260238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A005679 (n + 1)) (A035263 (n + 1))

end

end A036584.P6497182243418260238

namespace A036584

/-- `xor(A005679(n+1), A035263(n+1))` -/
def P6497182243418260238.Spec : Prop :=
  ∀ n, P6497182243418260238.a n = A036584 n

end A036584

/-!
# A036585: Ternary Thue-Morse sequence: closed under a->abc, b->ac, c->b.

The programs for A036585, the canonical program `A036585.P17220132576541787484` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036585 has offset 1).

The definition of A036585 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A036585.P6789003653906385045

`A036577(n+1)+1`
-/

namespace A036585.P6789003653906385045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036577 (n + 1) + 1

end

end A036585.P6789003653906385045

namespace A036585

/-- `A036577(n+1)+1` -/
def P6789003653906385045.Spec : Prop :=
  ∀ n, P6789003653906385045.a n = A036585 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6789003653906385045.correct : P6789003653906385045.Spec := by
  intro n
  simp only [A036585, Nat.add_sub_cancel, A036585.P6789003653906385045.a, A036585.P17220132576541787484.a, A001969, A001969.P9139304774861292784.a, A036577, A036577.P861720372246105226.a, A010060, A010060.P3080921269106500717.a, A029883, A029883.P16402799982168113119.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A007413, A007413.P5220170299432131247.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036585

/-! ## A036585.P9259862730330354018

`A029883(n+1)+2`
-/

namespace A036585.P9259862730330354018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029883 (n + 1) + 2

end

end A036585.P9259862730330354018

namespace A036585

/-- `A029883(n+1)+2` -/
def P9259862730330354018.Spec : Prop :=
  ∀ n, P9259862730330354018.a n = A036585 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9259862730330354018.correct : P9259862730330354018.Spec := by
  intro n
  simp only [A036585, Nat.add_sub_cancel, A036585.P9259862730330354018.a, A036585.P17220132576541787484.a, A001969, A001969.P9139304774861292784.a, A029883, A029883.P16402799982168113119.a, A007413, A007413.P5220170299432131247.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036585

/-! ## A036585.P17220132576541787484

`A001969(n+2)-A001969(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A036585

/-- `A001969(n+2)-A001969(n+1)` -/
def P17220132576541787484.Spec : Prop :=
  ∀ n, P17220132576541787484.a n = A036585 (n + 1)

theorem P17220132576541787484.correct : P17220132576541787484.Spec := by
  intro n
  simp only [A036585, Nat.add_sub_cancel]

end A036585

/-! ## A036585.P11070113812120495211

`Δ[comp[xor(1+2*n, n)]]`
-/

namespace A036585.P11070113812120495211
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (1 + 2 * n) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A036585.P11070113812120495211

namespace A036585

/-- `Δ[comp[xor(1+2*n, n)]]` -/
def P11070113812120495211.Spec : Prop :=
  ∀ n, P11070113812120495211.a n = A036585 (n + 1)

end A036585

/-! ## A036585.P15192255371248911437

`2-Δ[char[xor(2*n, n)]]`
-/

namespace A036585.P15192255371248911437
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A036585.P15192255371248911437

namespace A036585

/-- `2-Δ[char[xor(2*n, n)]]` -/
def P15192255371248911437.Spec : Prop :=
  ∀ n, P15192255371248911437.a n = A036585 (n + 1)

end A036585

/-! ## A036585.P10802974997139236531

`4-Δ[comp[xor(n, 2*n)]]`
-/

namespace A036585.P10802974997139236531
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A036585.P10802974997139236531

namespace A036585

/-- `4-Δ[comp[xor(n, 2*n)]]` -/
def P10802974997139236531.Spec : Prop :=
  ∀ n, P10802974997139236531.a n = A036585 (n + 1)

end A036585

/-! ## A036585.P8469544424993589389

`Δ[xor(1, comp[xor(2*n, n)])]`
-/

namespace A036585.P8469544424993589389
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A036585.P8469544424993589389

namespace A036585

/-- `Δ[xor(1, comp[xor(2*n, n)])]` -/
def P8469544424993589389.Spec : Prop :=
  ∀ n, P8469544424993589389.a n = A036585 (n + 1)

end A036585

/-! ## A036585.P13340058584281341006

`2-Δ[1-a(and(n, n-1))]` with `a(0)=1`
-/

namespace A036585.P13340058584281341006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  1 - f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n)

end

end A036585.P13340058584281341006

namespace A036585

/-- `2-Δ[1-a(and(n, n-1))]` -/
def P13340058584281341006.Spec : Prop :=
  ∀ n, P13340058584281341006.a n = A036585 (n + 1)

end A036585

/-! ## A036585.P14081626926317288062

`Δ[gcd(2, val(n*a(n-1), 2))]+2` with `a(0)=1`
-/

namespace A036585.P14081626926317288062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.gcd 2 (SequenceMachineLib.valuation (n * f1 (n - 1)) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + 2

end

end A036585.P14081626926317288062

namespace A036585

/-- `Δ[gcd(2, val(n*a(n-1), 2))]+2` -/
def P14081626926317288062.Spec : Prop :=
  ∀ n, P14081626926317288062.a n = A036585 (n + 1)

end A036585

/-! ## A036585.P1866554140198201999

`runs[A268395(n)]`
-/

namespace A036585.P1866554140198201999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268395 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A036585.P1866554140198201999

namespace A036585

/-- `runs[A268395(n)]` -/
def P1866554140198201999.Spec : Prop :=
  ∀ n, (P1866554140198201999.a n : ℤ) = A036585 (n + 1)

end A036585

/-! ## A036585.P1864735656681542231

`3-A036580(n)`
-/

namespace A036585.P1864735656681542231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A036580 n

end

end A036585.P1864735656681542231

namespace A036585

/-- `3-A036580(n)` -/
def P1864735656681542231.Spec : Prop :=
  ∀ n, P1864735656681542231.a n = A036585 (n + 1)

end A036585

/-! ## A036585.P13137706071522424138

`Δ[A001285(n)]+2`
-/

namespace A036585.P13137706071522424138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A036585.P13137706071522424138

namespace A036585

/-- `Δ[A001285(n)]+2` -/
def P13137706071522424138.Spec : Prop :=
  ∀ n, P13137706071522424138.a n = A036585 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13137706071522424138.correct : P13137706071522424138.Spec := by
  intro n
  simp only [A036585, Nat.add_sub_cancel, A036585.P13137706071522424138.f1, A036585.P13137706071522424138.a, A036585.P17220132576541787484.a, A001285, A001285.P11616636227895161122.a, A001969, A001969.P9139304774861292784.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036585

/-! ## A036585.P7264971518353114601

`Δ[A010060(n)]+2`
-/

namespace A036585.P7264971518353114601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A036585.P7264971518353114601

namespace A036585

/-- `Δ[A010060(n)]+2` -/
def P7264971518353114601.Spec : Prop :=
  ∀ n, P7264971518353114601.a n = A036585 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7264971518353114601.correct : P7264971518353114601.Spec := by
  intro n
  simp only [A036585, Nat.add_sub_cancel, A036585.P7264971518353114601.f1, A036585.P7264971518353114601.a, A036585.P17220132576541787484.a, A001969, A001969.P9139304774861292784.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036585

/-! ## A036585.P4377093599283945624

`2-Δ[A010059(n)]`
-/

namespace A036585.P4377093599283945624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n)

end

end A036585.P4377093599283945624

namespace A036585

/-- `2-Δ[A010059(n)]` -/
def P4377093599283945624.Spec : Prop :=
  ∀ n, P4377093599283945624.a n = A036585 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4377093599283945624.correct : P4377093599283945624.Spec := by
  intro n
  simp only [A036585, Nat.add_sub_cancel, A036585.P4377093599283945624.f1, A036585.P4377093599283945624.a, A036585.P17220132576541787484.a, A001969, A001969.P9139304774861292784.a, A010059, A010059.P6338678923093357896.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036585

/-! ## A036585.P10970755638030062564

`A316826(n+1)+1`
-/

namespace A036585.P10970755638030062564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316826 (n + 1) + 1

end

end A036585.P10970755638030062564

namespace A036585

/-- `A316826(n+1)+1` -/
def P10970755638030062564.Spec : Prop :=
  ∀ n, P10970755638030062564.a n = A036585 (n + 1)

end A036585

/-! ## A036585.P8656033006430698245

`4-A007413(n+1)`
-/

namespace A036585.P8656033006430698245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - A007413 (n + 1)

end

end A036585.P8656033006430698245

namespace A036585

/-- `4-A007413(n+1)` -/
def P8656033006430698245.Spec : Prop :=
  ∀ n, P8656033006430698245.a n = A036585 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8656033006430698245.correct : P8656033006430698245.Spec := by
  intro n
  simp only [A036585, Nat.add_sub_cancel, A036585.P8656033006430698245.a, A036585.P17220132576541787484.a, A001969, A001969.P9139304774861292784.a, A007413, A007413.P5220170299432131247.a, A010060, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036585

/-! ## A036585.P9833297287064191364

`5-A354384(n+1)`
-/

namespace A036585.P9833297287064191364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - A354384 (n + 1)

end

end A036585.P9833297287064191364

namespace A036585

/-- `5-A354384(n+1)` -/
def P9833297287064191364.Spec : Prop :=
  ∀ n, P9833297287064191364.a n = A036585 (n + 1)

end A036585

/-! ## A036585.P15721623802224051665

`a(A036584(n))` with `a(0)=3, a(1)=2, a(2)=1, a(3)=3`
-/

namespace A036585.P15721623802224051665
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 2, 1, 3] fun n a =>
  a (A036584 n).toNat

end

end A036585.P15721623802224051665

namespace A036585

/-- `a(A036584(n))` -/
def P15721623802224051665.Spec : Prop :=
  ∀ n, (P15721623802224051665.a n : ℤ) = A036585 (n + 1)

end A036585

/-! ## A036585.P10860933939396798886

`4-Δ[A000069(n+1)]`
-/

namespace A036585.P10860933939396798886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - (f1 (n + 1) - f1 n)

end

end A036585.P10860933939396798886

namespace A036585

/-- `4-Δ[A000069(n+1)]` -/
def P10860933939396798886.Spec : Prop :=
  ∀ n, P10860933939396798886.a n = A036585 (n + 1)

end A036585

/-!
# A036586: Ternary Thue-Morse sequence: closed under a->abc, b->ac, c->b.

The programs for A036586, the canonical program `A036586.P6008186881590982081` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A036586 has offset 0).

The definition of A036586 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A036586.P15420534539169114932

`(Δ[char[xor(n, 2*n)]]+3)%3`
-/

namespace A036586.P15420534539169114932
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 3) 3

end

end A036586.P15420534539169114932

namespace A036586

/-- `(Δ[char[xor(n, 2*n)]]+3)%3` -/
def P15420534539169114932.Spec : Prop :=
  ∀ n, P15420534539169114932.a n = A036586 n

end A036586

/-! ## A036586.P8072889314752180209

`val(Δ[comp[xor(n, 2*n)]]+3, 2)`
-/

namespace A036586.P8072889314752180209
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 3).toNat 2

end

end A036586.P8072889314752180209

namespace A036586

/-- `val(Δ[comp[xor(n, 2*n)]]+3, 2)` -/
def P8072889314752180209.Spec : Prop :=
  ∀ n, (P8072889314752180209.a n : ℤ) = A036586 n

end A036586

/-! ## A036586.P6008186881590982081

`A036584(n)-1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A036586

/-- `A036584(n)-1` -/
def P6008186881590982081.Spec : Prop :=
  ∀ n, P6008186881590982081.a n = A036586 n

theorem P6008186881590982081.correct : P6008186881590982081.Spec := by
  intro n
  simp only [A036586]

end A036586

/-! ## A036586.P11700092090741828664

`2-A036581(n)`
-/

namespace A036586.P11700092090741828664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A036581 n

end

end A036586.P11700092090741828664

namespace A036586

/-- `2-A036581(n)` -/
def P11700092090741828664.Spec : Prop :=
  ∀ n, P11700092090741828664.a n = A036586 n

/-- Found by the tactic `unfold_references`. -/
theorem P11700092090741828664.correct : P11700092090741828664.Spec := by
  intro n
  simp only [A036586, Nat.add_sub_cancel, A036586.P11700092090741828664.a, A036586.P6008186881590982081.a, A036581, A036581.P16384260264226216548.a, A036584, A036584.P6783415784682243525.a, A036580, A036580.P11850950840423485464.f1, A036580.P11850950840423485464.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036586

/-! ## A036586.P9440777054758326007

`3-A036583(n)`
-/

namespace A036586.P9440777054758326007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A036583 n

end

end A036586.P9440777054758326007

namespace A036586

/-- `3-A036583(n)` -/
def P9440777054758326007.Spec : Prop :=
  ∀ n, P9440777054758326007.a n = A036586 n

/-- Found by the tactic `unfold_references`. -/
theorem P9440777054758326007.correct : P9440777054758326007.Spec := by
  intro n
  simp only [A036586, Nat.add_sub_cancel, A036586.P9440777054758326007.a, A036586.P6008186881590982081.a, A036583, A036583.P6799421790634942612.a, A036584, A036584.P6783415784682243525.a, A036581, A036581.P16384260264226216548.a, A036580, A036580.P11850950840423485464.f1, A036580.P11850950840423485464.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A036586

/-! ## A036586.P6326548480001215256

`A036582(n)%3`
-/

namespace A036586.P6326548480001215256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036582 n) 3

end

end A036586.P6326548480001215256

namespace A036586

/-- `A036582(n)%3` -/
def P6326548480001215256.Spec : Prop :=
  ∀ n, P6326548480001215256.a n = A036586 n

end A036586

/-! ## A036586.P12869820778165378743

`a(A036580(n))` with `a(0)=2, a(1)=0, a(2)=1`
-/

namespace A036586.P12869820778165378743
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 0, 1] fun n a =>
  a (A036580 n).toNat

end

end A036586.P12869820778165378743

namespace A036586

/-- `a(A036580(n))` -/
def P12869820778165378743.Spec : Prop :=
  ∀ n, (P12869820778165378743.a n : ℤ) = A036586 n

end A036586

/-! ## A036586.P225774375551674887

`A233775(n+1)%3`
-/

namespace A036586.P225774375551674887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A233775 (n + 1)) 3

end

end A036586.P225774375551674887

namespace A036586

/-- `A233775(n+1)%3` -/
def P225774375551674887.Spec : Prop :=
  ∀ n, P225774375551674887.a n = A036586 n

end A036586

/-! ## A036586.P16099200842817983918

`A354384(n+1)%3`
-/

namespace A036586.P16099200842817983918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A354384 (n + 1)) 3

end

end A036586.P16099200842817983918

namespace A036586

/-- `A354384(n+1)%3` -/
def P16099200842817983918.Spec : Prop :=
  ∀ n, P16099200842817983918.a n = A036586 n

end A036586

/-! ## A036586.P3292245189321255973

`a(a(A036579(n)))` with `a(0)=2, a(1)=0, a(2)=1`
-/

namespace A036586.P3292245189321255973
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 0, 1] fun n a =>
  a (a (A036579 n).toNat)

end

end A036586.P3292245189321255973

namespace A036586

/-- `a(a(A036579(n)))` -/
def P3292245189321255973.Spec : Prop :=
  ∀ n, (P3292245189321255973.a n : ℤ) = A036586 n

end A036586

/-! ## A036586.P2551711629002458006

`(9-Δ[A001285(n)])%3`
-/

namespace A036586.P2551711629002458006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (9 - (f1 (n + 1) - f1 n)) 3

end

end A036586.P2551711629002458006

namespace A036586

/-- `(9-Δ[A001285(n)])%3` -/
def P2551711629002458006.Spec : Prop :=
  ∀ n, P2551711629002458006.a n = A036586 n

end A036586

/-! ## A036586.P13133774493277351022

`(A007413(n+1)+1)%3`
-/

namespace A036586.P13133774493277351022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007413 (n + 1) + 1) 3

end

end A036586.P13133774493277351022

namespace A036586

/-- `(A007413(n+1)+1)%3` -/
def P13133774493277351022.Spec : Prop :=
  ∀ n, P13133774493277351022.a n = A036586 n

end A036586

/-! ## A036586.P18310503352047898706

`(3-A029883(n+1))%3`
-/

namespace A036586.P18310503352047898706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (3 - A029883 (n + 1)) 3

end

end A036586.P18310503352047898706

namespace A036586

/-- `(3-A029883(n+1))%3` -/
def P18310503352047898706.Spec : Prop :=
  ∀ n, P18310503352047898706.a n = A036586 n

end A036586

/-! ## A036586.P13490016020427848773

`val(A316826(n+1)+2, 2)`
-/

namespace A036586.P13490016020427848773
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A316826 (n + 1) + 2).toNat 2

end

end A036586.P13490016020427848773

namespace A036586

/-- `val(A316826(n+1)+2, 2)` -/
def P13490016020427848773.Spec : Prop :=
  ∀ n, (P13490016020427848773.a n : ℤ) = A036586 n

end A036586

/-! ## A036586.P10898227905428141951

`C(7, A036585(n+1))%3`
-/

namespace A036586.P10898227905428141951
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 7 (A036585 (n + 1)).toNat % 3

end

end A036586.P10898227905428141951

namespace A036586

/-- `C(7, A036585(n+1))%3` -/
def P10898227905428141951.Spec : Prop :=
  ∀ n, (P10898227905428141951.a n : ℤ) = A036586 n

end A036586

/-! ## A036586.P15814225229675104975

`A010872(A233775(n+1))`
-/

namespace A036586.P15814225229675104975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A233775 (n + 1)).toNat

end

end A036586.P15814225229675104975

namespace A036586

/-- `A010872(A233775(n+1))` -/
def P15814225229675104975.Spec : Prop :=
  ∀ n, P15814225229675104975.a n = A036586 n

end A036586

/-! ## A036586.P9312314938575617466

`A001513(n)%A036584(n)`
-/

namespace A036586.P9312314938575617466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001513 n) (A036584 n)

end

end A036586.P9312314938575617466

namespace A036586

/-- `A001513(n)%A036584(n)` -/
def P9312314938575617466.Spec : Prop :=
  ∀ n, P9312314938575617466.a n = A036586 n

end A036586

/-! ## A036586.P1487555058726023264

`A001538(n)%A036584(n)`
-/

namespace A036586.P1487555058726023264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001538 n) (A036584 n)

end

end A036586.P1487555058726023264

namespace A036586

/-- `A001538(n)%A036584(n)` -/
def P1487555058726023264.Spec : Prop :=
  ∀ n, P1487555058726023264.a n = A036586 n

end A036586

/-! ## A036586.P13850649676468864165

`A016969(n)%A036584(n)`
-/

namespace A036586.P13850649676468864165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016969 n) (A036584 n)

end

end A036586.P13850649676468864165

namespace A036586

/-- `A016969(n)%A036584(n)` -/
def P13850649676468864165.Spec : Prop :=
  ∀ n, P13850649676468864165.a n = A036586 n

end A036586

/-!
# A036587: Number of binary rooted trees with n nodes and height at most 4.

The programs for A036587, there is no canonical definition to state claims against.
-/

/-! ## A036587.P18408867226838486416

`A036602(n+15)`
-/

namespace A036587.P18408867226838486416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036602 (n + 15)

end

end A036587.P18408867226838486416

/-! ## A036587.P5776559063741820473

`A036588(n)-A036594(n)`
-/

namespace A036587.P5776559063741820473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036588 n - A036594 n

end

end A036587.P5776559063741820473

/-! ## A036587.P1289194507957924384

`A036589(n)-(A036595(n)+A036594(n))`
-/

namespace A036587.P1289194507957924384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036589 n - (A036595 n + A036594 n)

end

end A036587.P1289194507957924384

/-! ## A036587.P11221771771877544070

`A036589(n)-A036595(n)-A036594(A254667(n))`
-/

namespace A036587.P11221771771877544070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036589 n - A036595 n - A036594 (A254667 n).toNat

end

end A036587.P11221771771877544070

/-!
# A036588: Number of binary rooted trees with n nodes and height at most 5.

The programs for A036588, there is no canonical definition to state claims against.
-/

/-! ## A036588.P10703967742577849758

`A036602(n+31)`
-/

namespace A036588.P10703967742577849758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036602 (n + 31)

end

end A036588.P10703967742577849758

/-! ## A036588.P1537411699853398214

`A036589(n)-A036595(n)`
-/

namespace A036588.P1537411699853398214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036589 n - A036595 n

end

end A036588.P1537411699853398214

/-! ## A036588.P9980627118142396659

`A036590(n)-(A036596(n)+A036595(n))`
-/

namespace A036588.P9980627118142396659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036590 n - (A036596 n + A036595 n)

end

end A036588.P9980627118142396659

/-! ## A036588.P4422443694124549515

`A036590(n)-A036596(n)-A036595(A254667(n))`
-/

namespace A036588.P4422443694124549515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036590 n - A036596 n - A036595 (A254667 n).toNat

end

end A036588.P4422443694124549515

/-! ## A036588.P14202828760619489616

`A036591(n)-(A036597(n)+A036596(n))-A036595(n)`
-/

namespace A036588.P14202828760619489616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n - (A036597 n + A036596 n) - A036595 n

end

end A036588.P14202828760619489616

/-!
# A036589: Number of binary rooted trees with n nodes and height at most 6.

The programs for A036589, there is no canonical definition to state claims against.
-/

/-! ## A036589.P15227047403651935542

`A036602(n+63)`
-/

namespace A036589.P15227047403651935542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036602 (n + 63)

end

end A036589.P15227047403651935542

/-! ## A036589.P7105613227099221685

`A036590(n)-A036596(n)`
-/

namespace A036589.P7105613227099221685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036590 n - A036596 n

end

end A036589.P7105613227099221685

/-! ## A036589.P5010273213907504944

`A036591(n)-(A036597(n)+A036596(n))`
-/

namespace A036589.P5010273213907504944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n - (A036597 n + A036596 n)

end

end A036589.P5010273213907504944

/-! ## A036589.P12668453654002994735

`A036590(n)+A036596(n)*A134824(n)`
-/

namespace A036589.P12668453654002994735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036590 n + A036596 n * A134824 n

end

end A036589.P12668453654002994735

/-! ## A036589.P12483656410877987237

`A036591(n)-A036597(n)-A036596(A254667(n))`
-/

namespace A036589.P12483656410877987237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n - A036597 n - A036596 (A254667 n).toNat

end

end A036589.P12483656410877987237

/-!
# A036590: Number of binary rooted trees with n nodes and height at most 7.

The programs for A036590, there is no canonical definition to state claims against.
-/

/-! ## A036590.P12724578905252878629

`A036591(n)-A036597(n)`
-/

namespace A036590.P12724578905252878629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n - A036597 n

end

end A036590.P12724578905252878629

/-! ## A036590.P9630315693193720452

`A036592(n)-(A036598(n)+A036597(n))`
-/

namespace A036590.P9630315693193720452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036592 n - (A036598 n + A036597 n)

end

end A036590.P9630315693193720452

/-! ## A036590.P11920305946364427988

`A036591(n)+A036597(n)*A057428(n)`
-/

namespace A036590.P11920305946364427988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n + A036597 n * A057428 n

end

end A036590.P11920305946364427988

/-! ## A036590.P14918259065525079076

`A036591(n)+A036597(n)*A134824(n)`
-/

namespace A036590.P14918259065525079076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n + A036597 n * A134824 n

end

end A036590.P14918259065525079076

/-! ## A036590.P8399163010803648817

`A036596(n)+A036589(n)`
-/

namespace A036590.P8399163010803648817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036596 n + A036589 n

end

end A036590.P8399163010803648817

/-! ## A036590.P10873548358600183979

`A036589(n)-A036596(n)*A134824(n)`
-/

namespace A036590.P10873548358600183979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036589 n - A036596 n * A134824 n

end

end A036590.P10873548358600183979

/-!
# A036591: Number of binary rooted trees with n nodes and height at most 8.

The programs for A036591, there is no canonical definition to state claims against.
-/

/-! ## A036591.P6795156493050077190

`A036592(n)-A036598(n)`
-/

namespace A036591.P6795156493050077190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036592 n - A036598 n

end

end A036591.P6795156493050077190

/-! ## A036591.P9424686965756070979

`A036592(n)+A036598(n)*A134824(n)`
-/

namespace A036591.P9424686965756070979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036592 n + A036598 n * A134824 n

end

end A036591.P9424686965756070979

/-! ## A036591.P13120675120925792356

`A036597(n)+A036590(n)`
-/

namespace A036591.P13120675120925792356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036597 n + A036590 n

end

end A036591.P13120675120925792356

/-! ## A036591.P16082402623519628833

`A036590(n)-A036597(n)*A134824(n)`
-/

namespace A036591.P16082402623519628833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036590 n - A036597 n * A134824 n

end

end A036591.P16082402623519628833

/-! ## A036591.P11464716762144649815

`A036589(n)+A036597(n)+A036596(n)`
-/

namespace A036591.P11464716762144649815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036589 n + (A036597 n + A036596 n)

end

end A036591.P11464716762144649815

/-!
# A036592: Number of binary rooted trees with n nodes and height at most 9.

The programs for A036592, there is no canonical definition to state claims against.
-/

/-! ## A036592.P17958780288028546264

`A036598(n)+A036591(n)`
-/

namespace A036592.P17958780288028546264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036598 n + A036591 n

end

end A036592.P17958780288028546264

/-! ## A036592.P16440163127266665858

`A036591(n)-A036598(n)*A057428(n)`
-/

namespace A036592.P16440163127266665858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n - A036598 n * A057428 n

end

end A036592.P16440163127266665858

/-! ## A036592.P417193654845228417

`A036591(n)-A036598(n)*A134824(n)`
-/

namespace A036592.P417193654845228417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n - A036598 n * A134824 n

end

end A036592.P417193654845228417

/-! ## A036592.P10784127699881829402

`A036590(n)+A036598(n)+A036597(n)`
-/

namespace A036592.P10784127699881829402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036590 n + (A036598 n + A036597 n)

end

end A036592.P10784127699881829402

/-! ## A036592.P3328672309600798106

`A036598(n)+A036589(n)+A036597(n)+A036596(n)`
-/

namespace A036592.P3328672309600798106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036598 n + (A036589 n + (A036597 n + A036596 n))

end

end A036592.P3328672309600798106

/-!
# A036594: Number of binary rooted trees with n nodes and height exactly 5.

The programs for A036594, there is no canonical definition to state claims against.
-/

/-! ## A036594.P14816924734338271201

`A036588(n)-A036587(n)`
-/

namespace A036594.P14816924734338271201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036588 n - A036587 n

end

end A036594.P14816924734338271201

/-! ## A036594.P16849432871687582854

`A036602(n+31)-A036587(n)`
-/

namespace A036594.P16849432871687582854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036602 (n + 31) - A036587 n

end

end A036594.P16849432871687582854

/-! ## A036594.P1080037047521060061

`A036589(n)-(A036595(n)+A036587(n))`
-/

namespace A036594.P1080037047521060061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036589 n - (A036595 n + A036587 n)

end

end A036594.P1080037047521060061

/-! ## A036594.P11481581113695893637

`A036589(n)-A036595(n)-A036587(A254667(n))`
-/

namespace A036594.P11481581113695893637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036589 n - A036595 n - A036587 (A254667 n).toNat

end

end A036594.P11481581113695893637

/-! ## A036594.P4718246542903918434

`A036590(n)-(A036596(n)+A036595(n))-A036587(n)`
-/

namespace A036594.P4718246542903918434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036590 n - (A036596 n + A036595 n) - A036587 n

end

end A036594.P4718246542903918434

/-!
# A036595: Number of binary rooted trees with n nodes and height exactly 6.

The programs for A036595, there is no canonical definition to state claims against.
-/

/-! ## A036595.P11038958381527717827

`A036589(n)-A036588(n)`
-/

namespace A036595.P11038958381527717827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036589 n - A036588 n

end

end A036595.P11038958381527717827

/-! ## A036595.P5832027614592455990

`A036602(n+63)-A036588(n)`
-/

namespace A036595.P5832027614592455990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036602 (n + 63) - A036588 n

end

end A036595.P5832027614592455990

/-! ## A036595.P10063291477497684519

`A036590(n)-(A036596(n)+A036588(n))`
-/

namespace A036595.P10063291477497684519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036590 n - (A036596 n + A036588 n)

end

end A036595.P10063291477497684519

/-! ## A036595.P10297519196150588716

`A036590(n)-A036596(n)-A036588(A254667(n))`
-/

namespace A036595.P10297519196150588716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036590 n - A036596 n - A036588 (A254667 n).toNat

end

end A036595.P10297519196150588716

/-! ## A036595.P1014082158655623951

`A036591(n)-(A036597(n)+A036596(n))-A036588(n)`
-/

namespace A036595.P1014082158655623951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n - (A036597 n + A036596 n) - A036588 n

end

end A036595.P1014082158655623951

/-!
# A036596: Number of binary rooted trees with n nodes and height exactly 7.

The programs for A036596, there is no canonical definition to state claims against.
-/

/-! ## A036596.P15678359594546009263

`A036590(n)-A036589(n)`
-/

namespace A036596.P15678359594546009263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036590 n - A036589 n

end

end A036596.P15678359594546009263

/-! ## A036596.P2918332433832327192

`A036591(n)-(A036597(n)+A036589(n))`
-/

namespace A036596.P2918332433832327192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n - (A036597 n + A036589 n)

end

end A036596.P2918332433832327192

/-! ## A036596.P2987964222159498886

`A036591(n)-A036597(n)-A036589(A254667(n))`
-/

namespace A036596.P2987964222159498886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n - A036597 n - A036589 (A254667 n).toNat

end

end A036596.P2987964222159498886

/-! ## A036596.P16209093356940177245

`A036591(A028310(n))%(A036597(n)+A036589(n))`
-/

namespace A036596.P16209093356940177245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A036591 (A028310 n).toNat) (A036597 n + A036589 n)

end

end A036596.P16209093356940177245

/-! ## A036596.P9699019622435918526

`A036592(n)-(A036598(n)+A036597(n))-A036589(n)`
-/

namespace A036596.P9699019622435918526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036592 n - (A036598 n + A036597 n) - A036589 n

end

end A036596.P9699019622435918526

/-!
# A036597: Number of binary rooted trees with n nodes and height exactly 8.

The programs for A036597, there is no canonical definition to state claims against.
-/

/-! ## A036597.P17996890832549332292

`A036591(n)-A036590(n)`
-/

namespace A036597.P17996890832549332292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n - A036590 n

end

end A036597.P17996890832549332292

/-! ## A036597.P16206472362772478797

`A036592(n)-(A036598(n)+A036590(n))`
-/

namespace A036597.P16206472362772478797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036592 n - (A036598 n + A036590 n)

end

end A036597.P16206472362772478797

/-! ## A036597.P15061292654226715836

`A036591(n)-(A036596(n)+A036589(n))`
-/

namespace A036597.P15061292654226715836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n - (A036596 n + A036589 n)

end

end A036597.P15061292654226715836

/-! ## A036597.P9905343745203588186

`A036592(n)-A036598(n)-(A036596(n)+A036589(n))`
-/

namespace A036597.P9905343745203588186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036592 n - A036598 n - (A036596 n + A036589 n)

end

end A036597.P9905343745203588186

/-! ## A036597.P10612744026418096392

`A036591(n)-(A036589(n)-A036596(n)*A134824(n))`
-/

namespace A036597.P10612744026418096392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036591 n - (A036589 n - A036596 n * A134824 n)

end

end A036597.P10612744026418096392

/-!
# A036598: Number of binary rooted trees with n nodes and height exactly 9.

The programs for A036598, there is no canonical definition to state claims against.
-/

/-! ## A036598.P14831870149240595331

`A036592(n)-A036591(n)`
-/

namespace A036598.P14831870149240595331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036592 n - A036591 n

end

end A036598.P14831870149240595331

/-! ## A036598.P14931622594212070159

`A036592(n)-(A036597(n)+A036590(n))`
-/

namespace A036598.P14931622594212070159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036592 n - (A036597 n + A036590 n)

end

end A036598.P14931622594212070159

/-! ## A036598.P7715001514011400885

`A036592(n)-(A036590(n)-A036597(n)*A134824(n))`
-/

namespace A036598.P7715001514011400885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036592 n - (A036590 n - A036597 n * A134824 n)

end

end A036598.P7715001514011400885

/-! ## A036598.P8585232612136540616

`A036592(n)-(A036589(n)+A036597(n)+A036596(n))`
-/

namespace A036598.P8585232612136540616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036592 n - (A036589 n + (A036597 n + A036596 n))

end

end A036598.P8585232612136540616

/-! ## A036598.P3721234252451560055

`A329456(A036424(n))`
-/

namespace A036598.P3721234252451560055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329456 (A036424 n).toNat

end

end A036598.P3721234252451560055

/-!
# A036599: Number of binary rooted trees with n nodes and height exactly 10.

The programs for A036599, there is no canonical definition to state claims against.
-/

/-! ## A036599.P11619002508856183560

`∑[∑[A000194(A055024(n))]]`
-/

namespace A036599.P11619002508856183560
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A055024 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A036599.P11619002508856183560

/-! ## A036599.P5778101218688222804

`Δ[A036600(n)]-A107846(A023425(n))`
-/

namespace A036599.P5778101218688222804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036600 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A107846 (A023425 n).toNat

end

end A036599.P5778101218688222804

/-! ## A036599.P13058135292288469331

`A262040(C(floor(n-atan(n)), 8))`
-/

namespace A036599.P13058135292288469331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262040 (Nat.choose ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat 8)

end

end A036599.P13058135292288469331

/-! ## A036599.P2610717995459058619

`A329200(C(floor(n-atan(n)), 8))`
-/

namespace A036599.P2610717995459058619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329200 (Nat.choose ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat 8)

end

end A036599.P2610717995459058619

/-! ## A036599.P5469132981618489056

`Δ[Δ[A178334(8*12*C(n, 12))]]`
-/

namespace A036599.P5469132981618489056
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 (8 * (12 * Nat.choose n 12))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A036599.P5469132981618489056

