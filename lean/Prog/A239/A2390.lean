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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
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
import Seq.B002.C007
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
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A239000: Number of partitions of n using Fibonacci numbers > 2.

The programs for A239000, there is no canonical definition to state claims against.
-/

/-! ## A239000.P4461904475070775170

`A102683(A022087(n))+A025836(n)`
-/

namespace A239000.P4461904475070775170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102683 (A022087 n).toNat + A025836 n

end

end A239000.P4461904475070775170

/-! ## A239000.P8296593139729251048

`A277264(lt[A046782(3*(n+1)), A046771(n)])`
-/

namespace A239000.P8296593139729251048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046782 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046771 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277264 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A239000.P8296593139729251048

/-! ## A239000.P9100826092532451073

`A200650(n+1)+∑{e}[A193649(n), (3%#)%3]`
-/

namespace A239000.P9100826092532451073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193649 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200650 (n + 1) + ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, 3 % Nat.factorization (f1 n).natAbs p % 3 : ℕ) : ℤ)

end

end A239000.P9100826092532451073

/-! ## A239000.P7205960052037969000

`A025836(n)+A010894(A165355(n))`
-/

namespace A239000.P7205960052037969000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025836 n + A010894 ((A165355 n).toNat + 21)

end

end A239000.P7205960052037969000

/-! ## A239000.P3834839557552326648

`A104637(A110267(n))`
-/

namespace A239000.P3834839557552326648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104637 (A110267 n).toNat

end

end A239000.P3834839557552326648

/-!
# A239001: Irregular triangular array read by rows: row n gives a list of the partitions of n into Fibonacci numbers.

The programs for A239001, there is no canonical definition to state claims against.
-/

/-! ## A239001.P16462298161468846434

`A080577(lt[A330607(n), A173676(2*n)²])`
-/

namespace A239001.P16462298161468846434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330607 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173676 (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080577 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A239001.P16462298161468846434

/-! ## A239001.P9811327818204276414

`A036037(∑[A294335(A240201(n))])`
-/

namespace A239001.P9811327818204276414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294335 (A240201 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036037 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A239001.P9811327818204276414

/-! ## A239001.P4824155765929474832

`A330370(∑[A083888(A075164(n+1))])`
-/

namespace A239001.P4824155765929474832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083888 (A075164 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330370 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A239001.P4824155765929474832

/-! ## A239001.P13682723028970794198

`A181317(∑[A123264(A252503(n+1))])`
-/

namespace A239001.P13682723028970794198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123264 (A252503 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181317 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A239001.P13682723028970794198

/-! ## A239001.P193014143614528265

`filter[A080577(n+1), A272965(A000666(#))]`
-/

namespace A239001.P193014143614528265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080577 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A272965 (A000666 (f1 j).toNat).toNat = 1) n)

end

end A239001.P193014143614528265

/-!
# A239002: Number of partitions of n into distinct parts all of which are Fibonacci numbers greater than 1.

The programs for A239002, there is no canonical definition to state claims against.
-/

/-! ## A239002.P7544182075611660658

`A000119(n)-a(n-1)` with `a(0)=1`
-/

namespace A239002.P7544182075611660658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000119 n - a (n - 1)

end

end A239002.P7544182075611660658

/-! ## A239002.P4150553670979432075

`A303903(n)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A239002.P4150553670979432075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A303903 n + a (n - 2)

end

end A239002.P4150553670979432075

/-! ## A239002.P10565116206256964345

`A103344(A195173(n))`
-/

namespace A239002.P10565116206256964345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103344 (A195173 n).toNat

end

end A239002.P10565116206256964345

/-! ## A239002.P3773306623058508690

`A093998(n)+A093997(n)-a(n-1)` with `a(0)=1`
-/

namespace A239002.P3773306623058508690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A093998 n + A093997 n - a (n - 1)

end

end A239002.P3773306623058508690

/-! ## A239002.P16707511204645409675

`A350240(n+2)-A000119(n+2)`
-/

namespace A239002.P16707511204645409675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350240 (n + 2) - A000119 (n + 2)

end

end A239002.P16707511204645409675

/-! ## A239002.P4734973515118249179

`A294203(A063732(n+1))`
-/

namespace A239002.P4734973515118249179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294203 (A063732 (n + 1)).toNat

end

end A239002.P4734973515118249179

/-! ## A239002.P6237108663779344414

`A239003(∑[Δ[floor(ϕ*n)]!]-1)`
-/

namespace A239002.P6237108663779344414
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239003 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A239002.P6237108663779344414

/-! ## A239002.P8717410788467956032

`A350240(n)+A000119(n)-A000121(n)`
-/

namespace A239002.P8717410788467956032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350240 n + A000119 n - A000121 n

end

end A239002.P8717410788467956032

/-! ## A239002.P13579381090526672494

`A000121(n+1)-A350240(n+1)`
-/

namespace A239002.P13579381090526672494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000121 (n + 1) - A350240 (n + 1)

end

end A239002.P13579381090526672494

/-! ## A239002.P3589787994640315878

`A003263(A247431(n+1))`
-/

namespace A239002.P3589787994640315878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003263 (A247431 (n + 1)).toNat

end

end A239002.P3589787994640315878

/-!
# A239003: Number of partitions of n into distinct Fibonacci numbers that are all greater than 2.

The programs for A239003, there is no canonical definition to state claims against.
-/

/-! ## A239003.P10084982469157437973

`A239002(n)-a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A239003.P10084982469157437973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A239002 n - a (n - 2)

end

end A239003.P10084982469157437973

/-! ## A239003.P5956859646424191553

`A303903(n)*A380151(n+1)`
-/

namespace A239003.P5956859646424191553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303903 n * A380151 (n + 1)

end

end A239003.P5956859646424191553

/-! ## A239003.P13321218599993441666

`A294203(A287665(n+1)-(2*n+1))`
-/

namespace A239003.P13321218599993441666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294203 (A287665 (n + 1) - (2 * n + 1 : ℤ)).toNat

end

end A239003.P13321218599993441666

/-! ## A239003.P3261477090487231111

`A005614(n)*A239002(ceil((n+1)/ϕ-and(1, 2*n+1)))`
-/

namespace A239003.P3261477090487231111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005614 n * A239002 ⌈(n + 1 : ℝ) / Real.goldenRatio - (Nat.land 1 (2 * n + 1) : ℝ)⌉.toNat

end

end A239003.P3261477090487231111

/-! ## A239003.P11117600764538640412

`A239002(A005206(n))%(A239002(n)+1)`
-/

namespace A239003.P11117600764538640412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A239002 (A005206 n).toNat) (A239002 n + 1)

end

end A239003.P11117600764538640412

/-! ## A239003.P3576808039206608546

`A000119(∑[A003849(n)])*A003849(n+1)`
-/

namespace A239003.P3576808039206608546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000119 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A003849 (n + 1)

end

end A239003.P3576808039206608546

/-! ## A239003.P6306316640116491088

`A239002(A002251(n)+2*A114986(n))`
-/

namespace A239003.P6306316640116491088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239002 (A002251 n + 2 * A114986 n).toNat

end

end A239003.P6306316640116491088

/-! ## A239003.P3541619316653429498

`A239002(A004956(n)+2)`
-/

namespace A239003.P3541619316653429498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239002 (A004956 n + 2).toNat

end

end A239003.P3541619316653429498

/-! ## A239003.P9551305251730637752

`A239002(A367065(n+1))`
-/

namespace A239003.P9551305251730637752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239002 (A367065 (n + 1)).toNat

end

end A239003.P9551305251730637752

/-! ## A239003.P2956563285589130141

`A104451(A276878(n+2))`
-/

namespace A239003.P2956563285589130141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104451 (A276878 (n + 2)).toNat

end

end A239003.P2956563285589130141

/-!
# A239004: Number of partitions of n having twice as many even parts as odd.

The programs for A239004, there is no canonical definition to state claims against.
-/

/-! ## A239004.P14054522520004652864

`A024375(A285818(n))`
-/

namespace A239004.P14054522520004652864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024375 (A285818 n).toNat

end

end A239004.P14054522520004652864

/-! ## A239004.P529375114118340127

`∑{e}[A277420(A263352(n)), #]`
-/

namespace A239004.P529375114118340127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277420 (A263352 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A239004.P529375114118340127

/-! ## A239004.P7742003895949538046

`A255270(A279599(n))-A255270(n)`
-/

namespace A239004.P7742003895949538046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255270 (A279599 n).toNat - A255270 n

end

end A239004.P7742003895949538046

/-! ## A239004.P6406422431027570386

`and(A007093(A006820(n)), A210959(n+1))`
-/

namespace A239004.P6406422431027570386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007093 (A006820 n).toNat) (A210959 (n + 1))

end

end A239004.P6406422431027570386

/-!
# A239005: Signed version of the Seidel triangle for the Euler numbers, read by rows.

The programs for A239005, there is no canonical definition to state claims against.
-/

/-! ## A239005.P15121222622135727131

`Δ[A010751(n)]*A236935(n)`
-/

namespace A239005.P15121222622135727131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010751 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A236935 n

end

end A239005.P15121222622135727131

/-! ## A239005.P18241049122828071878

`A008280(n)*A057077(A003056(n))`
-/

namespace A239005.P18241049122828071878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008280 n * A057077 (A003056 n).toNat

end

end A239005.P18241049122828071878

/-! ## A239005.P11305091592062445938

`A008280(n)*A117440(A057944(n))`
-/

namespace A239005.P11305091592062445938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008280 n * A117440 (A057944 n).toNat

end

end A239005.P11305091592062445938

/-! ## A239005.P16049120896266468618

`A008280(n)*A057077(A163352(n))`
-/

namespace A239005.P16049120896266468618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008280 n * A057077 (A163352 n).toNat

end

end A239005.P16049120896266468618

/-! ## A239005.P1469173814658613204

`A015343(A003056(n))*A236935(n)`
-/

namespace A239005.P1469173814658613204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015343 (A003056 n).toNat * A236935 n

end

end A239005.P1469173814658613204

/-! ## A239005.P14488264086820988555

`A066170(A057944(n))*A236935(n)`
-/

namespace A239005.P14488264086820988555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066170 (A057944 n).toNat * A236935 n

end

end A239005.P14488264086820988555

/-! ## A239005.P1352922929841929521

`A033999(abs(A114327(n)))*A236935(n)`
-/

namespace A239005.P1352922929841929521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 |A114327 n|.toNat * A236935 n

end

end A239005.P1352922929841929521

/-! ## A239005.P2479853118184892620

`A033999(A114327(n)²)*A236935(n)`
-/

namespace A239005.P2479853118184892620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A114327 n ^ 2).toNat * A236935 n

end

end A239005.P2479853118184892620

/-! ## A239005.P12252996219740145375

`A087960(A114327(n)²)*A236935(n)`
-/

namespace A239005.P12252996219740145375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 (A114327 n ^ 2).toNat * A236935 n

end

end A239005.P12252996219740145375

/-! ## A239005.P13273016148105853188

`A015343(A003057(n+2))*A236935(n)`
-/

namespace A239005.P13273016148105853188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015343 (A003057 (n + 2)).toNat * A236935 n

end

end A239005.P13273016148105853188

/-!
# A239009: Exponents m such that the decimal expansion of 4^m exhibits its first zero from the right later than any previous exponent.

The programs for A239009, there is no canonical definition to state claims against.
-/

/-! ## A239009.P6124118371108380249

`eq[A320038(A083382(n+4)), A366461(n+1)]`
-/

namespace A239009.P6124118371108380249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320038 (A083382 (n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366461 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A239009.P6124118371108380249

/-! ## A239009.P4826119872066782560

`A051204(A076212(n+1)%(A048674(n+4)+1))`
-/

namespace A239009.P4826119872066782560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051204 (Int.tmod (A076212 (n + 1)) (A048674 (n + 4) + 1)).toNat

end

end A239009.P4826119872066782560

/-!
# A239010: Exponents m such that the decimal expansion of 5^m exhibits its first zero from the right later than any previous exponent.

The programs for A239010, there is no canonical definition to state claims against.
-/

/-! ## A239010.P13876302746109683116

`record[A085253(n+1)-A195848(n)]`
-/

namespace A239010.P13876302746109683116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085253 (n + 1) - A195848 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239010.P13876302746109683116

/-! ## A239010.P13376164381742301259

`eq[A284001(A017884(n)), A324350(3*n+1)]`
-/

namespace A239010.P13376164381742301259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284001 (A017884 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324350 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A239010.P13376164381742301259

/-!
# A239012: Exponents m such that the decimal expansion of 7^m exhibits its first zero from the right later than any previous exponent.

The programs for A239012, there is no canonical definition to state claims against.
-/

/-! ## A239012.P6583180002336005454

`A003986(A001868(n)-A000213(n))`
-/

namespace A239012.P6583180002336005454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003986 (A001868 n - A000213 n).toNat

end

end A239012.P6583180002336005454

/-!
# A239013: Exponents m such that the decimal expansion of 8^m exhibits its first zero from the right later than any previous exponent.

The programs for A239013, there is no canonical definition to state claims against.
-/

/-! ## A239013.P12361488780968352382

`eq[char[A112115(n+1)], A027870(3*n)]`
-/

namespace A239013.P12361488780968352382
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112115 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027870 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A239013.P12361488780968352382

/-! ## A239013.P7856640665663391705

`A030704(n+2)%(3^n)`
-/

namespace A239013.P7856640665663391705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030704 (n + 2)) (3 ^ n : ℤ)

end

end A239013.P7856640665663391705

/-! ## A239013.P6810343735522684005

`record[xor(-char[1], A030704(n+1))]`
-/

namespace A239013.P6810343735522684005
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)) (A030704 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239013.P6810343735522684005

/-! ## A239013.P10068154257193041690

`A030704(ceil(abs(sin(n)))+n+1)`
-/

namespace A239013.P10068154257193041690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030704 (⌈|Real.sin (n : ℝ)|⌉ + (n + 1 : ℤ)).toNat

end

end A239013.P10068154257193041690

/-!
# A239015: Exponents m such that the decimal expansion of 11^m exhibits its first zero from the right later than any previous exponent.

The programs for A239015, there is no canonical definition to state claims against.
-/

/-! ## A239015.P10710279094073612287

`∪[Δ[A025012(2*n+1)], A030706(n)]`
-/

namespace A239015.P10710279094073612287
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025012 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030706 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A239015.P10710279094073612287

/-! ## A239015.P2547614869817868205

`∪[∏[A396314(2*n+1)], A030706(n)]`
-/

namespace A239015.P2547614869817868205
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396314 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030706 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A239015.P2547614869817868205

/-! ## A239015.P7051430104822436716

`∪[A030706(n), A396314(A005153(2*(n+1)))]`
-/

namespace A239015.P7051430104822436716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396314 (A005153 (2 * (n + 1))).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A239015.P7051430104822436716

/-! ## A239015.P15039217995457758460

`A030706(n)-A281462(n+1)`
-/

namespace A239015.P15039217995457758460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030706 (n + 1) - A281462 (n + 1)

end

end A239015.P15039217995457758460

/-! ## A239015.P997447827770767913

`lt[A002865(n), A331223(n+1)]`
-/

namespace A239015.P997447827770767913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331223 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239015.P997447827770767913

/-!
# A239016: Numbers not larger than any rotation of their digits.

The programs for A239016, there is no canonical definition to state claims against.
-/

/-! ## A239016.P6854710515837839964

`lt[abs(A097601(n)), n+1]`
-/

namespace A239016.P6854710515837839964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A097601 n|

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A239016.P6854710515837839964

/-! ## A239016.P13693558828049971568

`lt[A193581(n), A136701(n)]`
-/

namespace A239016.P13693558828049971568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193581 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136701 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239016.P13693558828049971568

/-! ## A239016.P15177264449024826889

`lt[A193581(n), A226378(n)]`
-/

namespace A239016.P15177264449024826889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193581 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226378 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239016.P15177264449024826889

/-! ## A239016.P14501171732942575245

`lt[A097601(n)², A045918(n)]`
-/

namespace A239016.P14501171732942575245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097601 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045918 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239016.P14501171732942575245

/-! ## A239016.P1324158843118375145

`lt[A097601(n)², A047842(n)]`
-/

namespace A239016.P1324158843118375145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097601 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047842 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239016.P1324158843118375145

/-! ## A239016.P1977016055828999238

`lt[A097601(n)², A326851(n)]`
-/

namespace A239016.P1977016055828999238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097601 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326851 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239016.P1977016055828999238

/-! ## A239016.P7403363069637782326

`lt[A193581(n)², A366804(n)]`
-/

namespace A239016.P7403363069637782326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193581 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366804 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239016.P7403363069637782326

/-! ## A239016.P5300538629058205151

`lt[A193581(n), A251683(n+1)]`
-/

namespace A239016.P5300538629058205151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193581 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251683 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239016.P5300538629058205151

/-! ## A239016.P1871391286713493264

`lt[A193581(n)-A061358(n), 2]`
-/

namespace A239016.P1871391286713493264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193581 n - A061358 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A239016.P1871391286713493264

/-! ## A239016.P13394640721249625208

`lt[A097601(n)², A024916(n+1)]`
-/

namespace A239016.P13394640721249625208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097601 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024916 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239016.P13394640721249625208

/-!
# A239017: List of primitive words on {1,2,3}.

The programs for A239017, there is no canonical definition to state claims against.
-/

/-! ## A239017.P12765976685258640883

`A007932(A101886(n+1)%A324947(n+4))`
-/

namespace A239017.P12765976685258640883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007932 (Int.tmod (A101886 (n + 1)) (A324947 (n + 4))).toNat

end

end A239017.P12765976685258640883

/-! ## A239017.P16271023135588686876

`eq[A064770(n), A351653(n)]`
-/

namespace A239017.P16271023135588686876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064770 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351653 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A239017.P16271023135588686876

/-! ## A239017.P2062133199156351122

`eq[A351870(n), A397694(n)]`
-/

namespace A239017.P2062133199156351122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351870 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397694 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A239017.P2062133199156351122

/-! ## A239017.P16680246343266085085

`record[A137564(A239018(n+1))]`
-/

namespace A239017.P16680246343266085085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 (A239018 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239017.P16680246343266085085

/-! ## A239017.P3180980404509209397

`∩[A007090(n), A392969(n+1)]`
-/

namespace A239017.P3180980404509209397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239017.P3180980404509209397

/-!
# A239018: Non-primitive words on {1,2,3}.

The programs for A239018, the canonical program `A239018.P12242242400328988881` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239018 has offset 1).

The definition of A239018 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 135 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239018.P12242242400328988881

`∩[A007932(n+1), A239019(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A239018

/-- `∩[A007932(n+1), A239019(n+1)]` -/
def P12242242400328988881.Spec : Prop :=
  ∀ n, (P12242242400328988881.a n : ℤ) = A239018 (n + 1)

theorem P12242242400328988881.correct : P12242242400328988881.Spec := by
  intro n
  simp only [A239018, Nat.add_sub_cancel]

end A239018

/-! ## A239018.P735656563086303523

`∩[A007090(A023705(n+1)), A239019(n+1)]`
-/

namespace A239018.P735656563086303523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 (A023705 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239019 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239018.P735656563086303523

namespace A239018

/-- `∩[A007090(A023705(n+1)), A239019(n+1)]` -/
def P735656563086303523.Spec : Prop :=
  ∀ n, (P735656563086303523.a n : ℤ) = A239018 (n + 1)

end A239018

/-! ## A239018.P17417819768238670146

`A007090(∩[A023705(n+1), A321513(n+1)])`
-/

namespace A239018.P17417819768238670146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023705 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321513 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A239018.P17417819768238670146

namespace A239018

/-- `A007090(∩[A023705(n+1), A321513(n+1)])` -/
def P17417819768238670146.Spec : Prop :=
  ∀ n, P17417819768238670146.a n = A239018 (n + 1)

end A239018

/-!
# A239019: Numbers which are not primitive words over the alphabet {0,...,9} (when written in base 10).

The programs for A239019, the canonical program `A239019.P9482424271055956090` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239019 has offset 1).

The definition of A239019 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 108 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239019.P9482424271055956090

`A028310(∪[A020338(n+1), A074842(n+1)])`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A239019

/-- `A028310(∪[A020338(n+1), A074842(n+1)])` -/
def P9482424271055956090.Spec : Prop :=
  ∀ n, P9482424271055956090.a n = A239019 (n + 1)

theorem P9482424271055956090.correct : P9482424271055956090.Spec := by
  intro n
  simp only [A239019, Nat.add_sub_cancel]

end A239019

/-!
# A239023: Number of n X n 0..2 arrays with no element equal to the sum of elements to its left or one plus the sum of the elements above it, modulo 3.

The programs for A239023, there is no canonical definition to state claims against.
-/

/-! ## A239023.P10354334764742524572

`A239030((n+1)²+n²)`
-/

namespace A239023.P10354334764742524572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 ((n + 1) ^ 2 + n ^ 2)

end

end A239023.P10354334764742524572

/-! ## A239023.P15825657451504938068

`record[gcd(A114327(n), A239030(n+1))]`
-/

namespace A239023.P15825657451504938068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A239030 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239023.P15825657451504938068

/-!
# A239024: Number of n X 2 0..2 arrays with no element equal to the sum of elements to its left or one plus the sum of elements above it, modulo 3.

The programs for A239024, the canonical program `A239024.P1845100379353116248` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239024 has offset 1).

The definition of A239024 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239024.P1845100379353116248

`ogf((1+3x-x^2-4x^3)/(1-5x^2+4x^4))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239024

/-- `ogf((1+3x-x^2-4x^3)/(1-5x^2+4x^4))` -/
def P1845100379353116248.Spec : Prop :=
  ∀ n, P1845100379353116248.a n = A239024 (n + 1)

theorem P1845100379353116248.correct : P1845100379353116248.Spec := by
  intro n
  simp only [A239024, Nat.add_sub_cancel]

end A239024

/-! ## A239024.P15874596040771287393

`5*a(n-2)-4*a(n-4)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=11`
-/

namespace A239024.P15874596040771287393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 4, 11] fun n a =>
  5 * a (n - 2) - 4 * a (n - 4)

end

end A239024.P15874596040771287393

namespace A239024

/-- `5*a(n-2)-4*a(n-4)` -/
def P15874596040771287393.Spec : Prop :=
  ∀ n, P15874596040771287393.a n = A239024 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15874596040771287393.correct : P15874596040771287393.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239024, Nat.add_sub_cancel, A239024.P15874596040771287393.a, A239024.P1845100379353116248.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A239024

/-! ## A239024.P4331491241528322346

`(2+(-2)^(n+1)+2*(-1)^(n+1)+7*2^(n+1))/12`
-/

namespace A239024.P4331491241528322346
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 + (-2) ^ (n + 1) + 2 * (-1) ^ (n + 1) + (7 * 2 ^ (n + 1) : ℤ) : ℚ) / 12

end

end A239024.P4331491241528322346

namespace A239024

/-- `(2+(-2)^(n+1)+2*(-1)^(n+1)+7*2^(n+1))/12` -/
def P4331491241528322346.Spec : Prop :=
  ∀ n, P4331491241528322346.a n = (A239024 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4331491241528322346.correct : P4331491241528322346.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239024, Nat.add_sub_cancel, A239024.P4331491241528322346.a, A239024.P1845100379353116248.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A239024

/-! ## A239024.P11312179453798169338

`4*a(n-2)-n%2` with `a(0)=1, a(1)=3`
-/

namespace A239024.P11312179453798169338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  4 * a (n - 2) - ((n % 2 : ℕ) : ℤ)

end

end A239024.P11312179453798169338

namespace A239024

/-- `4*a(n-2)-n%2` -/
def P11312179453798169338.Spec : Prop :=
  ∀ n, P11312179453798169338.a n = A239024 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11312179453798169338.correct : P11312179453798169338.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239024, Nat.add_sub_cancel, A239024.P11312179453798169338.a, A239024.P1845100379353116248.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A239024

/-! ## A239024.P14984378151570477638

`4*a(n-2)-and(1, n)` with `a(0)=1, a(1)=3`
-/

namespace A239024.P14984378151570477638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  4 * a (n - 2) - (Nat.land 1 n : ℤ)

end

end A239024.P14984378151570477638

namespace A239024

/-- `4*a(n-2)-and(1, n)` -/
def P14984378151570477638.Spec : Prop :=
  ∀ n, P14984378151570477638.a n = A239024 (n + 1)

end A239024

/-! ## A239024.P11912907284620789159

`gcd(2, n)+4*a(n-2)-2` with `a(0)=1, a(1)=3`
-/

namespace A239024.P11912907284620789159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (Nat.gcd 2 n : ℤ) + (4 * a (n - 2) - 2)

end

end A239024.P11912907284620789159

namespace A239024

/-- `gcd(2, n)+4*a(n-2)-2` -/
def P11912907284620789159.Spec : Prop :=
  ∀ n, P11912907284620789159.a n = A239024 (n + 1)

end A239024

/-! ## A239024.P1115568337757958989

`A134683(n)+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A239024.P1115568337757958989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A134683 n + a (n - 2)

end

end A239024.P1115568337757958989

namespace A239024

/-- `A134683(n)+a(n-2)` -/
def P1115568337757958989.Spec : Prop :=
  ∀ n, P1115568337757958989.a n = A239024 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1115568337757958989.correct : P1115568337757958989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239024] [A239024.P1115568337757958989.a, A239024.P1845100379353116248.a] [A134683, A134683.P11125802794986698461.a]

end A239024

/-! ## A239024.P10982138227066691445

`A135318(A014601(n)+1)`
-/

namespace A239024.P10982138227066691445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135318 (A014601 n + 1).toNat

end

end A239024.P10982138227066691445

namespace A239024

/-- `A135318(A014601(n)+1)` -/
def P10982138227066691445.Spec : Prop :=
  ∀ n, P10982138227066691445.a n = A239024 (n + 1)

end A239024

/-! ## A239024.P3754427743578646840

`A375476(A047238(n+2))`
-/

namespace A239024.P3754427743578646840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375476 (A047238 (n + 2)).toNat

end

end A239024.P3754427743578646840

namespace A239024

/-- `A375476(A047238(n+2))` -/
def P3754427743578646840.Spec : Prop :=
  ∀ n, P3754427743578646840.a n = A239024 (n + 1)

end A239024

/-! ## A239024.P5427524953364492539

`A128209(n)+A084184(n)`
-/

namespace A239024.P5427524953364492539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128209 n + A084184 n

end

end A239024.P5427524953364492539

namespace A239024

/-- `A128209(n)+A084184(n)` -/
def P5427524953364492539.Spec : Prop :=
  ∀ n, P5427524953364492539.a n = A239024 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5427524953364492539.correct : P5427524953364492539.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239024, Nat.add_sub_cancel, A239024.P5427524953364492539.a, A239024.P1845100379353116248.a, A084184, A084184.P1262505878033911118.a, A128209, A128209.P17254602738778112197.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 3, -1, -4] [1, 0, -5, 0, 4] [1] [1, 0, -5, 0, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -3] [1, -2, -1, 2] [1, 2] [1, 0, -5, 0, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239024

/-! ## A239024.P14655287025910155951

`A155944(n)+A131588(n)`
-/

namespace A239024.P14655287025910155951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155944 n + A131588 n

end

end A239024.P14655287025910155951

namespace A239024

/-- `A155944(n)+A131588(n)` -/
def P14655287025910155951.Spec : Prop :=
  ∀ n, P14655287025910155951.a n = A239024 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14655287025910155951.correct : P14655287025910155951.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239024, Nat.add_sub_cancel, A239024.P14655287025910155951.a, A239024.P1845100379353116248.a, A131588, A131588.P5029553064527484055.a, A155944, A155944.P5387461706839836261.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 3, -1, -4] [1, 0, -5, 0, 4] [1] [1, 0, -5, 0, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239024

/-! ## A239024.P6107674022573120692

`A001045(n)+A084184(n)+1`
-/

namespace A239024.P6107674022573120692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n + (A084184 n + 1)

end

end A239024.P6107674022573120692

namespace A239024

/-- `A001045(n)+A084184(n)+1` -/
def P6107674022573120692.Spec : Prop :=
  ∀ n, P6107674022573120692.a n = A239024 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6107674022573120692.correct : P6107674022573120692.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239024] [A239024.P6107674022573120692.a, A239024.P1845100379353116248.a] [A001045, A001045.P7867134490160464591.a, A084184, A084184.P1262505878033911118.a]

end A239024

/-! ## A239024.P4596895937914903474

`∑[2*A011782(n)-A092808(n)]`
-/

namespace A239024.P4596895937914903474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011782 n - A092808 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239024.P4596895937914903474

namespace A239024

/-- `∑[2*A011782(n)-A092808(n)]` -/
def P4596895937914903474.Spec : Prop :=
  ∀ n, P4596895937914903474.a n = A239024 (n + 1)

end A239024

/-! ## A239024.P5801637066451417928

`A128209(A052928(n+1))+A000975(n)`
-/

namespace A239024.P5801637066451417928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128209 (A052928 (n + 1)).toNat + A000975 n

end

end A239024.P5801637066451417928

namespace A239024

/-- `A128209(A052928(n+1))+A000975(n)` -/
def P5801637066451417928.Spec : Prop :=
  ∀ n, P5801637066451417928.a n = A239024 (n + 1)

end A239024

/-! ## A239024.P16582220639501715764

`A000079(n)-(A092809(n)-A000079(n))`
-/

namespace A239024.P16582220639501715764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - (A092809 n - A000079 n)

end

end A239024.P16582220639501715764

namespace A239024

/-- `A000079(n)-(A092809(n)-A000079(n))` -/
def P16582220639501715764.Spec : Prop :=
  ∀ n, P16582220639501715764.a n = A239024 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16582220639501715764.correct : P16582220639501715764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239024] [A239024.P16582220639501715764.a, A239024.P1845100379353116248.a] [A000079, A000079.P10855139691139572931.a, A092809, A092809.P15273478173038559794.a]

end A239024

/-! ## A239024.P11325292295310186690

`A001045(n+1)+A000034(n)*A001045(n)`
-/

namespace A239024.P11325292295310186690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1) + A000034 n * A001045 n

end

end A239024.P11325292295310186690

namespace A239024

/-- `A001045(n+1)+A000034(n)*A001045(n)` -/
def P11325292295310186690.Spec : Prop :=
  ∀ n, P11325292295310186690.a n = A239024 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11325292295310186690.correct : P11325292295310186690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239024] [A239024.P11325292295310186690.a, A239024.P1845100379353116248.a] [A000034, A000034.P10773112074177680709.a, A001045, A001045.P7867134490160464591.a]

end A239024

/-! ## A239024.P8037790756405023857

`A000079(n)+A001045(n)*A059841(n+1)`
-/

namespace A239024.P8037790756405023857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + A001045 n * A059841 (n + 1)

end

end A239024.P8037790756405023857

namespace A239024

/-- `A000079(n)+A001045(n)*A059841(n+1)` -/
def P8037790756405023857.Spec : Prop :=
  ∀ n, P8037790756405023857.a n = A239024 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8037790756405023857.correct : P8037790756405023857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239024] [A239024.P8037790756405023857.a, A239024.P1845100379353116248.a] [A000079, A000079.P10855139691139572931.a, A001045, A001045.P7867134490160464591.a, A059841, A059841.P7264174615531153985.a]

end A239024

/-! ## A239024.P5393496670797562526

`A001045(n+1)+A001045(n)*A040001(n+1)`
-/

namespace A239024.P5393496670797562526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1) + A001045 n * A040001 (n + 1)

end

end A239024.P5393496670797562526

namespace A239024

/-- `A001045(n+1)+A001045(n)*A040001(n+1)` -/
def P5393496670797562526.Spec : Prop :=
  ∀ n, P5393496670797562526.a n = A239024 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5393496670797562526.correct : P5393496670797562526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239024] [A239024.P5393496670797562526.a, A239024.P1845100379353116248.a] [A001045, A001045.P7867134490160464591.a, A040001, A040001.P3736219326973752799.a]

end A239024

/-! ## A239024.P6031142600467334378

`A001045(n+1)+A001045(n)*A134451(n+1)`
-/

namespace A239024.P6031142600467334378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1) + A001045 n * A134451 (n + 1)

end

end A239024.P6031142600467334378

namespace A239024

/-- `A001045(n+1)+A001045(n)*A134451(n+1)` -/
def P6031142600467334378.Spec : Prop :=
  ∀ n, P6031142600467334378.a n = A239024 (n + 1)

end A239024

/-! ## A239024.P4438534477640656225

`2^(n+1)-A092809(n)`
-/

namespace A239024.P4438534477640656225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A092809 n

end

end A239024.P4438534477640656225

namespace A239024

/-- `2^(n+1)-A092809(n)` -/
def P4438534477640656225.Spec : Prop :=
  ∀ n, P4438534477640656225.a n = A239024 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P4438534477640656225.correct : P4438534477640656225.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239024, Nat.add_sub_cancel, A239024.P4438534477640656225.a, A239024.P1845100379353116248.a, A092809, A092809.P15273478173038559794.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 3, -1, -4] [1, 0, -5, 0, 4] [1] [1, 0, -5, 0, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 1, -1] [1, 0, -5, 0, 4] [1] [1, 0, -5, 0, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239024

/-!
# A239025: Number of n X 3 0..2 arrays with no element equal to the sum of elements to its left or one plus the sum of elements above it, modulo 3.

The programs for A239025, the canonical program `A239025.P11539578794685068975` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239025 has offset 1).

The definition of A239025 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 220 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239025.P11539578794685068975

`ogf((1+4x-10x^2-40x^3+31x^4+120x^5-28x^6-104x^7)/(1-17x^2+96x^4-210x^6+152x^8))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239025

/-- `ogf((1+4x-10x^2-40x^3+31x^4+120x^5-28x^6-104x^7)/(1-17x^2+96x^4-210x^6+152x^8))` -/
def P11539578794685068975.Spec : Prop :=
  ∀ n, P11539578794685068975.a n = A239025 (n + 1)

theorem P11539578794685068975.correct : P11539578794685068975.Spec := by
  intro n
  simp only [A239025, Nat.add_sub_cancel]

end A239025

/-! ## A239025.P7593933538081009238

`A239030(∑[n+3]+1)`
-/

namespace A239025.P7593933538081009238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A239025.P7593933538081009238

namespace A239025

/-- `A239030(∑[n+3]+1)` -/
def P7593933538081009238.Spec : Prop :=
  ∀ n, P7593933538081009238.a n = A239025 (n + 1)

end A239025

/-! ## A239025.P2033247067942386798

`record[A023531(n+2)*A239030(n+1)]`
-/

namespace A239025.P2033247067942386798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 (n + 2) * A239030 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239025.P2033247067942386798

namespace A239025

/-- `record[A023531(n+2)*A239030(n+1)]` -/
def P2033247067942386798.Spec : Prop :=
  ∀ n, P2033247067942386798.a n = A239025 (n + 1)

end A239025

/-!
# A239026: Number of nX4 0..2 arrays with no element equal to the sum of elements to its left or one plus the sum of elements above it, modulo 3.

The programs for A239026, there is no canonical definition to state claims against.
-/

/-! ## A239026.P3753688317475012481

`A239030(A141214(n+1))`
-/

namespace A239026.P3753688317475012481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 (A141214 (n + 1)).toNat

end

end A239026.P3753688317475012481

/-!
# A239027: Number of nX5 0..2 arrays with no element equal to the sum of elements to its left or one plus the sum of elements above it, modulo 3.

The programs for A239027, there is no canonical definition to state claims against.
-/

/-! ## A239027.P14454497045072010938

`A239030(A046691(n+3))`
-/

namespace A239027.P14454497045072010938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 (A046691 (n + 3)).toNat

end

end A239027.P14454497045072010938

/-!
# A239028: Number of nX6 0..2 arrays with no element equal to the sum of elements to its left or one plus the sum of elements above it, modulo 3.

The programs for A239028, there is no canonical definition to state claims against.
-/

/-! ## A239028.P10135964241589422268

`A239030(A052905(n+3))`
-/

namespace A239028.P10135964241589422268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 (A052905 (n + 3)).toNat

end

end A239028.P10135964241589422268

/-!
# A239029: Number of nX7 0..2 arrays with no element equal to the sum of elements to its left or one plus the sum of elements above it, modulo 3.

The programs for A239029, there is no canonical definition to state claims against.
-/

/-! ## A239029.P10918523003325451729

`A239030(A055999(n+4))`
-/

namespace A239029.P10918523003325451729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 (A055999 (n + 4)).toNat

end

end A239029.P10918523003325451729

/-!
# A239030: T(n,k)=Number of nXk 0..2 arrays with no element equal to the sum of elements to its left or one plus the sum of the elements above it, modulo 3.

The programs for A239030, there is no canonical definition to state claims against.
-/

/-! ## A239030.P2657432249159939314

`A209344(n+1)+val(A209337(2*n+5), 16)`
-/

namespace A239030.P2657432249159939314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209344 (n + 1) + (SequenceMachineLib.valuation (A209337 (2 * n + 5)).toNat 16 : ℤ)

end

end A239030.P2657432249159939314

/-! ## A239030.P7075227991777492067

`A124010(A283432(n))+A007318(n)`
-/

namespace A239030.P7075227991777492067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124010 (A283432 n).toNat + A007318 n

end

end A239030.P7075227991777492067

/-! ## A239030.P16269409505510841566

`A000120(A064230(n)+A026242(n+1))`
-/

namespace A239030.P16269409505510841566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A064230 n + A026242 (n + 1)).toNat

end

end A239030.P16269409505510841566

/-! ## A239030.P5383582458852092067

`A154791(A137593(n+1))+A007318(n)`
-/

namespace A239030.P5383582458852092067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154791 (A137593 (n + 1)).toNat + A007318 n

end

end A239030.P5383582458852092067

/-!
# A239031: Number of 4 X n 0..2 arrays with no element equal to the sum of elements to its left or one plus the sum of the elements above it, modulo 3.

The programs for A239031, the canonical program `A239031.P8321050873165949746` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239031 has offset 1).

The definition of A239031 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239031.P8321050873165949746

`ogf((4-9x+13x^2-11x^3+5x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239031

/-- `ogf((4-9x+13x^2-11x^3+5x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P8321050873165949746.Spec : Prop :=
  ∀ n, P8321050873165949746.a n = A239031 (n + 1)

theorem P8321050873165949746.correct : P8321050873165949746.Spec := by
  intro n
  simp only [A239031, Nat.add_sub_cancel]

end A239031

/-! ## A239031.P576410955693239428

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=4, a(1)=11, a(2)=28, a(3)=59, a(4)=110`
-/

namespace A239031.P576410955693239428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 11, 28, 59, 110] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A239031.P576410955693239428

namespace A239031

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P576410955693239428.Spec : Prop :=
  ∀ n, P576410955693239428.a n = A239031 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P576410955693239428.correct : P576410955693239428.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239031, Nat.add_sub_cancel, A239031.P576410955693239428.a, A239031.P8321050873165949746.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A239031

/-! ## A239031.P7953963944496334526

`1/12*(n+1)^4-1/6*(n+1)^3+47/12*(n+1)²-29/6*(n+1)+5`
-/

namespace A239031.P7953963944496334526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 12 * ((n + 1) ^ 4 : ℚ) - (1 : ℚ) / 6 * ((n + 1) ^ 3 : ℚ) + (47 : ℚ) / 12 * ((n + 1) ^ 2 : ℚ) - (29 : ℚ) / 6 * (n + 1 : ℚ) + 5

end

end A239031.P7953963944496334526

namespace A239031

/-- `1/12*(n+1)^4-1/6*(n+1)^3+47/12*(n+1)²-29/6*(n+1)+5` -/
def P7953963944496334526.Spec : Prop :=
  ∀ n, P7953963944496334526.a n = (A239031 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7953963944496334526.correct : P7953963944496334526.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239031, Nat.add_sub_cancel, A239031.P7953963944496334526.a, A239031.P8321050873165949746.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A239031

/-! ## A239031.P8746336394955645706

`A239030(A000124(n+4)-(n+1))`
-/

namespace A239031.P8746336394955645706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 (A000124 (n + 4) - (n + 1 : ℤ)).toNat

end

end A239031.P8746336394955645706

namespace A239031

/-- `A239030(A000124(n+4)-(n+1))` -/
def P8746336394955645706.Spec : Prop :=
  ∀ n, P8746336394955645706.a n = A239031 (n + 1)

end A239031

/-!
# A239032: Number of 5 X n 0..2 arrays with no element equal to the sum of elements to its left or one plus the sum of the elements above it, modulo 3.

The programs for A239032, the canonical program `A239032.P4240057056999139996` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239032 has offset 1).

The definition of A239032 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239032.P4240057056999139996

`ogf((4-12x+26x^2-33x^3+25x^4-6x^5-3x^6+4x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239032

/-- `ogf((4-12x+26x^2-33x^3+25x^4-6x^5-3x^6+4x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P4240057056999139996.Spec : Prop :=
  ∀ n, P4240057056999139996.a n = A239032 (n + 1)

theorem P4240057056999139996.correct : P4240057056999139996.Spec := by
  intro n
  simp only [A239032, Nat.add_sub_cancel]

end A239032

/-! ## A239032.P14826184516700832544

`A239030(A167499(n+3))`
-/

namespace A239032.P14826184516700832544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 (A167499 (n + 3)).toNat

end

end A239032.P14826184516700832544

namespace A239032

/-- `A239030(A167499(n+3))` -/
def P14826184516700832544.Spec : Prop :=
  ∀ n, P14826184516700832544.a n = A239032 (n + 1)

end A239032

/-! ## A239032.P16938942234134585820

`record[A239030(A167499(A007599(n)))]`
-/

namespace A239032.P16938942234134585820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 (A167499 (A007599 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239032.P16938942234134585820

namespace A239032

/-- `record[A239030(A167499(A007599(n)))]` -/
def P16938942234134585820.Spec : Prop :=
  ∀ n, P16938942234134585820.a n = A239032 (n + 1)

end A239032

/-! ## A239032.P8098964786488863808

`record[A239030(A167499(A008611(n)))]`
-/

namespace A239032.P8098964786488863808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 (A167499 (A008611 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239032.P8098964786488863808

namespace A239032

/-- `record[A239030(A167499(A008611(n)))]` -/
def P8098964786488863808.Spec : Prop :=
  ∀ n, P8098964786488863808.a n = A239032 (n + 1)

end A239032

/-! ## A239032.P9641780560122132095

`record[A239030(A167499(A008616(n)))]`
-/

namespace A239032.P9641780560122132095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 (A167499 (A008616 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239032.P9641780560122132095

namespace A239032

/-- `record[A239030(A167499(A008616(n)))]` -/
def P9641780560122132095.Spec : Prop :=
  ∀ n, P9641780560122132095.a n = A239032 (n + 1)

end A239032

/-!
# A239033: Number of 6 X n 0..2 arrays with no element equal to the sum of elements to its left or one plus the sum of the elements above it, modulo 3.

The programs for A239033, there is no canonical definition to state claims against.
-/

/-! ## A239033.P16531025134908123505

`A239030(A167614(n+4)+3)`
-/

namespace A239033.P16531025134908123505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 (A167614 (n + 4) + 3).toNat

end

end A239033.P16531025134908123505

/-!
# A239034: Number of 7Xn 0..2 arrays with no element equal to the sum of elements to its left or one plus the sum of the elements above it, modulo 3.

The programs for A239034, there is no canonical definition to state claims against.
-/

/-! ## A239034.P10192779615177695660

`A239030(A167614(n+5)+4)`
-/

namespace A239034.P10192779615177695660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239030 (A167614 (n + 5) + 4).toNat

end

end A239034.P10192779615177695660

/-!
# A239035: Product of 8 consecutive integers. a(n) = RisingFactorial(n, 8).

The programs for A239035, the canonical program `A239035.P5349055549873088502` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239035 has offset 0).

The definition of A239035 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239035.P5349055549873088502

`(n^4+14*n^3+63*n²+98*n+28)²-(28+8*n)²`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239035

/-- `(n^4+14*n^3+63*n²+98*n+28)²-(28+8*n)²` -/
def P5349055549873088502.Spec : Prop :=
  ∀ n, P5349055549873088502.a n = A239035 n

theorem P5349055549873088502.correct : P5349055549873088502.Spec := by
  intro n
  simp only [A239035]

end A239035

/-! ## A239035.P11692641901672340028

`A169827(n)*A253947(n+6)`
-/

namespace A239035.P11692641901672340028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169827 n * A253947 (n + 6)

end

end A239035.P11692641901672340028

namespace A239035

/-- `A169827(n)*A253947(n+6)` -/
def P11692641901672340028.Spec : Prop :=
  ∀ n, P11692641901672340028.a n = A239035 n

/-- Found by the tactic `unfold_references`. -/
theorem P11692641901672340028.correct : P11692641901672340028.Spec := by
  intro n
  simp only [A239035, Nat.add_sub_cancel, A239035.P11692641901672340028.a, A239035.P5349055549873088502.a, A169827, A169827.P13262497012665629211.a, A253947, A253947.P518104505896872323.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A239035

/-! ## A239035.P15318747054416472636

`∑[36*A105939(n)*A008590(n)]`
-/

namespace A239035.P15318747054416472636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  36 * A105939 n * A008590 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239035.P15318747054416472636

namespace A239035

/-- `∑[36*A105939(n)*A008590(n)]` -/
def P15318747054416472636.Spec : Prop :=
  ∀ n, P15318747054416472636.a n = A239035 n

end A239035

/-! ## A239035.P6506648726605294528

`n*A159083(n+7)`
-/

namespace A239035.P6506648726605294528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A159083 (n + 7)

end

end A239035.P6506648726605294528

namespace A239035

/-- `n*A159083(n+7)` -/
def P6506648726605294528.Spec : Prop :=
  ∀ n, P6506648726605294528.a n = A239035 n

/-- Found by the tactic `unfold_references`. -/
theorem P6506648726605294528.correct : P6506648726605294528.Spec := by
  intro n
  simp only [A239035, Nat.add_sub_cancel, A239035.P6506648726605294528.a, A239035.P5349055549873088502.a, A159083, A159083.P8664816101168653743.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239035

/-! ## A239035.P10477022597556922176

`∑[8*n*A053625(n+6)]`
-/

namespace A239035.P10477022597556922176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * n : ℤ) * A053625 (n + 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239035.P10477022597556922176

namespace A239035

/-- `∑[8*n*A053625(n+6)]` -/
def P10477022597556922176.Spec : Prop :=
  ∀ n, P10477022597556922176.a n = A239035 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10477022597556922176.correct : P10477022597556922176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239035] [A239035.P10477022597556922176.f1, A239035.P10477022597556922176.a, A239035.P5349055549873088502.a] [A053625, A053625.P9911558398274709758.a]

end A239035

/-! ## A239035.P7087450523809053848

`∏{digits}[A109177(n+1), #+n]`
-/

namespace A239035.P7087450523809053848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109177 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x + n).prod

end

end A239035.P7087450523809053848

namespace A239035

/-- `∏{digits}[A109177(n+1), #+n]` -/
def P7087450523809053848.Spec : Prop :=
  ∀ n, (P7087450523809053848.a n : ℤ) = A239035 n

end A239035

/-! ## A239035.P12283302779516247053

`n*(n+7)!/n!`
-/

namespace A239035.P12283302779516247053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * Nat.factorial (n + 7) : ℚ) / (Nat.factorial n : ℚ)

end

end A239035.P12283302779516247053

namespace A239035

/-- `n*(n+7)!/n!` -/
def P12283302779516247053.Spec : Prop :=
  ∀ n, P12283302779516247053.a n = (A239035 n : ℚ)

end A239035

/-!
# A239036: A set of eleven distinct positive odd numbers the sum of whose reciprocals is 1 and whose 11th term is as large as possible.

The programs for A239036, there is no canonical definition to state claims against.
-/

/-! ## A239036.P18934367618296780

`A250100(A309860(n))+A130738(n+1)`
-/

namespace A239036.P18934367618296780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250100 (A309860 n).toNat + A130738 (n + 1)

end

end A239036.P18934367618296780

/-!
# A239037: a(n) = prime digit in A092621(n).

The programs for A239037, the canonical program `A239037.P15348507835450242029` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239037 has offset 1).

The definition of A239037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 150 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239037.P15348507835450242029

`A085563(A092621(1+n))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A239037

/-- `A085563(A092621(1+n))` -/
def P15348507835450242029.Spec : Prop :=
  ∀ n, P15348507835450242029.a n = A239037 (n + 1)

theorem P15348507835450242029.correct : P15348507835450242029.Spec := by
  intro n
  simp only [A239037, Nat.add_sub_cancel]

end A239037

/-! ## A239037.P18422230589138461454

`A211396(p?[A092620(n+1)])`
-/

namespace A239037.P18422230589138461454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092620 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211396 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A239037.P18422230589138461454

namespace A239037

/-- `A211396(p?[A092620(n+1)])` -/
def P18422230589138461454.Spec : Prop :=
  ∀ n, P18422230589138461454.a n = A239037 (n + 1)

end A239037

/-! ## A239037.P16524018267092095257

`∑{digits}[A092621(n+1), A047814(#)]`
-/

namespace A239037.P16524018267092095257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092621 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A047814 x).sum

end

end A239037.P16524018267092095257

namespace A239037

/-- `∑{digits}[A092621(n+1), A047814(#)]` -/
def P16524018267092095257.Spec : Prop :=
  ∀ n, P16524018267092095257.a n = A239037 (n + 1)

end A239037

/-! ## A239037.P1994099865562967900

`∑{digits}[A092621(n+1), A331044(#)]`
-/

namespace A239037.P1994099865562967900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092621 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A331044 x).sum

end

end A239037.P1994099865562967900

namespace A239037

/-- `∑{digits}[A092621(n+1), A331044(#)]` -/
def P1994099865562967900.Spec : Prop :=
  ∀ n, P1994099865562967900.a n = A239037 (n + 1)

end A239037

/-! ## A239037.P4797566797768929110

`∑{digits}[p?[A092620(n+1)], A047814(#)]`
-/

namespace A239037.P4797566797768929110
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092620 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A047814 x).sum

end

end A239037.P4797566797768929110

namespace A239037

/-- `∑{digits}[p?[A092620(n+1)], A047814(#)]` -/
def P4797566797768929110.Spec : Prop :=
  ∀ n, P4797566797768929110.a n = A239037 (n + 1)

end A239037

/-! ## A239037.P787721327583183566

`A179335(eq[1, A109066(n+1)]+1)`
-/

namespace A239037.P787721327583183566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179335 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A239037.P787721327583183566

namespace A239037

/-- `A179335(eq[1, A109066(n+1)]+1)` -/
def P787721327583183566.Spec : Prop :=
  ∀ n, P787721327583183566.a n = A239037 (n + 1)

end A239037

/-! ## A239037.P12306427297385776756

`p?[A109066(n+1)*A179335(n+1)]`
-/

namespace A239037.P12306427297385776756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109066 (n + 1) * A179335 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A239037.P12306427297385776756

namespace A239037

/-- `p?[A109066(n+1)*A179335(n+1)]` -/
def P12306427297385776756.Spec : Prop :=
  ∀ n, P12306427297385776756.a n = A239037 (n + 1)

end A239037

/-! ## A239037.P9975851398800024206

`p?[A109066(n+1)*A211396(A028905(n+1))]`
-/

namespace A239037.P9975851398800024206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109066 (n + 1) * A211396 (A028905 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A239037.P9975851398800024206

namespace A239037

/-- `p?[A109066(n+1)*A211396(A028905(n+1))]` -/
def P9975851398800024206.Spec : Prop :=
  ∀ n, P9975851398800024206.a n = A239037 (n + 1)

end A239037

/-!
# A239039: Number of n X n 0..3 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of the elements above it, modulo 4.

The programs for A239039, there is no canonical definition to state claims against.
-/

/-! ## A239039.P3658324197039874619

`A239047(∑[4*n]+1)`
-/

namespace A239039.P3658324197039874619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239047 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A239039.P3658324197039874619

/-! ## A239039.P13258359213677761767

`record[gcd(A003987(n), A239047(n+1))]`
-/

namespace A239039.P13258359213677761767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A239047 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239039.P13258359213677761767

/-!
# A239040: Number of n X 1 0..3 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of elements above it, modulo 4.

The programs for A239040, the canonical program `A239040.P12123050277820941157` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239040 has offset 1).

The definition of A239040 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239040.P44547061062211156

`A077999(n+3)/2`
-/

namespace A239040.P44547061062211156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077999 (n + 3) : ℚ) / 2

end

end A239040.P44547061062211156

namespace A239040

/-- `A077999(n+3)/2` -/
def P44547061062211156.Spec : Prop :=
  ∀ n, P44547061062211156.a n = (A239040 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P44547061062211156.correct : P44547061062211156.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239040, Nat.add_sub_cancel, A239040.P44547061062211156.a, A239040.P12123050277820941157.a, A077999, A077999.P5569483175579266823.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [3, 1, 2] [1, -2, 0, -2] [1] [1, -2, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1] [1, -2, 0, -2] [1] [1, -2, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239040

/-! ## A239040.P12123050277820941157

`ogf((3+x+2x^2)/(1-2x-2x^3))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239040

/-- `ogf((3+x+2x^2)/(1-2x-2x^3))` -/
def P12123050277820941157.Spec : Prop :=
  ∀ n, P12123050277820941157.a n = A239040 (n + 1)

theorem P12123050277820941157.correct : P12123050277820941157.Spec := by
  intro n
  simp only [A239040, Nat.add_sub_cancel]

end A239040

/-! ## A239040.P4618175256039554525

`2*a(n-1)+2*a(n-3)` with `a(0)=3, a(1)=7, a(2)=16`
-/

namespace A239040.P4618175256039554525
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 7, 16] fun n a =>
  2 * a (n - 1) + 2 * a (n - 3)

end

end A239040.P4618175256039554525

namespace A239040

/-- `2*a(n-1)+2*a(n-3)` -/
def P4618175256039554525.Spec : Prop :=
  ∀ n, (P4618175256039554525.a n : ℤ) = A239040 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4618175256039554525.correct : P4618175256039554525.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239040, Nat.add_sub_cancel, A239040.P4618175256039554525.a, A239040.P12123050277820941157.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A239040

/-! ## A239040.P10582011418661480151

`A239333(n+1)+A052912(n)`
-/

namespace A239040.P10582011418661480151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239333 (n + 1) + A052912 n

end

end A239040.P10582011418661480151

namespace A239040

/-- `A239333(n+1)+A052912(n)` -/
def P10582011418661480151.Spec : Prop :=
  ∀ n, P10582011418661480151.a n = A239040 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10582011418661480151.correct : P10582011418661480151.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239040] [A239040.P10582011418661480151.a, A239040.P12123050277820941157.a] [A052912, A052912.P3655550449553510719.a, A239333, A239333.P7440387068817124374.a]

end A239040

/-! ## A239040.P6649384234094883550

`A077999(n+2)+A077999(n)`
-/

namespace A239040.P6649384234094883550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077999 (n + 2) + A077999 n

end

end A239040.P6649384234094883550

namespace A239040

/-- `A077999(n+2)+A077999(n)` -/
def P6649384234094883550.Spec : Prop :=
  ∀ n, P6649384234094883550.a n = A239040 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6649384234094883550.correct : P6649384234094883550.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239040, Nat.add_sub_cancel, A239040.P6649384234094883550.a, A239040.P12123050277820941157.a, A077999, A077999.P5569483175579266823.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [3, 1, 2] [1, -2, 0, -2] [1] [1, -2, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1] [1, -2, 0, -2] [1] [1, -2, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -2, 0, -2] [1] [1, -2, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239040

/-! ## A239040.P2634490214101528805

`Δ[2*(a(n-1)+a(n-3))]` with `a(0)=2, a(1)=5, a(2)=12`
-/

namespace A239040.P2634490214101528805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 5, 12] fun n f1 =>
  2 * (f1 (n - 1) + f1 (n - 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A239040.P2634490214101528805

namespace A239040

/-- `Δ[2*(a(n-1)+a(n-3))]` -/
def P2634490214101528805.Spec : Prop :=
  ∀ n, P2634490214101528805.a n = A239040 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2634490214101528805.correct : P2634490214101528805.Spec := by
  sequence_tactic Tactics.keepers_merged [A239040] [A239040.P2634490214101528805.f1, A239040.P2634490214101528805.a, A239040.P12123050277820941157.a] []

end A239040

/-! ## A239040.P17960132569543315989

`Δ[A239333(n+1)]`
-/

namespace A239040.P17960132569543315989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239333 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239040.P17960132569543315989

namespace A239040

/-- `Δ[A239333(n+1)]` -/
def P17960132569543315989.Spec : Prop :=
  ∀ n, P17960132569543315989.a n = A239040 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17960132569543315989.correct : P17960132569543315989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239040] [A239040.P17960132569543315989.f1, A239040.P17960132569543315989.a, A239040.P12123050277820941157.a] [A239333, A239333.P7440387068817124374.a]

end A239040

/-! ## A239040.P6214036554388893250

`abs(A110524(n+3)/2)`
-/

namespace A239040.P6214036554388893250
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A110524 (n + 3) : ℚ) / 2|

end

end A239040.P6214036554388893250

namespace A239040

/-- `abs(A110524(n+3)/2)` -/
def P6214036554388893250.Spec : Prop :=
  ∀ n, P6214036554388893250.a n = (A239040 (n + 1) : ℚ)

end A239040

/-! ## A239040.P7653600819879971184

`A239333(n+2)-A239333(n+1)`
-/

namespace A239040.P7653600819879971184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239333 (n + 2) - A239333 (n + 1)

end

end A239040.P7653600819879971184

namespace A239040

/-- `A239333(n+2)-A239333(n+1)` -/
def P7653600819879971184.Spec : Prop :=
  ∀ n, P7653600819879971184.a n = A239040 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7653600819879971184.correct : P7653600819879971184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239040] [A239040.P7653600819879971184.a, A239040.P12123050277820941157.a] [A239333, A239333.P7440387068817124374.a]

end A239040

/-! ## A239040.P13038044992852475768

`Δ[A052912(n+2)/2]`
-/

namespace A239040.P13038044992852475768
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052912 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239040.P13038044992852475768

namespace A239040

/-- `Δ[A052912(n+2)/2]` -/
def P13038044992852475768.Spec : Prop :=
  ∀ n, P13038044992852475768.a n = (A239040 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P13038044992852475768.correct : P13038044992852475768.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239040, Nat.add_sub_cancel, A239040.P13038044992852475768.f1, A239040.P13038044992852475768.a, A239040.P12123050277820941157.a, A052912, A052912.P3655550449553510719.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [3, 1, 2] [1, -2, 0, -2] [1] [1, -2, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -2, 0, -2] [1] [1, -2, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -2, 0, -2] [1] [1, -2, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239040

/-! ## A239040.P11937370792880113013

`Δ[Δ[A077851(n+1)/2]]`
-/

namespace A239040.P11937370792880113013
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077851 (n + 1) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239040.P11937370792880113013

namespace A239040

/-- `Δ[Δ[A077851(n+1)/2]]` -/
def P11937370792880113013.Spec : Prop :=
  ∀ n, P11937370792880113013.a n = (A239040 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11937370792880113013.correct : P11937370792880113013.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239040, Nat.add_sub_cancel, A239040.P11937370792880113013.f2, A239040.P11937370792880113013.f1, A239040.P11937370792880113013.a, A239040.P12123050277820941157.a, A077851, A077851.P859344082722273856.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [3, 1, 2] [1, -2, 0, -2] [1, -3, 2, -2, 2] [1, -5, 8, -8, 12, -8, 4, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, -3, 2, -2, 2] [1, -2, 0, -2] [1, -5, 8, -8, 12, -8, 4, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -3, 2, -2, 2] [1, -2, 0, -2] [1, -5, 8, -8, 12, -8, 4, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -3, 2, -2, 2] [1, -2, 0, -2] [1, -5, 8, -8, 12, -8, 4, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239040

/-!
# A239041: Number of nX2 0..3 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of elements above it, modulo 4.

The programs for A239041, there is no canonical definition to state claims against.
-/

/-! ## A239041.P6481158074500729944

`A239047(∑[n+1]+2)`
-/

namespace A239041.P6481158074500729944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239047 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A239041.P6481158074500729944

/-! ## A239041.P341209550892145324

`record[gcd(A002262(n), A239047(n+2))]`
-/

namespace A239041.P341209550892145324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A239047 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239041.P341209550892145324

/-! ## A239041.P16976989177074105892

`record[A239047(abs(A201163(n)))]`
-/

namespace A239041.P16976989177074105892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239047 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239041.P16976989177074105892

/-!
# A239042: Number of nX3 0..3 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of elements above it, modulo 4.

The programs for A239042, there is no canonical definition to state claims against.
-/

/-! ## A239042.P17236080450695801937

`A239047(∑[n+2]+4)`
-/

namespace A239042.P17236080450695801937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239047 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A239042.P17236080450695801937

/-!
# A239043: Number of n X 4 0..3 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of elements above it, modulo 4.

The programs for A239043, there is no canonical definition to state claims against.
-/

/-! ## A239043.P10406708436481942235

`A239047(A374004(n+1))`
-/

namespace A239043.P10406708436481942235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239047 (A374004 (n + 1)).toNat

end

end A239043.P10406708436481942235

/-! ## A239043.P7074807434675735798

`A239047(A141214(n+1))`
-/

namespace A239043.P7074807434675735798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239047 (A141214 (n + 1)).toNat

end

end A239043.P7074807434675735798

/-!
# A239044: Number of nX5 0..3 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of elements above it, modulo 4.

The programs for A239044, there is no canonical definition to state claims against.
-/

/-! ## A239044.P8620868987970493729

`A239047(A374005(n+1))`
-/

namespace A239044.P8620868987970493729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239047 (A374005 (n + 1)).toNat

end

end A239044.P8620868987970493729

/-!
# A239045: Number of nX6 0..3 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of elements above it, modulo 4.

The programs for A239045, there is no canonical definition to state claims against.
-/

/-! ## A239045.P8691006530913329621

`A239047(A374007(n+1))`
-/

namespace A239045.P8691006530913329621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239047 (A374007 (n + 1)).toNat

end

end A239045.P8691006530913329621

/-!
# A239046: Number of nX7 0..3 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of elements above it, modulo 4.

The programs for A239046, there is no canonical definition to state claims against.
-/

/-! ## A239046.P3577919777987944334

`A239047(A374008(n+1))`
-/

namespace A239046.P3577919777987944334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239047 (A374008 (n + 1)).toNat

end

end A239046.P3577919777987944334

/-!
# A239050: a(n) = 4*sigma(n).

The programs for A239050, the canonical program `A239050.P11778751463060976919` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239050 has offset 1).

The definition of A239050 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*A000203(n+1)` (program `A239050.P11778751463060976919`, by `A239050.P11778751463060976919.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A239050.P12685587340824370499

`2*A074400(n+1)`
-/

namespace A239050.P12685587340824370499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A074400 (n + 1)

end

end A239050.P12685587340824370499

namespace A239050

/-- `2*A074400(n+1)` -/
def P12685587340824370499.Spec : Prop :=
  ∀ n, P12685587340824370499.a n = A239050 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12685587340824370499.correct : P12685587340824370499.Spec := by
  intro n
  simp only [A239050, Nat.add_sub_cancel, A239050.P12685587340824370499.a, A239050.P11778751463060976919.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A074400, A074400.P16312391460013478761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239050

/-! ## A239050.P11778751463060976919

`4*A000203(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A239050

/-- `4*A000203(n+1)` -/
def P11778751463060976919.Spec : Prop :=
  ∀ n, P11778751463060976919.a n = A239050 (n + 1)

theorem P11778751463060976919.correct : P11778751463060976919.Spec := by
  intro n
  simp only [A239050, Nat.add_sub_cancel]

end A239050

/-! ## A239050.P7243179635426011125

`A000203(n+1)+A272027(n+1)`
-/

namespace A239050.P7243179635426011125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + A272027 (n + 1)

end

end A239050.P7243179635426011125

namespace A239050

/-- `A000203(n+1)+A272027(n+1)` -/
def P7243179635426011125.Spec : Prop :=
  ∀ n, P7243179635426011125.a n = A239050 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7243179635426011125.correct : P7243179635426011125.Spec := by
  intro n
  simp only [A239050, Nat.add_sub_cancel, A239050.P7243179635426011125.a, A239050.P11778751463060976919.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A272027, A272027.P17950759033993077215.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239050

/-! ## A239050.P946661830565952796

`∑{d}[1+n, 4*#]`
-/

namespace A239050.P946661830565952796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), 4 * d

end

end A239050.P946661830565952796

namespace A239050

/-- `∑{d}[1+n, 4*#]` -/
def P946661830565952796.Spec : Prop :=
  ∀ n, (P946661830565952796.a n : ℤ) = A239050 (n + 1)

end A239050

/-! ## A239050.P16600032233779355017

`Δ[4*∑[∑{d}[n, #]]]`
-/

namespace A239050.P16600032233779355017
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A239050.P16600032233779355017

namespace A239050

/-- `Δ[4*∑[∑{d}[n, #]]]` -/
def P16600032233779355017.Spec : Prop :=
  ∀ n, P16600032233779355017.a n = A239050 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16600032233779355017.correct : P16600032233779355017.Spec := by
  sequence_tactic Tactics.window7_closers_references [A239050] [A239050.P16600032233779355017.f3, A239050.P16600032233779355017.f2, A239050.P16600032233779355017.f1, A239050.P16600032233779355017.a, A239050.P11778751463060976919.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A239050

/-! ## A239050.P967788478623186181

`4*∑{d}[xor(n, -1), #]`
-/

namespace A239050.P967788478623186181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A239050.P967788478623186181

namespace A239050

/-- `4*∑{d}[xor(n, -1), #]` -/
def P967788478623186181.Spec : Prop :=
  ∀ n, (P967788478623186181.a n : ℤ) = A239050 (n + 1)

end A239050

/-! ## A239050.P15460329515287070738

`4/∑{d}[n+1, #]^-1`
-/

namespace A239050.P15460329515287070738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 / ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) ^ (-1 : ℤ)

end

end A239050.P15460329515287070738

namespace A239050

/-- `4/∑{d}[n+1, #]^-1` -/
def P15460329515287070738.Spec : Prop :=
  ∀ n, P15460329515287070738.a n = (A239050 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15460329515287070738.correct : P15460329515287070738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239050] [A239050.P15460329515287070738.f1, A239050.P15460329515287070738.a, A239050.P11778751463060976919.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A239050

/-! ## A239050.P18004758507738810956

`2^(log2(∑{d}[n+1, #])+2)`
-/

namespace A239050.P18004758507738810956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (Real.logb 2 ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℝ) + 2)

end

end A239050.P18004758507738810956

namespace A239050

/-- `2^(log2(∑{d}[n+1, #])+2)` -/
def P18004758507738810956.Spec : Prop :=
  ∀ n, P18004758507738810956.a n = (A239050 (n + 1) : ℝ)

end A239050

/-! ## A239050.P1431579455189360917

`Δ[4*A160664(n)]`
-/

namespace A239050.P1431579455189360917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239050.P1431579455189360917

namespace A239050

/-- `Δ[4*A160664(n)]` -/
def P1431579455189360917.Spec : Prop :=
  ∀ n, P1431579455189360917.a n = A239050 (n + 1)

end A239050

/-! ## A239050.P12076873638192309924

`A319528(n+1)/2`
-/

namespace A239050.P12076873638192309924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319528 (n + 1) : ℚ) / 2

end

end A239050.P12076873638192309924

namespace A239050

/-- `A319528(n+1)/2` -/
def P12076873638192309924.Spec : Prop :=
  ∀ n, P12076873638192309924.a n = (A239050 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12076873638192309924.correct : P12076873638192309924.Spec := by
  intro n
  simp only [A239050, Nat.add_sub_cancel, A239050.P12076873638192309924.a, A239050.P11778751463060976919.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A319528, A319528.P5610714732727847470.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239050

/-! ## A239050.P12411714115277194010

`4*sqrt(A072861(n+1))`
-/

namespace A239050.P12411714115277194010
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  4 * Real.sqrt (A072861 (n + 1) : ℝ)

end

end A239050.P12411714115277194010

namespace A239050

/-- `4*sqrt(A072861(n+1))` -/
def P12411714115277194010.Spec : Prop :=
  ∀ n, P12411714115277194010.a n = (A239050 (n + 1) : ℝ)

end A239050

/-! ## A239050.P16413428779801164936

`2*(A002659(n+1)+1)`
-/

namespace A239050.P16413428779801164936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A002659 (n + 1) + 1)

end

end A239050.P16413428779801164936

namespace A239050

/-- `2*(A002659(n+1)+1)` -/
def P16413428779801164936.Spec : Prop :=
  ∀ n, P16413428779801164936.a n = A239050 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16413428779801164936.correct : P16413428779801164936.Spec := by
  intro n
  simp only [A239050, Nat.add_sub_cancel, A239050.P16413428779801164936.a, A239050.P11778751463060976919.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A002659, A002659.P8948138163684764047.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239050

/-! ## A239050.P10388940219162471647

`4*(A088580(n+1)-1)`
-/

namespace A239050.P10388940219162471647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A088580 (n + 1) - 1)

end

end A239050.P10388940219162471647

namespace A239050

/-- `4*(A088580(n+1)-1)` -/
def P10388940219162471647.Spec : Prop :=
  ∀ n, P10388940219162471647.a n = A239050 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10388940219162471647.correct : P10388940219162471647.Spec := by
  intro n
  simp only [A239050, Nat.add_sub_cancel, A239050.P10388940219162471647.a, A239050.P11778751463060976919.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A088580, A088580.P3089093194242277422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239050

/-! ## A239050.P12917802938779483979

`2*A326136(2*(n+1))`
-/

namespace A239050.P12917802938779483979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A326136 (2 * (n + 1))

end

end A239050.P12917802938779483979

namespace A239050

/-- `2*A326136(2*(n+1))` -/
def P12917802938779483979.Spec : Prop :=
  ∀ n, P12917802938779483979.a n = A239050 (n + 1)

end A239050

/-! ## A239050.P14721370028670661919

`4*A245092(2*n+1)`
-/

namespace A239050.P14721370028670661919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A245092 (2 * n + 1)

end

end A239050.P14721370028670661919

namespace A239050

/-- `4*A245092(2*n+1)` -/
def P14721370028670661919.Spec : Prop :=
  ∀ n, P14721370028670661919.a n = A239050 (n + 1)

end A239050

/-! ## A239050.P18399113393225668616

`2/3*A274536(n+1)`
-/

namespace A239050.P18399113393225668616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (A274536 (n + 1) : ℚ)

end

end A239050.P18399113393225668616

namespace A239050

/-- `2/3*A274536(n+1)` -/
def P18399113393225668616.Spec : Prop :=
  ∀ n, P18399113393225668616.a n = (A239050 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18399113393225668616.correct : P18399113393225668616.Spec := by
  intro n
  simp only [A239050, Nat.add_sub_cancel, A239050.P18399113393225668616.a, A239050.P11778751463060976919.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A274536, A274536.P12250643141026633019.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239050

/-! ## A239050.P18349962881307047326

`4/3*A272027(n+1)`
-/

namespace A239050.P18349962881307047326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) / 3 * (A272027 (n + 1) : ℚ)

end

end A239050.P18349962881307047326

namespace A239050

/-- `4/3*A272027(n+1)` -/
def P18349962881307047326.Spec : Prop :=
  ∀ n, P18349962881307047326.a n = (A239050 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18349962881307047326.correct : P18349962881307047326.Spec := by
  intro n
  simp only [A239050, Nat.add_sub_cancel, A239050.P18349962881307047326.a, A239050.P11778751463060976919.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A272027, A272027.P17950759033993077215.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239050

/-! ## A239050.P685548997873511968

`2/5*A326122(n+1)`
-/

namespace A239050.P685548997873511968
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 5 * (A326122 (n + 1) : ℚ)

end

end A239050.P685548997873511968

namespace A239050

/-- `2/5*A326122(n+1)` -/
def P685548997873511968.Spec : Prop :=
  ∀ n, P685548997873511968.a n = (A239050 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P685548997873511968.correct : P685548997873511968.Spec := by
  intro n
  simp only [A239050, Nat.add_sub_cancel, A239050.P685548997873511968.a, A239050.P11778751463060976919.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A326122, A326122.P5183926465066856116.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239050

/-! ## A239050.P2691871856531330594

`4/5*A274535(n+1)`
-/

namespace A239050.P2691871856531330594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) / 5 * (A274535 (n + 1) : ℚ)

end

end A239050.P2691871856531330594

namespace A239050

/-- `4/5*A274535(n+1)` -/
def P2691871856531330594.Spec : Prop :=
  ∀ n, P2691871856531330594.a n = (A239050 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2691871856531330594.correct : P2691871856531330594.Spec := by
  intro n
  simp only [A239050, Nat.add_sub_cancel, A239050.P2691871856531330594.a, A239050.P11778751463060976919.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A274535, A274535.P4233430454223343819.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239050

/-! ## A239050.P724939812028399904

`4*(A001065(n+1)+n+1)`
-/

namespace A239050.P724939812028399904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A001065 (n + 1) + (n + 1 : ℤ))

end

end A239050.P724939812028399904

namespace A239050

/-- `4*(A001065(n+1)+n+1)` -/
def P724939812028399904.Spec : Prop :=
  ∀ n, P724939812028399904.a n = A239050 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P724939812028399904.correct : P724939812028399904.Spec := by
  intro n
  simp only [A239050, Nat.add_sub_cancel, A239050.P724939812028399904.a, A239050.P11778751463060976919.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239050

/-!
# A239052: Sum of divisors of 4*n-2.

The programs for A239052, the canonical program `A239052.P10933618441211416237` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239052 has offset 1).

The definition of A239052 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239052.P10933618441211416237

`3*A008438(n)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A239052

/-- `3*A008438(n)` -/
def P10933618441211416237.Spec : Prop :=
  ∀ n, P10933618441211416237.a n = A239052 (n + 1)

theorem P10933618441211416237.correct : P10933618441211416237.Spec := by
  intro n
  simp only [A239052, Nat.add_sub_cancel]

end A239052

/-! ## A239052.P4585060717010492502

`A000203(4*(n+1)-2)`
-/

namespace A239052.P4585060717010492502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (4 * (n + 1) - 2)

end

end A239052.P4585060717010492502

namespace A239052

/-- `A000203(4*(n+1)-2)` -/
def P4585060717010492502.Spec : Prop :=
  ∀ n, P4585060717010492502.a n = A239052 (n + 1)

end A239052

/-! ## A239052.P14697505935291208993

`∑{d}[2+4*n, #]`
-/

namespace A239052.P14697505935291208993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + 4 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A239052.P14697505935291208993

namespace A239052

/-- `∑{d}[2+4*n, #]` -/
def P14697505935291208993.Spec : Prop :=
  ∀ n, (P14697505935291208993.a n : ℤ) = A239052 (n + 1)

end A239052

/-! ## A239052.P9878666185836501768

`3*∑{d}[Δ[n²], #]`
-/

namespace A239052.P9878666185836501768
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A239052.P9878666185836501768

namespace A239052

/-- `3*∑{d}[Δ[n²], #]` -/
def P9878666185836501768.Spec : Prop :=
  ∀ n, (P9878666185836501768.a n : ℤ) = A239052 (n + 1)

end A239052

/-! ## A239052.P3968941840434146502

`∑{d}[or(1, 2*n), #]*3`
-/

namespace A239052.P3968941840434146502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d) * 3

end

end A239052.P3968941840434146502

namespace A239052

/-- `∑{d}[or(1, 2*n), #]*3` -/
def P3968941840434146502.Spec : Prop :=
  ∀ n, (P3968941840434146502.a n : ℤ) = A239052 (n + 1)

end A239052

/-! ## A239052.P12816468597709591159

`∑{d}[4+a(n-1), #%#²]+1` with `a(0)=2`
-/

namespace A239052.P12816468597709591159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  4 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d % d ^ 2 + 1

end

end A239052.P12816468597709591159

namespace A239052

/-- `∑{d}[4+a(n-1), #%#²]+1` -/
def P12816468597709591159.Spec : Prop :=
  ∀ n, (P12816468597709591159.a n : ℤ) = A239052 (n + 1)

end A239052

/-! ## A239052.P5572799714266101976

`A062731(Δ[n²])`
-/

namespace A239052.P5572799714266101976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062731 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A239052.P5572799714266101976

namespace A239052

/-- `A062731(Δ[n²])` -/
def P5572799714266101976.Spec : Prop :=
  ∀ n, P5572799714266101976.a n = A239052 (n + 1)

end A239052

/-! ## A239052.P4838602581484810808

`abs(3*A121613(n))`
-/

namespace A239052.P4838602581484810808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 * A121613 n|

end

end A239052.P4838602581484810808

namespace A239052

/-- `abs(3*A121613(n))` -/
def P4838602581484810808.Spec : Prop :=
  ∀ n, P4838602581484810808.a n = A239052 (n + 1)

end A239052

/-! ## A239052.P14782888268667976720

`3/2*A005880(n)`
-/

namespace A239052.P14782888268667976720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * (A005880 n : ℚ)

end

end A239052.P14782888268667976720

namespace A239052

/-- `3/2*A005880(n)` -/
def P14782888268667976720.Spec : Prop :=
  ∀ n, P14782888268667976720.a n = (A239052 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14782888268667976720.correct : P14782888268667976720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239052] [A239052.P14782888268667976720.a, A239052.P10933618441211416237.a] [A005880, A005880.P18334174250944782880.a, A008438, A008438.P15910146822394179905.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A239052

/-! ## A239052.P1860917219363703399

`3*A000203(Δ[n²])`
-/

namespace A239052.P1860917219363703399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000203 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A239052.P1860917219363703399

namespace A239052

/-- `3*A000203(Δ[n²])` -/
def P1860917219363703399.Spec : Prop :=
  ∀ n, P1860917219363703399.a n = A239052 (n + 1)

end A239052

/-! ## A239052.P16390431826631398482

`3*A115607(2*n+1)`
-/

namespace A239052.P16390431826631398482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A115607 (2 * n + 1)

end

end A239052.P16390431826631398482

namespace A239052

/-- `3*A115607(2*n+1)` -/
def P16390431826631398482.Spec : Prop :=
  ∀ n, P16390431826631398482.a n = A239052 (n + 1)

end A239052

/-! ## A239052.P12608998740589004726

`A008438(n)+A005880(n)`
-/

namespace A239052.P12608998740589004726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008438 n + A005880 n

end

end A239052.P12608998740589004726

namespace A239052

/-- `A008438(n)+A005880(n)` -/
def P12608998740589004726.Spec : Prop :=
  ∀ n, P12608998740589004726.a n = A239052 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12608998740589004726.correct : P12608998740589004726.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239052] [A239052.P12608998740589004726.a, A239052.P10933618441211416237.a] [A005880, A005880.P18334174250944782880.a, A008438, A008438.P15910146822394179905.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A239052

/-! ## A239052.P6013584439503668227

`A121613(n)*A174971(n)`
-/

namespace A239052.P6013584439503668227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121613 n * A174971 n

end

end A239052.P6013584439503668227

namespace A239052

/-- `A121613(n)*A174971(n)` -/
def P6013584439503668227.Spec : Prop :=
  ∀ n, P6013584439503668227.a n = A239052 (n + 1)

end A239052

/-! ## A239052.P6819266987979853729

`A005880(n)+A000203(2*n+1)`
-/

namespace A239052.P6819266987979853729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005880 n + A000203 (2 * n + 1)

end

end A239052.P6819266987979853729

namespace A239052

/-- `A005880(n)+A000203(2*n+1)` -/
def P6819266987979853729.Spec : Prop :=
  ∀ n, P6819266987979853729.a n = A239052 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6819266987979853729.correct : P6819266987979853729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239052] [A239052.P6819266987979853729.a, A239052.P10933618441211416237.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A005880, A005880.P18334174250944782880.a, A008438, A008438.P15910146822394179905.a]

end A239052

/-! ## A239052.P9184817584989232790

`3*A069184(2*n+1)`
-/

namespace A239052.P9184817584989232790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A069184 (2 * n + 1)

end

end A239052.P9184817584989232790

namespace A239052

/-- `3*A069184(2*n+1)` -/
def P9184817584989232790.Spec : Prop :=
  ∀ n, P9184817584989232790.a n = A239052 (n + 1)

end A239052

/-! ## A239052.P16889092761319484040

`A000203(A051062(n))/5`
-/

namespace A239052.P16889092761319484040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (A051062 n).toNat : ℚ) / 5

end

end A239052.P16889092761319484040

namespace A239052

/-- `A000203(A051062(n))/5` -/
def P16889092761319484040.Spec : Prop :=
  ∀ n, P16889092761319484040.a n = (A239052 (n + 1) : ℚ)

end A239052

/-! ## A239052.P4189752191171072902

`A272027(Δ[n²])`
-/

namespace A239052.P4189752191171072902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272027 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A239052.P4189752191171072902

namespace A239052

/-- `A272027(Δ[n²])` -/
def P4189752191171072902.Spec : Prop :=
  ∀ n, P4189752191171072902.a n = A239052 (n + 1)

end A239052

/-! ## A239052.P8187129206663788087

`A002660(Δ[n²])+2`
-/

namespace A239052.P8187129206663788087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002660 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 2

end

end A239052.P8187129206663788087

namespace A239052

/-- `A002660(Δ[n²])+2` -/
def P8187129206663788087.Spec : Prop :=
  ∀ n, P8187129206663788087.a n = A239052 (n + 1)

end A239052

/-! ## A239052.P1024155044910998229

`3*A000593(Δ[n²])`
-/

namespace A239052.P1024155044910998229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000593 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A239052.P1024155044910998229

namespace A239052

/-- `3*A000593(Δ[n²])` -/
def P1024155044910998229.Spec : Prop :=
  ∀ n, P1024155044910998229.a n = A239052 (n + 1)

end A239052

/-! ## A239052.P708479431836321356

`3*A002129(Δ[n²])`
-/

namespace A239052.P708479431836321356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A002129 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A239052.P708479431836321356

namespace A239052

/-- `3*A002129(Δ[n²])` -/
def P708479431836321356.Spec : Prop :=
  ∀ n, P708479431836321356.a n = A239052 (n + 1)

end A239052

/-!
# A239053: Sum of divisors of 4*n-1.

The programs for A239053, the canonical program `A239053.P13241166166120264042` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239053 has offset 1).

The definition of A239053 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239053.P13241166166120264042

`4*A097723(n)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A239053

/-- `4*A097723(n)` -/
def P13241166166120264042.Spec : Prop :=
  ∀ n, P13241166166120264042.a n = A239053 (n + 1)

theorem P13241166166120264042.correct : P13241166166120264042.Spec := by
  intro n
  simp only [A239053, Nat.add_sub_cancel]

end A239053

/-! ## A239053.P11337368928804631693

`A000203(4*(n+1)-1)`
-/

namespace A239053.P11337368928804631693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (4 * (n + 1) - 1)

end

end A239053.P11337368928804631693

namespace A239053

/-- `A000203(4*(n+1)-1)` -/
def P11337368928804631693.Spec : Prop :=
  ∀ n, P11337368928804631693.a n = A239053 (n + 1)

end A239053

/-! ## A239053.P7129400096793729239

`∑{d}[record[xor(3, n)], #]`
-/

namespace A239053.P7129400096793729239
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A239053.P7129400096793729239

namespace A239053

/-- `∑{d}[record[xor(3, n)], #]` -/
def P7129400096793729239.Spec : Prop :=
  ∀ n, (P7129400096793729239.a n : ℤ) = A239053 (n + 1)

end A239053

/-! ## A239053.P9556555101381305746

`∑{d}[3+4*n, #]`
-/

namespace A239053.P9556555101381305746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + 4 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A239053.P9556555101381305746

namespace A239053

/-- `∑{d}[3+4*n, #]` -/
def P9556555101381305746.Spec : Prop :=
  ∀ n, (P9556555101381305746.a n : ℤ) = A239053 (n + 1)

end A239053

/-! ## A239053.P16211792990492187086

`and(∑{d}[a(n-1)+4, #], -2)` with `a(0)=3`
-/

namespace A239053.P16211792990492187086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (-2)

end

end A239053.P16211792990492187086

namespace A239053

/-- `and(∑{d}[a(n-1)+4, #], -2)` -/
def P16211792990492187086.Spec : Prop :=
  ∀ n, P16211792990492187086.a n = A239053 (n + 1)

end A239053

/-! ## A239053.P12882258154900030722

`A008438(Δ[n²])`
-/

namespace A239053.P12882258154900030722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008438 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A239053.P12882258154900030722

namespace A239053

/-- `A008438(Δ[n²])` -/
def P12882258154900030722.Spec : Prop :=
  ∀ n, P12882258154900030722.a n = A239053 (n + 1)

end A239053

/-! ## A239053.P12135917311191431186

`A000203(8*n+6)/3`
-/

namespace A239053.P12135917311191431186
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (8 * n + 6) : ℚ) / 3

end

end A239053.P12135917311191431186

namespace A239053

/-- `A000203(8*n+6)/3` -/
def P12135917311191431186.Spec : Prop :=
  ∀ n, P12135917311191431186.a n = (A239053 (n + 1) : ℚ)

end A239053

/-! ## A239053.P16416583523888182014

`A000027(∑{d}[or(3, 4*n), #])`
-/

namespace A239053.P16416583523888182014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A239053.P16416583523888182014

namespace A239053

/-- `A000027(∑{d}[or(3, 4*n), #])` -/
def P16416583523888182014.Spec : Prop :=
  ∀ n, P16416583523888182014.a n = A239053 (n + 1)

end A239053

/-! ## A239053.P12672354215372138908

`A363359(n+1)+A363291(n+1)`
-/

namespace A239053.P12672354215372138908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363359 (n + 1) + A363291 (n + 1)

end

end A239053.P12672354215372138908

namespace A239053

/-- `A363359(n+1)+A363291(n+1)` -/
def P12672354215372138908.Spec : Prop :=
  ∀ n, P12672354215372138908.a n = A239053 (n + 1)

end A239053

/-! ## A239053.P3161553860010312437

`A005880(Δ[n²])/2`
-/

namespace A239053.P3161553860010312437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005880 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A239053.P3161553860010312437

namespace A239053

/-- `A005880(Δ[n²])/2` -/
def P3161553860010312437.Spec : Prop :=
  ∀ n, P3161553860010312437.a n = (A239053 (n + 1) : ℚ)

end A239053

/-! ## A239053.P6874877705636310065

`abs(A121613(2*n+1))`
-/

namespace A239053.P6874877705636310065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A121613 (2 * n + 1)|

end

end A239053.P6874877705636310065

namespace A239053

/-- `abs(A121613(2*n+1))` -/
def P6874877705636310065.Spec : Prop :=
  ∀ n, P6874877705636310065.a n = A239053 (n + 1)

end A239053

/-! ## A239053.P18223482408637863863

`A239052(2*(n+1))/3`
-/

namespace A239053.P18223482408637863863
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239052 (2 * (n + 1)) : ℚ) / 3

end

end A239053.P18223482408637863863

namespace A239053

/-- `A239052(2*(n+1))/3` -/
def P18223482408637863863.Spec : Prop :=
  ∀ n, P18223482408637863863.a n = (A239053 (n + 1) : ℚ)

end A239053

/-! ## A239053.P8507650716271821902

`A005879(2*n+1)/8`
-/

namespace A239053.P8507650716271821902
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005879 (2 * n + 1) : ℚ) / 8

end

end A239053.P8507650716271821902

namespace A239053

/-- `A005879(2*n+1)/8` -/
def P8507650716271821902.Spec : Prop :=
  ∀ n, P8507650716271821902.a n = (A239053 (n + 1) : ℚ)

end A239053

/-! ## A239053.P7822535138726295545

`A008574(A097723(n))`
-/

namespace A239053.P7822535138726295545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A097723 n).toNat

end

end A239053.P7822535138726295545

namespace A239053

/-- `A008574(A097723(n))` -/
def P7822535138726295545.Spec : Prop :=
  ∀ n, P7822535138726295545.a n = A239053 (n + 1)

end A239053

/-! ## A239053.P4741337545674756664

`A060866(3*(n+1)+n)`
-/

namespace A239053.P4741337545674756664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060866 (3 * (n + 1) + n)

end

end A239053.P4741337545674756664

namespace A239053

/-- `A060866(3*(n+1)+n)` -/
def P4741337545674756664.Spec : Prop :=
  ∀ n, P4741337545674756664.a n = A239053 (n + 1)

end A239053

/-! ## A239053.P16487631547242697111

`A069184(3*(n+1)+n)`
-/

namespace A239053.P16487631547242697111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069184 (3 * (n + 1) + n)

end

end A239053.P16487631547242697111

namespace A239053

/-- `A069184(3*(n+1)+n)` -/
def P16487631547242697111.Spec : Prop :=
  ∀ n, P16487631547242697111.a n = A239053 (n + 1)

end A239053

/-! ## A239053.P16051122537524486136

`A000593(3*(n+1)+n)`
-/

namespace A239053.P16051122537524486136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (3 * (n + 1) + n)

end

end A239053.P16051122537524486136

namespace A239053

/-- `A000593(3*(n+1)+n)` -/
def P16051122537524486136.Spec : Prop :=
  ∀ n, P16051122537524486136.a n = A239053 (n + 1)

end A239053

/-! ## A239053.P15200661035004949133

`A002129(3*(n+1)+n)`
-/

namespace A239053.P15200661035004949133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002129 (3 * (n + 1) + n)

end

end A239053.P15200661035004949133

namespace A239053

/-- `A002129(3*(n+1)+n)` -/
def P15200661035004949133.Spec : Prop :=
  ∀ n, P15200661035004949133.a n = A239053 (n + 1)

end A239053

/-! ## A239053.P5147022096122643890

`A002131(3*(n+1)+n)`
-/

namespace A239053.P5147022096122643890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002131 (3 * (n + 1) + n)

end

end A239053.P5147022096122643890

namespace A239053

/-- `A002131(3*(n+1)+n)` -/
def P5147022096122643890.Spec : Prop :=
  ∀ n, P5147022096122643890.a n = A239053 (n + 1)

end A239053

/-! ## A239053.P3988549593134549686

`A033720(3*(n+1)+n)`
-/

namespace A239053.P3988549593134549686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033720 (3 * (n + 1) + n)

end

end A239053.P3988549593134549686

namespace A239053

/-- `A033720(3*(n+1)+n)` -/
def P3988549593134549686.Spec : Prop :=
  ∀ n, P3988549593134549686.a n = A239053 (n + 1)

end A239053

/-!
# A239054: Maximum of the partition function on the set of all partitions of n.

The programs for A239054, there is no canonical definition to state claims against.
-/

/-! ## A239054.P14642450167751816128

`A239314(n+1)+record[A173238(n)]`
-/

namespace A239054.P14642450167751816128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173238 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239314 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239054.P14642450167751816128

/-! ## A239054.P10284280114825772698

`A239314(n+1)+A000041(1+n)`
-/

namespace A239054.P10284280114825772698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239314 (n + 1) + A000041 (1 + n)

end

end A239054.P10284280114825772698

/-! ## A239054.P17960803081866472159

`A239314(n+1)+∑[A187219(n+1)]`
-/

namespace A239054.P17960803081866472159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187219 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239314 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239054.P17960803081866472159

/-! ## A239054.P16792003248790946979

`A239314(n+1)+record[A300383(n+1)]`
-/

namespace A239054.P16792003248790946979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300383 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239314 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239054.P16792003248790946979

/-! ## A239054.P6180105966061703290

`A239314(n+1)+record[A354234(n+1)]`
-/

namespace A239054.P6180105966061703290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354234 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239314 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239054.P6180105966061703290

/-!
# A239056: Sum of the parts in the partitions of 4n into 4 parts with smallest part = 1.

The programs for A239056, the canonical program `A239056.P4778160655351547124` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239056 has offset 1).

The definition of A239056 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239056.P4778160655351547124

`ogf((4+24x+60x^2+88x^3+64x^4+40x^5+8x^6)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239056

/-- `ogf((4+24x+60x^2+88x^3+64x^4+40x^5+8x^6)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))` -/
def P4778160655351547124.Spec : Prop :=
  ∀ n, P4778160655351547124.a n = A239056 (n + 1)

theorem P4778160655351547124.correct : P4778160655351547124.Spec := by
  intro n
  simp only [A239056, Nat.add_sub_cancel]

end A239056

/-! ## A239056.P13225973301136613556

`4*(n+1)*∑[comp[ceil(8*n/5)]]`
-/

namespace A239056.P13225973301136613556
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈8 * ((n : ℚ) / 5)⌉

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A239056.P13225973301136613556

namespace A239056

/-- `4*(n+1)*∑[comp[ceil(8*n/5)]]` -/
def P13225973301136613556.Spec : Prop :=
  ∀ n, (P13225973301136613556.a n : ℤ) = A239056 (n + 1)

end A239056

/-! ## A239056.P9529997064841290568

`A239057(n+1)+ceil((n+1)*(4*n+2)/3)`
-/

namespace A239056.P9529997064841290568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239057 (n + 1) + ⌈((n + 1) * (4 * n + 2) : ℚ) / 3⌉

end

end A239056.P9529997064841290568

namespace A239056

/-- `A239057(n+1)+ceil((n+1)*(4*n+2)/3)` -/
def P9529997064841290568.Spec : Prop :=
  ∀ n, P9529997064841290568.a n = A239056 (n + 1)

end A239056

/-! ## A239056.P6963904996068750173

`A239186(n+1)+A239059(n+1)`
-/

namespace A239056.P6963904996068750173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239186 (n + 1) + A239059 (n + 1)

end

end A239056.P6963904996068750173

namespace A239056

/-- `A239186(n+1)+A239059(n+1)` -/
def P6963904996068750173.Spec : Prop :=
  ∀ n, P6963904996068750173.a n = A239056 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6963904996068750173.correct : P6963904996068750173.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239056, Nat.add_sub_cancel, A239056.P6963904996068750173.a, A239056.P4778160655351547124.a, A239059, A239059.P2679582569914028325.a, A239186, A239186.P4129905874127729509.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [4, 24, 60, 88, 64, 40, 8] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [2, 19, 49, 76, 61, 39, 10] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [2, 5, 11, 12, 3, 1, -2] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239056

/-! ## A239056.P8437820228752380946

`A239059(n+1)+A240711(n+1)+A240707(n+1)`
-/

namespace A239056.P8437820228752380946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239059 (n + 1) + (A240711 (n + 1) + A240707 (n + 1))

end

end A239056.P8437820228752380946

namespace A239056

/-- `A239059(n+1)+A240711(n+1)+A240707(n+1)` -/
def P8437820228752380946.Spec : Prop :=
  ∀ n, P8437820228752380946.a n = A239056 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8437820228752380946.correct : P8437820228752380946.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239056, Nat.add_sub_cancel, A239056.P8437820228752380946.a, A239056.P4778160655351547124.a, A239059, A239059.P2679582569914028325.a, A240707, A240707.P12663547905591977506.a, A240711, A240711.P14167126214581270273.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [4, 24, 60, 88, 64, 40, 8] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 13, 33, 52, 43, 27, 7] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 6, 16, 24, 18, 12, 3] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [2, 5, 11, 12, 3, 1, -2] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239056

/-! ## A239056.P8112062402240823909

`A238702(n+1)+A239057(n+1)-A238706(n+1)`
-/

namespace A239056.P8112062402240823909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238702 (n + 1) + (A239057 (n + 1) - A238706 (n + 1))

end

end A239056.P8112062402240823909

namespace A239056

/-- `A238702(n+1)+A239057(n+1)-A238706(n+1)` -/
def P8112062402240823909.Spec : Prop :=
  ∀ n, P8112062402240823909.a n = A239056 (n + 1)

end A239056

/-! ## A239056.P9613080360940426252

`A238328(n+1)*A238705(n+1)/A238340(n+1)`
-/

namespace A239056.P9613080360940426252
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A238328 (n + 1) * A238705 (n + 1) : ℚ) / (A238340 (n + 1) : ℚ)

end

end A239056.P9613080360940426252

namespace A239056

/-- `A238328(n+1)*A238705(n+1)/A238340(n+1)` -/
def P9613080360940426252.Spec : Prop :=
  ∀ n, P9613080360940426252.a n = (A239056 (n + 1) : ℚ)

end A239056

/-! ## A239056.P5206877654098599545

`record[A007980(n)*A008574(A028242(n))]`
-/

namespace A239056.P5206877654098599545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007980 n * A008574 (A028242 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239056.P5206877654098599545

namespace A239056

/-- `record[A007980(n)*A008574(A028242(n))]` -/
def P5206877654098599545.Spec : Prop :=
  ∀ n, P5206877654098599545.a n = A239056 (n + 1)

end A239056

/-! ## A239056.P7312610480128011213

`A260253(4*n+3)+A239057(n+1)`
-/

namespace A239056.P7312610480128011213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260253 (4 * n + 3) + A239057 (n + 1)

end

end A239056.P7312610480128011213

namespace A239056

/-- `A260253(4*n+3)+A239057(n+1)` -/
def P7312610480128011213.Spec : Prop :=
  ∀ n, P7312610480128011213.a n = A239056 (n + 1)

end A239056

/-! ## A239056.P453413346098501038

`A266755(8*n)+A239057(n+1)`
-/

namespace A239056.P453413346098501038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266755 (8 * n) + A239057 (n + 1)

end

end A239056.P453413346098501038

namespace A239056

/-- `A266755(8*n)+A239057(n+1)` -/
def P453413346098501038.Spec : Prop :=
  ∀ n, P453413346098501038.a n = A239056 (n + 1)

end A239056

/-!
# A239057: Sum of the parts in the partitions of 4n into 4 parts with smallest part equal to 1 minus the number of these partitions.

The programs for A239057, the canonical program `A239057.P3481581294101736723` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239057 has offset 1).

The definition of A239057 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239057.P3695752637792061794

`ogf((3+22x+57x^2+87x^3+66x^4+43x^5+10x^6)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))`
-/

namespace A239057.P3695752637792061794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 22, 57, 87, 66, 43, 10] [1, -2, 1, -2, 4, -2, 1, -2, 1] n

end

end A239057.P3695752637792061794

namespace A239057

/-- `ogf((3+22x+57x^2+87x^3+66x^4+43x^5+10x^6)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))` -/
def P3695752637792061794.Spec : Prop :=
  ∀ n, P3695752637792061794.a n = A239057 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3695752637792061794.correct : P3695752637792061794.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239057, Nat.add_sub_cancel, A239057.P3695752637792061794.a, A239057.P3481581294101736723.a, A238705, A238705.P6402588965436703611.a, A239056, A239056.P4778160655351547124.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [3, 22, 57, 87, 66, 43, 10] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [4, 24, 60, 88, 64, 40, 8] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239057

/-! ## A239057.P3481581294101736723

`A239056(n+1)-A238705(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A239057

/-- `A239056(n+1)-A238705(n+1)` -/
def P3481581294101736723.Spec : Prop :=
  ∀ n, P3481581294101736723.a n = A239057 (n + 1)

theorem P3481581294101736723.correct : P3481581294101736723.Spec := by
  intro n
  simp only [A239057, Nat.add_sub_cancel]

end A239057

/-! ## A239057.P3022927380536100835

`round((4*n+3)²/12)*record[xor(3, n)]`
-/

namespace A239057.P3022927380536100835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((4 * n + 3) ^ 2 : ℚ) / 12) * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ)

end

end A239057.P3022927380536100835

namespace A239057

/-- `round((4*n+3)²/12)*record[xor(3, n)]` -/
def P3022927380536100835.Spec : Prop :=
  ∀ n, P3022927380536100835.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P9068223233522439350

`A004767(n)*A238705(n+1)`
-/

namespace A239057.P9068223233522439350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n * A238705 (n + 1)

end

end A239057.P9068223233522439350

namespace A239057

/-- `A004767(n)*A238705(n+1)` -/
def P9068223233522439350.Spec : Prop :=
  ∀ n, P9068223233522439350.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P14816200133615006227

`A239195(n+1)+A239186(n+1)`
-/

namespace A239057.P14816200133615006227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239195 (n + 1) + A239186 (n + 1)

end

end A239057.P14816200133615006227

namespace A239057

/-- `A239195(n+1)+A239186(n+1)` -/
def P14816200133615006227.Spec : Prop :=
  ∀ n, P14816200133615006227.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P16115867314243006255

`A239056(n+1)-∑[A047539(n+1)-1]`
-/

namespace A239057.P16115867314243006255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047539 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239056 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239057.P16115867314243006255

namespace A239057

/-- `A239056(n+1)-∑[A047539(n+1)-1]` -/
def P16115867314243006255.Spec : Prop :=
  ∀ n, P16115867314243006255.a n = A239057 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16115867314243006255.correct : P16115867314243006255.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239057] [A239057.P16115867314243006255.f1, A239057.P16115867314243006255.a, A239057.P3481581294101736723.a] [A047539, A047539.P10973814511675660227.a, A238705, A238705.P6402588965436703611.a, A239056, A239056.P4778160655351547124.a]

end A239057

/-! ## A239057.P14136881039321123777

`A239056(n+1)-(A256320(n)+1+n+n)`
-/

namespace A239057.P14136881039321123777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239056 (n + 1) - (A256320 n + 1 + (n : ℤ) + (n : ℤ))

end

end A239057.P14136881039321123777

namespace A239057

/-- `A239056(n+1)-(A256320(n)+1+n+n)` -/
def P14136881039321123777.Spec : Prop :=
  ∀ n, P14136881039321123777.a n = A239057 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14136881039321123777.correct : P14136881039321123777.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239057] [A239057.P14136881039321123777.a, A239057.P3481581294101736723.a] [A238705, A238705.P6402588965436703611.a, A239056, A239056.P4778160655351547124.a, A256320, A256320.P56572884103579962.a]

end A239057

/-! ## A239057.P8104056508154825232

`A239195(n+1)+A240711(n+1)+A240707(n+1)`
-/

namespace A239057.P8104056508154825232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239195 (n + 1) + (A240711 (n + 1) + A240707 (n + 1))

end

end A239057.P8104056508154825232

namespace A239057

/-- `A239195(n+1)+A240711(n+1)+A240707(n+1)` -/
def P8104056508154825232.Spec : Prop :=
  ∀ n, P8104056508154825232.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P13656461315942375399

`A238706(n+1)+A239056(n+1)-A238702(n+1)`
-/

namespace A239057.P13656461315942375399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238706 (n + 1) + (A239056 (n + 1) - A238702 (n + 1))

end

end A239057.P13656461315942375399

namespace A239057

/-- `A238706(n+1)+A239056(n+1)-A238702(n+1)` -/
def P13656461315942375399.Spec : Prop :=
  ∀ n, P13656461315942375399.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P5244670166339396262

`A239059(n+1)+A239186(n+1)-A238705(n+1)`
-/

namespace A239057.P5244670166339396262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239059 (n + 1) + (A239186 (n + 1) - A238705 (n + 1))

end

end A239057.P5244670166339396262

namespace A239057

/-- `A239059(n+1)+A239186(n+1)-A238705(n+1)` -/
def P5244670166339396262.Spec : Prop :=
  ∀ n, P5244670166339396262.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P7060472206958994826

`A239056(n+1)+A239195(n+1)-A239059(n+1)`
-/

namespace A239057.P7060472206958994826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239056 (n + 1) + (A239195 (n + 1) - A239059 (n + 1))

end

end A239057.P7060472206958994826

namespace A239057

/-- `A239056(n+1)+A239195(n+1)-A239059(n+1)` -/
def P7060472206958994826.Spec : Prop :=
  ∀ n, P7060472206958994826.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P13464870334688376864

`A239056(n+1)-∑[A047480(n+2)-4]`
-/

namespace A239057.P13464870334688376864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047480 (n + 2) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239056 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239057.P13464870334688376864

namespace A239057

/-- `A239056(n+1)-∑[A047480(n+2)-4]` -/
def P13464870334688376864.Spec : Prop :=
  ∀ n, P13464870334688376864.a n = A239057 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13464870334688376864.correct : P13464870334688376864.Spec := by
  sequence_tactic Tactics.window7_closers_references [A239057] [A239057.P13464870334688376864.f1, A239057.P13464870334688376864.a, A239057.P3481581294101736723.a] [A047480, A047480.P4090290522917713436.a, A238705, A238705.P6402588965436703611.a, A239056, A239056.P4778160655351547124.a]

end A239057

/-! ## A239057.P18013466021173036449

`(4*n+3)*A007980(2*n)`
-/

namespace A239057.P18013466021173036449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 3 : ℤ) * A007980 (2 * n)

end

end A239057.P18013466021173036449

namespace A239057

/-- `(4*n+3)*A007980(2*n)` -/
def P18013466021173036449.Spec : Prop :=
  ∀ n, P18013466021173036449.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P444141564493932026

`(A281333(2*n)+n)*(4*n+3)`
-/

namespace A239057.P444141564493932026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A281333 (2 * n) + (n : ℤ)) * (4 * n + 3 : ℤ)

end

end A239057.P444141564493932026

namespace A239057

/-- `(A281333(2*n)+n)*(4*n+3)` -/
def P444141564493932026.Spec : Prop :=
  ∀ n, P444141564493932026.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P8519633921363332042

`A239056(n+1)-A007980(2*n)`
-/

namespace A239057.P8519633921363332042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239056 (n + 1) - A007980 (2 * n)

end

end A239057.P8519633921363332042

namespace A239057

/-- `A239056(n+1)-A007980(2*n)` -/
def P8519633921363332042.Spec : Prop :=
  ∀ n, P8519633921363332042.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P207566627217541737

`A239056(n+1)-∑[A047498(2*n+1)+1]`
-/

namespace A239057.P207566627217541737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047498 (2 * n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239056 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239057.P207566627217541737

namespace A239057

/-- `A239056(n+1)-∑[A047498(2*n+1)+1]` -/
def P207566627217541737.Spec : Prop :=
  ∀ n, P207566627217541737.a n = A239057 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P207566627217541737.correct : P207566627217541737.Spec := by
  sequence_tactic Tactics.window7_closers_references [A239057] [A239057.P207566627217541737.f1, A239057.P207566627217541737.a, A239057.P3481581294101736723.a] [A047498, A047498.P7911744704374876001.a, A238705, A238705.P6402588965436703611.a, A239056, A239056.P4778160655351547124.a]

end A239057

/-! ## A239057.P628154008747918087

`A239056(n+1)-∑[A002264(2*(n+1)+1)+2*n]`
-/

namespace A239057.P628154008747918087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (2 * (n + 1) + 1) + (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239056 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239057.P628154008747918087

namespace A239057

/-- `A239056(n+1)-∑[A002264(2*(n+1)+1)+2*n]` -/
def P628154008747918087.Spec : Prop :=
  ∀ n, P628154008747918087.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P17906429438349354566

`A001399(4*n)*(4*n+3)`
-/

namespace A239057.P17906429438349354566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 (4 * n) * (4 * n + 3 : ℤ)

end

end A239057.P17906429438349354566

namespace A239057

/-- `A001399(4*n)*(4*n+3)` -/
def P17906429438349354566.Spec : Prop :=
  ∀ n, P17906429438349354566.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P16036560379295213070

`(4*n+3)*A001399(A008574(n))`
-/

namespace A239057.P16036560379295213070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 3 : ℤ) * A001399 (A008574 n).toNat

end

end A239057.P16036560379295213070

namespace A239057

/-- `(4*n+3)*A001399(A008574(n))` -/
def P16036560379295213070.Spec : Prop :=
  ∀ n, P16036560379295213070.a n = A239057 (n + 1)

end A239057

/-! ## A239057.P13661517897505581520

`A350042(3*(n+1)+n)`
-/

namespace A239057.P13661517897505581520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350042 (3 * (n + 1) + n)

end

end A239057.P13661517897505581520

namespace A239057

/-- `A350042(3*(n+1)+n)` -/
def P13661517897505581520.Spec : Prop :=
  ∀ n, P13661517897505581520.a n = A239057 (n + 1)

end A239057

/-!
# A239058: Numbers whose divisors all appear as a substring in their decimal expansion.

The programs for A239058, there is no canonical definition to state claims against.
-/

/-! ## A239058.P3858280685258831800

`∩[A055977(1+n), A092911(n+1)]`
-/

namespace A239058.P3858280685258831800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055977 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092911 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239058.P3858280685258831800

/-! ## A239058.P10926556573836804428

`∩[A055977(n+1), A092912(n+1)]`
-/

namespace A239058.P10926556573836804428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092912 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239058.P10926556573836804428

/-! ## A239058.P17010375357420565834

`∩[A092911(n+1), A130073(n+1)]`
-/

namespace A239058.P17010375357420565834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092911 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130073 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239058.P17010375357420565834

/-! ## A239058.P1865992406529099969

`∩[A092912(n+1), A130073(n+1)]`
-/

namespace A239058.P1865992406529099969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092912 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130073 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239058.P1865992406529099969

/-! ## A239058.P15561920950680676661

`∩[A063752(n+1), A092911(n+1)]`
-/

namespace A239058.P15561920950680676661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063752 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092911 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239058.P15561920950680676661

/-! ## A239058.P15742535037681279468

`∩[A092911(n+1), A102553(n+1)]`
-/

namespace A239058.P15742535037681279468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092911 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102553 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239058.P15742535037681279468

/-! ## A239058.P210258812030649741

`filter[A092911(n+1), A174897(#)]`
-/

namespace A239058.P210258812030649741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092911 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A239058.P210258812030649741

/-! ## A239058.P2335071380291187330

`filter[A092912(n+1), A174897(#)]`
-/

namespace A239058.P2335071380291187330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092912 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A239058.P2335071380291187330

/-! ## A239058.P15158193201579444223

`filter[A092911(n+1), A325321(#)]`
-/

namespace A239058.P15158193201579444223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092911 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A325321 (f1 j).toNat = 1) n)

end

end A239058.P15158193201579444223

/-! ## A239058.P13809210804242188534

`∩[A375960(n+1), A092911(n+1)]`
-/

namespace A239058.P13809210804242188534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375960 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092911 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239058.P13809210804242188534

/-! ## A239058.P15455669219035523077

`∩[A092911(n+1), A100959(n+1)]`
-/

namespace A239058.P15455669219035523077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092911 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100959 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239058.P15455669219035523077

/-! ## A239058.P7298989230809218831

`filter[A092911(n+1), A190938(#)]`
-/

namespace A239058.P7298989230809218831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092911 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A190938 (f1 j).toNat = 1) n)

end

end A239058.P7298989230809218831

/-! ## A239058.P1323813510155041946

`eq[A000005(n+1), A121041(n+1)]+1`
-/

namespace A239058.P1323813510155041946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121041 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A239058.P1323813510155041946

/-! ## A239058.P16289977390595343178

`eq[A048272(n+1), A121041(n+1)]+1`
-/

namespace A239058.P16289977390595343178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121041 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A239058.P16289977390595343178

/-! ## A239058.P12283476156856074106

`A109613(eq[A048272(n+1), A121041(n+1)])`
-/

namespace A239058.P12283476156856074106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121041 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A239058.P12283476156856074106

/-! ## A239058.P6791667783768240649

`∩[A092911(n+1), A174895(n+1)]`
-/

namespace A239058.P6791667783768240649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092911 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174895 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239058.P6791667783768240649

/-! ## A239058.P12544322521668992790

`∩[A092912(n+1), A174895(n+1)]`
-/

namespace A239058.P12544322521668992790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092912 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174895 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239058.P12544322521668992790

/-!
# A239059: Sum of the two smallest parts from the partitions of 4n into 4 parts with smallest part = 1.

The programs for A239059, the canonical program `A239059.P2679582569914028325` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239059 has offset 1).

The definition of A239059 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239059.P2679582569914028325

`ogf((2+5x+11x^2+12x^3+3x^4+x^5-2x^6)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239059

/-- `ogf((2+5x+11x^2+12x^3+3x^4+x^5-2x^6)/(1-2x+x^2-2x^3+4x^4-2x^5+x^6-2x^7+x^8))` -/
def P2679582569914028325.Spec : Prop :=
  ∀ n, P2679582569914028325.a n = A239059 (n + 1)

theorem P2679582569914028325.correct : P2679582569914028325.Spec := by
  intro n
  simp only [A239059, Nat.add_sub_cancel]

end A239059

/-! ## A239059.P17968933749774508671

`A239195(n+1)+A238705(n+1)`
-/

namespace A239059.P17968933749774508671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239195 (n + 1) + A238705 (n + 1)

end

end A239059.P17968933749774508671

namespace A239059

/-- `A239195(n+1)+A238705(n+1)` -/
def P17968933749774508671.Spec : Prop :=
  ∀ n, P17968933749774508671.a n = A239059 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P17968933749774508671.correct : P17968933749774508671.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239059, Nat.add_sub_cancel, A239059.P17968933749774508671.a, A239059.P2679582569914028325.a, A238705, A238705.P6402588965436703611.a, A239195, A239195.P3216770539635917079.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [2, 5, 11, 12, 3, 1, -2] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 3, 8, 11, 5, 4] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239059

/-! ## A239059.P2991087324031160752

`A239056(n+1)-A239186(n+1)`
-/

namespace A239059.P2991087324031160752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239056 (n + 1) - A239186 (n + 1)

end

end A239059.P2991087324031160752

namespace A239059

/-- `A239056(n+1)-A239186(n+1)` -/
def P2991087324031160752.Spec : Prop :=
  ∀ n, P2991087324031160752.a n = A239059 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P2991087324031160752.correct : P2991087324031160752.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239059, Nat.add_sub_cancel, A239059.P2991087324031160752.a, A239059.P2679582569914028325.a, A239056, A239056.P4778160655351547124.a, A239186, A239186.P4129905874127729509.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [2, 5, 11, 12, 3, 1, -2] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [2, 19, 49, 76, 61, 39, 10] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [4, 24, 60, 88, 64, 40, 8] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239059

/-! ## A239059.P3066034659262256106

`A238702(n+1)+A239195(n+1)-A238706(n+1)`
-/

namespace A239059.P3066034659262256106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238702 (n + 1) + (A239195 (n + 1) - A238706 (n + 1))

end

end A239059.P3066034659262256106

namespace A239059

/-- `A238702(n+1)+A239195(n+1)-A238706(n+1)` -/
def P3066034659262256106.Spec : Prop :=
  ∀ n, P3066034659262256106.a n = A239059 (n + 1)

end A239059

/-! ## A239059.P9902486721576206543

`A238705(n+1)+A239057(n+1)-A239186(n+1)`
-/

namespace A239059.P9902486721576206543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238705 (n + 1) + (A239057 (n + 1) - A239186 (n + 1))

end

end A239059.P9902486721576206543

namespace A239059

/-- `A238705(n+1)+A239057(n+1)-A239186(n+1)` -/
def P9902486721576206543.Spec : Prop :=
  ∀ n, P9902486721576206543.a n = A239059 (n + 1)

end A239059

/-! ## A239059.P17959035529073282031

`A239056(n+1)+A239195(n+1)-A239057(n+1)`
-/

namespace A239059.P17959035529073282031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239056 (n + 1) + (A239195 (n + 1) - A239057 (n + 1))

end

end A239059.P17959035529073282031

namespace A239059

/-- `A239056(n+1)+A239195(n+1)-A239057(n+1)` -/
def P17959035529073282031.Spec : Prop :=
  ∀ n, P17959035529073282031.a n = A239059 (n + 1)

end A239059

/-! ## A239059.P7092619851323027100

`A239056(n+1)-(A240711(n+1)+A240707(n+1))`
-/

namespace A239059.P7092619851323027100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239056 (n + 1) - (A240711 (n + 1) + A240707 (n + 1))

end

end A239059.P7092619851323027100

namespace A239059

/-- `A239056(n+1)-(A240711(n+1)+A240707(n+1))` -/
def P7092619851323027100.Spec : Prop :=
  ∀ n, P7092619851323027100.a n = A239059 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P7092619851323027100.correct : P7092619851323027100.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A239059, Nat.add_sub_cancel, A239059.P7092619851323027100.a, A239059.P2679582569914028325.a, A239056, A239056.P4778160655351547124.a, A240707, A240707.P12663547905591977506.a, A240711, A240711.P14167126214581270273.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [2, 5, 11, 12, 3, 1, -2] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 13, 33, 52, 43, 27, 7] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 6, 16, 24, 18, 12, 3] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [4, 24, 60, 88, 64, 40, 8] [1, -2, 1, -2, 4, -2, 1, -2, 1] [1] [1, -2, 1, -2, 4, -2, 1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A239059

/-! ## A239059.P1435942731414021234

`∑[A004772(n+2)*A042968(n+2)-2]`
-/

namespace A239059.P1435942731414021234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004772 (n + 2) * A042968 (n + 2) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239059.P1435942731414021234

namespace A239059

/-- `∑[A004772(n+2)*A042968(n+2)-2]` -/
def P1435942731414021234.Spec : Prop :=
  ∀ n, P1435942731414021234.a n = A239059 (n + 1)

end A239059

/-! ## A239059.P2488596988437853253

`A038391(2*n+1)-2*(n+1)`
-/

namespace A239059.P2488596988437853253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038391 (2 * n + 1) - (2 * (n + 1) : ℤ)

end

end A239059.P2488596988437853253

namespace A239059

/-- `A038391(2*n+1)-2*(n+1)` -/
def P2488596988437853253.Spec : Prop :=
  ∀ n, P2488596988437853253.a n = A239059 (n + 1)

end A239059

/-! ## A239059.P13861426644124790120

`A239195(n+1)+A007980(2*n)`
-/

namespace A239059.P13861426644124790120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239195 (n + 1) + A007980 (2 * n)

end

end A239059.P13861426644124790120

namespace A239059

/-- `A239195(n+1)+A007980(2*n)` -/
def P13861426644124790120.Spec : Prop :=
  ∀ n, P13861426644124790120.a n = A239059 (n + 1)

end A239059

/-! ## A239059.P15491330702958318957

`∑[A054925(A008576(n+1))+2*n]`
-/

namespace A239059.P15491330702958318957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054925 (A008576 (n + 1)).toNat + (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239059.P15491330702958318957

namespace A239059

/-- `∑[A054925(A008576(n+1))+2*n]` -/
def P15491330702958318957.Spec : Prop :=
  ∀ n, P15491330702958318957.a n = A239059 (n + 1)

end A239059

/-! ## A239059.P18066935496112010368

`∑[A014616(A274616(A016813(n)))]`
-/

namespace A239059.P18066935496112010368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014616 (A274616 (A016813 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239059.P18066935496112010368

namespace A239059

/-- `∑[A014616(A274616(A016813(n)))]` -/
def P18066935496112010368.Spec : Prop :=
  ∀ n, P18066935496112010368.a n = A239059 (n + 1)

end A239059

/-! ## A239059.P2161423975115134740

`∑[A184674(A002264(A017137(n)))]`
-/

namespace A239059.P2161423975115134740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184674 (A002264 (A017137 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239059.P2161423975115134740

namespace A239059

/-- `∑[A184674(A002264(A017137(n)))]` -/
def P2161423975115134740.Spec : Prop :=
  ∀ n, P2161423975115134740.a n = A239059 (n + 1)

end A239059

/-!
# A239061: Number of integers x, 1 <= x <= n, such that x^x == 1 (mod n).

The programs for A239061, there is no canonical definition to state claims against.
-/

/-! ## A239061.P13509583103512434888

`gcd(A006390(n), A194883(A309469(n)))`
-/

namespace A239061.P13509583103512434888
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006390 n) (A194883 (A309469 n).toNat)

end

end A239061.P13509583103512434888

/-! ## A239061.P14563114444553580776

`A299905(n)+A001221(A286165(n+1))`
-/

namespace A239061.P14563114444553580776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299905 n + A001221 (A286165 (n + 1)).toNat

end

end A239061.P14563114444553580776

/-! ## A239061.P3157147616818720442

`A001221(A329767(n)+A284041(n+1))`
-/

namespace A239061.P3157147616818720442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A329767 n + A284041 (n + 1)).toNat

end

end A239061.P3157147616818720442

/-! ## A239061.P3566829539635271798

`gcd(A001222(A006748(n+7)), A151522(n+5))`
-/

namespace A239061.P3566829539635271798
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001222 (A006748 (n + 7)).toNat) (A151522 (n + 5))

end

end A239061.P3566829539635271798

/-! ## A239061.P4510013295763458236

`A001876(A265458(n+1)+A130248(3*n+1))`
-/

namespace A239061.P4510013295763458236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001876 (A265458 (n + 1) + A130248 (3 * n + 1)).toNat

end

end A239061.P4510013295763458236

/-!
# A239062: Number of integers x, 1 <= x <= n, such that x^x == 0 (mod n).

The programs for A239062, there is no canonical definition to state claims against.
-/

/-! ## A239062.P16999734564537659182

`A003557(n+1)-A335510(A267508(n+1))`
-/

namespace A239062.P16999734564537659182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1) - A335510 (A267508 (n + 1)).toNat

end

end A239062.P16999734564537659182

/-! ## A239062.P1764567895063272883

`A000005(gcd(A000740(n+1), A302254(n)))`
-/

namespace A239062.P1764567895063272883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Int.gcd (A000740 (n + 1)) (A302254 n))

end

end A239062.P1764567895063272883

/-! ## A239062.P4044118240562215495

`A003557(1+n)-A045698(A096076(n))`
-/

namespace A239062.P4044118240562215495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (1 + n) - A045698 (A096076 n).toNat

end

end A239062.P4044118240562215495

/-! ## A239062.P2113590423591051645

`(n+1)/∏{p}[n+1, #]-A000007(A077815(2*(n+1)))`
-/

namespace A239062.P2113590423591051645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) - (A000007 (A077815 (2 * (n + 1))).toNat : ℚ)

end

end A239062.P2113590423591051645

/-! ## A239062.P16259825309255031699

`(n+1)/∏{p}[n+1, #]-A000035(A357001(n+1))`
-/

namespace A239062.P16259825309255031699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) - (A000035 (A357001 (n + 1)).toNat : ℚ)

end

end A239062.P16259825309255031699

/-!
# A239063: Numbers k for which the equation x^x == 1 (mod k) has x=1 as its only solution such that 1 <= x <= k.

The programs for A239063, there is no canonical definition to state claims against.
-/

/-! ## A239063.P17568223788699276423

`eq[1, A239061(1+n)]+1`
-/

namespace A239063.P17568223788699276423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239061 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A239063.P17568223788699276423

/-! ## A239063.P8788920114962140421

`lt[n, A268466(1+n)]+1`
-/

namespace A239063.P8788920114962140421
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268466 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A239063.P8788920114962140421

/-! ## A239063.P4230876908775770215

`record[(n+1)%A268466(n+1)]`
-/

namespace A239063.P4230876908775770215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A268466 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239063.P4230876908775770215

/-! ## A239063.P13800529399890657318

`record[A000027(n+1)/A239061(n+1)]`
-/

namespace A239063.P13800529399890657318
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A239061 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239063.P13800529399890657318

/-! ## A239063.P12994553677598899440

`record[A234586(n+1)/A239061(n+1)]`
-/

namespace A239063.P12994553677598899440
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A234586 (n + 1) : ℚ) / (A239061 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239063.P12994553677598899440

/-! ## A239063.P18264285126765713198

`record[(A268466(n+1)-A000027(n+1))*A000027(n+1)]`
-/

namespace A239063.P18264285126765713198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A268466 (n + 1) - A000027 (n + 1)) * A000027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239063.P18264285126765713198

/-! ## A239063.P14028213865376625935

`A164020(eq[1, A239061(n+1)])`
-/

namespace A239063.P14028213865376625935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239061 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164020 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A239063.P14028213865376625935

/-!
# A239064: Positive integers whose square can be expressed as k*x^2+(k+1)*x+(k+2) with k and x positive integers.

The programs for A239064, there is no canonical definition to state claims against.
-/

/-! ## A239064.P14681426336855033941

`lt[A006530(A299261(n+4)), A000040(3*n+4)]`
-/

namespace A239064.P14681426336855033941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A299261 (n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (3 * n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239064.P14681426336855033941

/-! ## A239064.P6787169729518196527

`record[A007605(n+1)+A008683(A166133(n+1))]`
-/

namespace A239064.P6787169729518196527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007605 (n + 1) + A008683 (A166133 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239064.P6787169729518196527

/-! ## A239064.P15992834746381721488

`lt[A007887(A107812(2*n+1)), A062830(2*n+3)]`
-/

namespace A239064.P15992834746381721488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007887 (A107812 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062830 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239064.P15992834746381721488

/-! ## A239064.P12167391499579853035

`lt[A354947(A354945(3*n+5)), A322821(2*n+3)]`
-/

namespace A239064.P12167391499579853035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354947 (A354945 (3 * n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322821 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239064.P12167391499579853035

/-! ## A239064.P14946714484581312119

`A284773(A187829(n+1))+A020915(A003057(n+2))`
-/

namespace A239064.P14946714484581312119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284773 (A187829 (n + 1)).toNat + A020915 (A003057 (n + 2)).toNat

end

end A239064.P14946714484581312119

/-!
# A239065: a(n) = n^3*(n^4 + n^2 - 1).

The programs for A239065, the canonical program `A239065.P13883091583672137348` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239065 has offset 1).

The definition of A239065 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)^3*((n+1)^4+(n+1)²-1)` (program `A239065.P13883091583672137348`, by `A239065.P13883091583672137348.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A239065.P17510365641978947644

`(n+1)^7+(n+1)^5-(n+1)^3`
-/

namespace A239065.P17510365641978947644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 7 + (n + 1) ^ 5 : ℤ) - ((n + 1) ^ 3 : ℤ)

end

end A239065.P17510365641978947644

namespace A239065

/-- `(n+1)^7+(n+1)^5-(n+1)^3` -/
def P17510365641978947644.Spec : Prop :=
  ∀ n, P17510365641978947644.a n = A239065 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P17510365641978947644.correct : P17510365641978947644.Spec := by
  intro n
  simp only [A239065, Nat.add_sub_cancel, A239065.P17510365641978947644.a, A239065.P13883091583672137348.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A239065

/-! ## A239065.P13883091583672137348

`(n+1)^3*((n+1)^4+(n+1)²-1)`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239065

/-- `(n+1)^3*((n+1)^4+(n+1)²-1)` -/
def P13883091583672137348.Spec : Prop :=
  ∀ n, P13883091583672137348.a n = A239065 (n + 1)

theorem P13883091583672137348.correct : P13883091583672137348.Spec := by
  intro n
  simp only [A239065, Nat.add_sub_cancel]

end A239065

/-! ## A239065.P5945284884438317545

`Δ[C(2*∑[n]², 2)]`
-/

namespace A239065.P5945284884438317545
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A239065.P5945284884438317545

namespace A239065

/-- `Δ[C(2*∑[n]², 2)]` -/
def P5945284884438317545.Spec : Prop :=
  ∀ n, P5945284884438317545.a n = A239065 (n + 1)

end A239065

/-! ## A239065.P15633070093100570318

`Δ[A002593(∑[n])]`
-/

namespace A239065.P15633070093100570318
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002593 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239065.P15633070093100570318

namespace A239065

/-- `Δ[A002593(∑[n])]` -/
def P15633070093100570318.Spec : Prop :=
  ∀ n, P15633070093100570318.a n = A239065 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15633070093100570318.correct : P15633070093100570318.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239065] [A239065.P15633070093100570318.f2, A239065.P15633070093100570318.f1, A239065.P15633070093100570318.a, A239065.P13883091583672137348.a] [A002593, A002593.P4819444549959463403.a]

end A239065

/-! ## A239065.P7641445360296780164

`Δ[A227970(∑[2*n])]`
-/

namespace A239065.P7641445360296780164
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227970 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239065.P7641445360296780164

namespace A239065

/-- `Δ[A227970(∑[2*n])]` -/
def P7641445360296780164.Spec : Prop :=
  ∀ n, P7641445360296780164.a n = A239065 (n + 1)

end A239065

/-!
# A239066: Triangle read by rows: row n lists the smallest positive ideal multigrade of degree n, or 2n+2 zeros if none.

The programs for A239066, there is no canonical definition to state claims against.
-/

/-! ## A239066.P11881230931083873530

`∑{e}[2^A239067(n+1), #]`
-/

namespace A239066.P11881230931083873530
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A239067 (n + 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p

end

end A239066.P11881230931083873530

/-! ## A239066.P41006551206380750

`A382152(A239067(n+1))`
-/

namespace A239066.P41006551206380750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382152 (A239067 (n + 1)).toNat

end

end A239066.P41006551206380750

/-! ## A239066.P4813204032335725181

`A048766(A239067(n+1)^3)`
-/

namespace A239066.P4813204032335725181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A239067 (n + 1) ^ 3).toNat

end

end A239066.P4813204032335725181

/-! ## A239066.P13401888097292002636

`A134914(A239067(n+1)^3)`
-/

namespace A239066.P13401888097292002636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134914 (A239067 (n + 1) ^ 3).toNat

end

end A239066.P13401888097292002636

/-! ## A239066.P4988244517473469749

`A239067(n+1)%A324792(n)`
-/

namespace A239066.P4988244517473469749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A239067 (n + 1)) (A324792 n)

end

end A239066.P4988244517473469749

/-!
# A239071: Numbers k such that k+x+y is a triangular number (A000217), where x and y are the two triangular numbers nearest to k.

The programs for A239071, there is no canonical definition to state claims against.
-/

/-! ## A239071.P7632037649222103186

`eq[1, A193648(A274093(n)²+n+1)]`
-/

namespace A239071.P7632037649222103186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193648 (A274093 n ^ 2 + (n + 1 : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A239071.P7632037649222103186

/-!
# A239072: Maximum number of cells in an n X n square grid that can be painted such that no two orthogonally adjacent cells are painted and every unpainted cell can be reached from the edge of the grid by a series of orthogonal steps to unpainted cells.

The programs for A239072, there is no canonical definition to state claims against.
-/

/-! ## A239072.P6233355484082503619

`∑[∑[n²%3]]-char[comp[2^n-1]]`
-/

namespace A239072.P6233355484082503619
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 % 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

end

end A239072.P6233355484082503619

/-! ## A239072.P1597370978931143040

`floor((n+1)²/3)+1-abs(2-char[2^n-1])`
-/

namespace A239072.P1597370978931143040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1) ^ 2 : ℚ) / 3⌋ + 1 - |2 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)|

end

end A239072.P1597370978931143040

/-! ## A239072.P9598678435706555101

`floor((2*∑[∑[n]]-A025480(n))/(n+1))`
-/

namespace A239072.P9598678435706555101
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((2 * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) - A025480 n : ℚ) / (n + 1 : ℚ)⌋

end

end A239072.P9598678435706555101

/-! ## A239072.P1631115636922715388

`A002264((1+n)²-A043529(n))`
-/

namespace A239072.P1631115636922715388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (((1 + n) ^ 2 : ℤ) - A043529 n).toNat

end

end A239072.P1631115636922715388

/-! ## A239072.P11871283429692482090

`∑[n+1-A106487((n+1)²)]`
-/

namespace A239072.P11871283429692482090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A106487 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239072.P11871283429692482090

/-!
# A239073: Given a circle of radius R into which small circles of radius R/2^n are packed in a "hexagonal pattern" (see Comments), a(n) is the maximum number of small circles.

The programs for A239073, there is no canonical definition to state claims against.
-/

/-! ## A239073.P12545310627327954645

`A053417(2^n-1)^ceil(n/98)`
-/

namespace A239073.P12545310627327954645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053417 (2 ^ n - 1) : ℚ) ^ (⌈(n : ℚ) / 98⌉ : ℤ)

end

end A239073.P12545310627327954645

/-! ## A239073.P2752907400311106280

`record[gcd(A035327(n), A053417(n))]`
-/

namespace A239073.P2752907400311106280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A035327 n) (A053417 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A239073.P2752907400311106280

/-! ## A239073.P9838707571441550482

`A053417(2^n-1)+A000007(n)`
-/

namespace A239073.P9838707571441550482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053417 (2 ^ n - 1) + A000007 n

end

end A239073.P9838707571441550482

/-! ## A239073.P16840093001113128040

`A058348(n)+A053417(A000225(n))`
-/

namespace A239073.P16840093001113128040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058348 n + A053417 (A000225 n).toNat

end

end A239073.P16840093001113128040

/-! ## A239073.P14799833328233898887

`A097479(n)+A053417(A000225(n))`
-/

namespace A239073.P14799833328233898887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097479 n + A053417 (A000225 n).toNat

end

end A239073.P14799833328233898887

/-!
# A239074: Given a circle of radius R into which small circles of radius R/2^n are packed in a "hexagonal pattern" (see Comments), a(n) is the number of points at which a small circle is tangent to the big circle.

The programs for A239074, there is no canonical definition to state claims against.
-/

/-! ## A239074.P5857936010723141480

`∑{d}[A059990(n+1), A033716(#)]`
-/

namespace A239074.P5857936010723141480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059990 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A033716 d

end

end A239074.P5857936010723141480

/-! ## A239074.P7389938986955789719

`∑{d}[A059990(n+1), A005929(#)]`
-/

namespace A239074.P7389938986955789719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059990 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A005929 d

end

end A239074.P7389938986955789719

/-! ## A239074.P6328023950094339546

`2*A115069(∑[2^n])`
-/

namespace A239074.P6328023950094339546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A115069 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A239074.P6328023950094339546

/-! ## A239074.P7204453323293731055

`lcm(2, A115069(A126646(n)))`
-/

namespace A239074.P7204453323293731055
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A115069 (A126646 n).toNat)

end

end A239074.P7204453323293731055

/-! ## A239074.P12482604610698922096

`∑{d}[A126646(n), A005929(#)]`
-/

namespace A239074.P12482604610698922096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A005929 d

end

end A239074.P12482604610698922096

/-!
# A239075: Number of self-inverse permutations p on [n] with displacement of elements restricted by 3: |p(i)-i| <= 3.

The programs for A239075, the canonical program `A239075.P12671815302719254188` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239075 has offset 0).

The definition of A239075 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239075.P12671815302719254188

`ogf((1-x)/(1-2x-2x^4+x^7))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239075

/-- `ogf((1-x)/(1-2x-2x^4+x^7))` -/
def P12671815302719254188.Spec : Prop :=
  ∀ n, P12671815302719254188.a n = A239075 n

theorem P12671815302719254188.correct : P12671815302719254188.Spec := by
  intro n
  simp only [A239075]

end A239075

/-! ## A239075.P5154763382849916520

`A239076(n)-A238915(n)`
-/

namespace A239075.P5154763382849916520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239076 n - A238915 n

end

end A239075.P5154763382849916520

namespace A239075

/-- `A239076(n)-A238915(n)` -/
def P5154763382849916520.Spec : Prop :=
  ∀ n, P5154763382849916520.a n = A239075 n

/-- Found by the tactic `unfold_references`. -/
theorem P5154763382849916520.correct : P5154763382849916520.Spec := by
  intro n
  simp only [A239075, Nat.add_sub_cancel, A239075.P5154763382849916520.a, A239075.P12671815302719254188.a, A238915, A238915.P5170063272689601649.a, A239076, A239076.P9072438087685942760.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239075

/-! ## A239075.P10419590911628453291

`A238888(∑[n+4]+2)`
-/

namespace A239075.P10419590911628453291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238888 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A239075.P10419590911628453291

namespace A239075

/-- `A238888(∑[n+4]+2)` -/
def P10419590911628453291.Spec : Prop :=
  ∀ n, P10419590911628453291.a n = A239075 n

end A239075

/-! ## A239075.P5088632251020490087

`A105223(A150715(n))`
-/

namespace A239075.P5088632251020490087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105223 (A150715 n).toNat

end

end A239075.P5088632251020490087

namespace A239075

/-- `A105223(A150715(n))` -/
def P5088632251020490087.Spec : Prop :=
  ∀ n, P5088632251020490087.a n = A239075 n

end A239075

/-!
# A239076: Number of self-inverse permutations p on [n] with displacement of elements restricted by 4: |p(i)-i| <= 4.

The programs for A239076, the canonical program `A239076.P9072438087685942760` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239076 has offset 0).

The definition of A239076 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239076.P9072438087685942760

`ogf((1-x^2-x^3-x^5-x^6-x^8)/(1-x-2x^2-x^3-x^4-6x^5-9x^6-5x^7-4x^8+3x^9+x^10+2x^11+x^12+x^13+2x^14+x^15+x^16))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239076

/-- `ogf((1-x^2-x^3-x^5-x^6-x^8)/(1-x-2x^2-x^3-x^4-6x^5-9x^6-5x^7-4x^8+3x^9+x^10+2x^11+x^12+x^13+2x^14+x^15+x^16))` -/
def P9072438087685942760.Spec : Prop :=
  ∀ n, P9072438087685942760.a n = A239076 n

theorem P9072438087685942760.correct : P9072438087685942760.Spec := by
  intro n
  simp only [A239076]

end A239076

/-! ## A239076.P12497471154646837168

`A239075(n)+A238915(n)`
-/

namespace A239076.P12497471154646837168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239075 n + A238915 n

end

end A239076.P12497471154646837168

namespace A239076

/-- `A239075(n)+A238915(n)` -/
def P12497471154646837168.Spec : Prop :=
  ∀ n, P12497471154646837168.a n = A239076 n

/-- Found by the tactic `unfold_references`. -/
theorem P12497471154646837168.correct : P12497471154646837168.Spec := by
  intro n
  simp only [A239076, Nat.add_sub_cancel, A239076.P12497471154646837168.a, A239076.P9072438087685942760.a, A238915, A238915.P5170063272689601649.a, A239075, A239075.P12671815302719254188.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A239076

/-! ## A239076.P11283453199165512245

`A239077(n)-A238916(n)`
-/

namespace A239076.P11283453199165512245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239077 n - A238916 n

end

end A239076.P11283453199165512245

namespace A239076

/-- `A239077(n)-A238916(n)` -/
def P11283453199165512245.Spec : Prop :=
  ∀ n, P11283453199165512245.a n = A239076 n

end A239076

/-! ## A239076.P17772116427873149866

`A238888(A055998(n+3)-2)`
-/

namespace A239076.P17772116427873149866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238888 (A055998 (n + 3) - 2).toNat

end

end A239076.P17772116427873149866

namespace A239076

/-- `A238888(A055998(n+3)-2)` -/
def P17772116427873149866.Spec : Prop :=
  ∀ n, P17772116427873149866.a n = A239076 n

end A239076

/-!
# A239077: Number of self-inverse permutations p on [n] with displacement of elements restricted by 5: |p(i)-i| <= 5.

The programs for A239077, there is no canonical definition to state claims against.
-/

/-! ## A239077.P17632658616550218908

`A239076(n)+A238916(n)`
-/

namespace A239077.P17632658616550218908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239076 n + A238916 n

end

end A239077.P17632658616550218908

/-! ## A239077.P9324879826007083585

`A239078(n)-A238917(n)`
-/

namespace A239077.P9324879826007083585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239078 n - A238917 n

end

end A239077.P9324879826007083585

/-! ## A239077.P11132695368120685331

`A238888(eq[5, A025581(n)])`
-/

namespace A239077.P11132695368120685331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238888 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A239077.P11132695368120685331

/-! ## A239077.P9859724817645287291

`A293689(A149415(n))`
-/

namespace A239077.P9859724817645287291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293689 (A149415 n).toNat

end

end A239077.P9859724817645287291

/-!
# A239078: Number of self-inverse permutations p on [n] with displacement of elements restricted by 6: |p(i)-i| <= 6.

The programs for A239078, there is no canonical definition to state claims against.
-/

/-! ## A239078.P7838539516764159096

`A239077(n)+A238917(n)`
-/

namespace A239078.P7838539516764159096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239077 n + A238917 n

end

end A239078.P7838539516764159096

/-! ## A239078.P9608070888114317300

`A239079(n)-A238918(n)`
-/

namespace A239078.P9608070888114317300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239079 n - A238918 n

end

end A239078.P9608070888114317300

/-! ## A239078.P17148659639159825005

`A238917(n)+A238888(A055998(n+4)-3)`
-/

namespace A239078.P17148659639159825005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238917 n + A238888 (A055998 (n + 4) - 3).toNat

end

end A239078.P17148659639159825005

/-! ## A239078.P12393064635674541344

`A238888(eq[6, A025581(n)])`
-/

namespace A239078.P12393064635674541344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238888 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A239078.P12393064635674541344

/-!
# A239079: Number of self-inverse permutations p on [n] with displacement of elements restricted by 7: |p(i)-i| <= 7.

The programs for A239079, there is no canonical definition to state claims against.
-/

/-! ## A239079.P14849292490285637041

`A239078(n)+A238918(n)`
-/

namespace A239079.P14849292490285637041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239078 n + A238918 n

end

end A239079.P14849292490285637041

/-! ## A239079.P17083620153120565719

`A239080(n)-A238919(n)`
-/

namespace A239079.P17083620153120565719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239080 n - A238919 n

end

end A239079.P17083620153120565719

/-! ## A239079.P12640082829366014728

`A238888(eq[7, A193592(n)]-1)`
-/

namespace A239079.P12640082829366014728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238888 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n - 1)

end

end A239079.P12640082829366014728

/-! ## A239079.P106191283541758910

`A239078(n)+A076134(A076144(n+1)^A319401(n))`
-/

namespace A239079.P106191283541758910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239078 n + A076134 (SequenceMachineLib.roundAway ((A076144 (n + 1) : ℚ) ^ (A319401 n : ℤ))).toNat

end

end A239079.P106191283541758910

/-!
# A239080: Number of self-inverse permutations p on [n] with displacement of elements restricted by 8: |p(i)-i| <= 8.

The programs for A239080, there is no canonical definition to state claims against.
-/

/-! ## A239080.P14727498253577433828

`A239079(n)+A238919(n)`
-/

namespace A239080.P14727498253577433828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239079 n + A238919 n

end

end A239080.P14727498253577433828

/-! ## A239080.P12612072161906138309

`A239081(n)-A238920(n)`
-/

namespace A239080.P12612072161906138309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239081 n - A238920 n

end

end A239080.P12612072161906138309

/-! ## A239080.P6484790973954090537

`A238888(Δ[A101853(n+4)])`
-/

namespace A239080.P6484790973954090537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101853 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238888 (f1 (n + 1) - f1 n).toNat

end

end A239080.P6484790973954090537

/-!
# A239081: Number of self-inverse permutations p on [n] with displacement of elements restricted by 9: |p(i)-i| <= 9.

The programs for A239081, there is no canonical definition to state claims against.
-/

/-! ## A239081.P9826731968824026895

`A239080(n)+A238920(n)`
-/

namespace A239081.P9826731968824026895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239080 n + A238920 n

end

end A239081.P9826731968824026895

/-! ## A239081.P2629957639985876410

`A239082(n)-A238921(n)`
-/

namespace A239081.P2629957639985876410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239082 n - A238921 n

end

end A239081.P2629957639985876410

/-! ## A239081.P111971420039434208

`A238888(A034856(n+9)-8)`
-/

namespace A239081.P111971420039434208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238888 (A034856 (n + 9) - 8).toNat

end

end A239081.P111971420039434208

/-! ## A239081.P18065693706387380927

`A239082(n)+A001478(A238921(n)+1)+1`
-/

namespace A239081.P18065693706387380927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239082 n + A001478 (A238921 n + 1).toNat + 1

end

end A239081.P18065693706387380927

/-!
# A239082: Number of self-inverse permutations p on [n] with displacement of elements restricted by 10: |p(i)-i| <= 10.

The programs for A239082, there is no canonical definition to state claims against.
-/

/-! ## A239082.P14599796285933094814

`A239081(n)+A238921(n)`
-/

namespace A239082.P14599796285933094814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239081 n + A238921 n

end

end A239082.P14599796285933094814

/-!
# A239086: The sequence S = a(1), a(2), ... is defined by a(1)=1, if d,e,f are consecutive digits then we do not have d < e = f, and S is always extended with the smallest integer not yet present in S.

The programs for A239086, there is no canonical definition to state claims against.
-/

/-! ## A239086.P15638805471357702812

`round(ratio[A332550(n)]+n)`
-/

namespace A239086.P15638805471357702812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332550 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f1 (n + 1) : ℚ) / (f1 n : ℚ) + (n : ℚ))

end

end A239086.P15638805471357702812

/-! ## A239086.P2927100622265672105

`Δ[A107846(n)+∑[n]]`
-/

namespace A239086.P2927100622265672105
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239086.P2927100622265672105

/-! ## A239086.P8404394887991388560

`Δ[A398512(n)+∑[n]]`
-/

namespace A239086.P8404394887991388560
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398512 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239086.P8404394887991388560

/-! ## A239086.P5966303908428791491

`Δ[∑[n]-A178788(n)]`
-/

namespace A239086.P5966303908428791491
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A178788 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239086.P5966303908428791491

/-! ## A239086.P5009166044575887987

`Δ[∑[n]-A196368(n)]`
-/

namespace A239086.P5009166044575887987
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A196368 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239086.P5009166044575887987

/-! ## A239086.P16318451548353764032

`A353888(A130571(n+1))`
-/

namespace A239086.P16318451548353764032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353888 (A130571 (n + 1)).toNat

end

end A239086.P16318451548353764032

/-! ## A239086.P7261090899547992274

`Δ[A133263(n)-A011582(n²)]`
-/

namespace A239086.P7261090899547992274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133263 n - A011582 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239086.P7261090899547992274

/-! ## A239086.P3386019453233253541

`n+1+A178788(n)-A178788(n+1)`
-/

namespace A239086.P3386019453233253541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A178788 n - A178788 (n + 1)

end

end A239086.P3386019453233253541

/-! ## A239086.P7349528055070223931

`A239139(A353888(A353888(A130573(A353888(n+1)))))`
-/

namespace A239086.P7349528055070223931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239139 (A353888 (A353888 (A130573 (A353888 (n + 1)).toNat).toNat).toNat).toNat

end

end A239086.P7349528055070223931

/-! ## A239086.P5297636817787865825

`A130572(A239139(A353888(A239139(n+1))))`
-/

namespace A239086.P5297636817787865825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130572 (A239139 (A353888 (A239139 (n + 1)).toNat).toNat).toNat

end

end A239086.P5297636817787865825

/-!
# A239088: The sequence S = a(1), a(2), ... is defined by a(1)=1, if d,e,f are consecutive digits then we do not have d > e > f, and S is always extended with the smallest integer not yet present in S.

The programs for A239088, there is no canonical definition to state claims against.
-/

/-! ## A239088.P6680167992941301817

`Δ[A043568((A097601(n)/3)²)+∑[n]]`
-/

namespace A239088.P6680167992941301817
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043568 (SequenceMachineLib.roundAway (((A097601 n : ℚ) / 3) ^ 2)).toNat + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A239088.P6680167992941301817

/-! ## A239088.P2678806512320958442

`Δ[A043568(lcm(n+1, A097601(n)))]+n+1`
-/

namespace A239088.P2678806512320958442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043568 (Int.lcm (n + 1 : ℤ) (A097601 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n + 1 : ℤ)

end

end A239088.P2678806512320958442

/-! ## A239088.P1861705713578723017

`A008619(2*n)+Δ[A043568((A097601(n)/3)²)]`
-/

namespace A239088.P1861705713578723017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043568 (SequenceMachineLib.roundAway (((A097601 n : ℚ) / 3) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * n) + (f1 (n + 1) - f1 n)

end

end A239088.P1861705713578723017

/-! ## A239088.P4763723430105899498

`A238628(2*n+1)+Δ[A355222(n)]`
-/

namespace A239088.P4763723430105899498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238628 (2 * n + 1) + (f1 (n + 1) - f1 n)

end

end A239088.P4763723430105899498

/-!
# A239089: The sequence S = a(1), a(2), ... is defined by a(1)=1, if d,e,f are consecutive digits then we do not have d > e >= f, and S is always extended with the smallest integer not yet present in S.

The programs for A239089, there is no canonical definition to state claims against.
-/

/-! ## A239089.P5236145808876800837

`lt[xor(9, 11*floor(n/10)-n), A228710(2*n+1)]`
-/

namespace A239089.P5236145808876800837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (11 * ⌊(n : ℚ) / 10⌋ - (n : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228710 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A239089.P5236145808876800837

/-! ## A239089.P3406802929758709644

`eq[A337127(n+1), A398334(n)]`
-/

namespace A239089.P3406802929758709644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337127 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398334 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A239089.P3406802929758709644

/-! ## A239089.P15446599224468592979

`lt[A017887(n)*A191736(3*n+5), n+1]`
-/

namespace A239089.P15446599224468592979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017887 n * A191736 (3 * n + 5)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A239089.P15446599224468592979

/-!
# A239090: The sequence S = a(1), a(2), ... is defined by a(1)=1, if d,e,f are consecutive digits then we do not have d >= e < f, and S is always extended with the smallest integer not yet present in S.

The programs for A239090, there is no canonical definition to state claims against.
-/

/-! ## A239090.P10485657168878022837

`∩[A117057(n+1), A010785(n)]`
-/

namespace A239090.P10485657168878022837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117057 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010785 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239090.P10485657168878022837

/-! ## A239090.P3313840958601631877

`∩[A010785(n), A167620(n+1)]`
-/

namespace A239090.P3313840958601631877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010785 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167620 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239090.P3313840958601631877

/-! ## A239090.P16818767457693374124

`∩[A064222(n), A117057(n+1)]`
-/

namespace A239090.P16818767457693374124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064222 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239090.P16818767457693374124

/-! ## A239090.P486728361714520931

`∩[A079064(n), A117057(n+1)]`
-/

namespace A239090.P486728361714520931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079064 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239090.P486728361714520931

/-! ## A239090.P9573960978077706818

`∩[A167620(n+1), A064222(n)]`
-/

namespace A239090.P9573960978077706818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064222 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A239090.P9573960978077706818

/-!
# A239091: Prefix overlap of dictionary consisting of binary expansions of 0 through n.

The programs for A239091, the canonical program `A239091.P6341556871755184229` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239091 has offset 1).

The definition of A239091 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239091.P6341556871755184229

`A061168(n+1)-A011371(n+1)+A000523(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A239091

/-- `A061168(n+1)-A011371(n+1)+A000523(n+1)` -/
def P6341556871755184229.Spec : Prop :=
  ∀ n, P6341556871755184229.a n = A239091 (n + 1)

theorem P6341556871755184229.correct : P6341556871755184229.Spec := by
  intro n
  simp only [A239091, Nat.add_sub_cancel]

end A239091

/-! ## A239091.P6558305786378485351

`∑[A238845(n)]`
-/

namespace A239091.P6558305786378485351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238845 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239091.P6558305786378485351

namespace A239091

/-- `∑[A238845(n)]` -/
def P6558305786378485351.Spec : Prop :=
  ∀ n, P6558305786378485351.a n = A239091 (n + 1)

end A239091

/-! ## A239091.P16846023669261872032

`∑[∑{e}[Δ[A280995(n)], #]]`
-/

namespace A239091.P16846023669261872032
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280995 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239091.P16846023669261872032

namespace A239091

/-- `∑[∑{e}[Δ[A280995(n)], #]]` -/
def P16846023669261872032.Spec : Prop :=
  ∀ n, (P16846023669261872032.a n : ℤ) = A239091 (n + 1)

end A239091

/-! ## A239091.P17649084921413961516

`∑[val(A265026(n+1), 2)]`
-/

namespace A239091.P17649084921413961516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A265026 (n + 1)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239091.P17649084921413961516

namespace A239091

/-- `∑[val(A265026(n+1), 2)]` -/
def P17649084921413961516.Spec : Prop :=
  ∀ n, (P17649084921413961516.a n : ℤ) = A239091 (n + 1)

end A239091

/-! ## A239091.P3865896175659040074

`∑[A070939(floor(n/(xor(n, n+1)+1)))]-1`
-/

namespace A239091.P3865896175659040074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A239091.P3865896175659040074

namespace A239091

/-- `∑[A070939(floor(n/(xor(n, n+1)+1)))]-1` -/
def P3865896175659040074.Spec : Prop :=
  ∀ n, P3865896175659040074.a n = A239091 (n + 1)

end A239091

/-! ## A239091.P14739286666084934522

`A373709(n)+A000523(n+1)`
-/

namespace A239091.P14739286666084934522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373709 n + A000523 (n + 1)

end

end A239091.P14739286666084934522

namespace A239091

/-- `A373709(n)+A000523(n+1)` -/
def P14739286666084934522.Spec : Prop :=
  ∀ n, P14739286666084934522.a n = A239091 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14739286666084934522.correct : P14739286666084934522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A239091] [A239091.P14739286666084934522.a, A239091.P6341556871755184229.a] [A000523, A000523.P3314682526375882520.a, A011371, A011371.P12398255777927387864.a, A061168, A061168.P3968143495244259582.a, A373709, A373709.P5618252851889292635.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a]

end A239091

/-! ## A239091.P7348710110596923566

`A007814(n+1)+A373709(n)+A119387(n)`
-/

namespace A239091.P7348710110596923566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (n + 1) + (A373709 n + A119387 n)

end

end A239091.P7348710110596923566

namespace A239091

/-- `A007814(n+1)+A373709(n)+A119387(n)` -/
def P7348710110596923566.Spec : Prop :=
  ∀ n, P7348710110596923566.a n = A239091 (n + 1)

end A239091

/-! ## A239091.P11329121830832112850

`A061168(n+1)+A119387(n)-A011371(n)`
-/

namespace A239091.P11329121830832112850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061168 (n + 1) + (A119387 n - A011371 n)

end

end A239091.P11329121830832112850

namespace A239091

/-- `A061168(n+1)+A119387(n)-A011371(n)` -/
def P11329121830832112850.Spec : Prop :=
  ∀ n, P11329121830832112850.a n = A239091 (n + 1)

end A239091

/-! ## A239091.P2382668324453339894

`A061168(n+1)+A000523(n+1)-A011371(n+1)`
-/

namespace A239091.P2382668324453339894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061168 (n + 1) + A000523 (n + 1) - A011371 (n + 1)

end

end A239091.P2382668324453339894

namespace A239091

/-- `A061168(n+1)+A000523(n+1)-A011371(n+1)` -/
def P2382668324453339894.Spec : Prop :=
  ∀ n, P2382668324453339894.a n = A239091 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P2382668324453339894.correct : P2382668324453339894.Spec := by
  intro n
  simp only [A239091, Nat.add_sub_cancel, A239091.P2382668324453339894.a, A239091.P6341556871755184229.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A239091

/-! ## A239091.P4070694650971886191

`∑[val(Δ[A048702(n)], 2)]`
-/

namespace A239091.P4070694650971886191
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048702 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f2 (n + 1) - f2 n).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239091.P4070694650971886191

namespace A239091

/-- `∑[val(Δ[A048702(n)], 2)]` -/
def P4070694650971886191.Spec : Prop :=
  ∀ n, (P4070694650971886191.a n : ℤ) = A239091 (n + 1)

end A239091

/-! ## A239091.P8442577287467300963

`∑[val(Δ[A342036(n)], 2)]`
-/

namespace A239091.P8442577287467300963
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342036 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f2 (n + 1) - f2 n).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239091.P8442577287467300963

namespace A239091

/-- `∑[val(Δ[A342036(n)], 2)]` -/
def P8442577287467300963.Spec : Prop :=
  ∀ n, (P8442577287467300963.a n : ℤ) = A239091 (n + 1)

end A239091

/-! ## A239091.P2503677141840583890

`∑[A001222(A164126(Δ[n²]))]`
-/

namespace A239091.P2503677141840583890
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A164126 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239091.P2503677141840583890

namespace A239091

/-- `∑[A001222(A164126(Δ[n²]))]` -/
def P2503677141840583890.Spec : Prop :=
  ∀ n, P2503677141840583890.a n = A239091 (n + 1)

end A239091

/-! ## A239091.P12250525575277650764

`∑[A051904(Δ[A048702(n)])]`
-/

namespace A239091.P12250525575277650764
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048702 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239091.P12250525575277650764

namespace A239091

/-- `∑[A051904(Δ[A048702(n)])]` -/
def P12250525575277650764.Spec : Prop :=
  ∀ n, P12250525575277650764.a n = A239091 (n + 1)

end A239091

/-! ## A239091.P1754065493587746038

`∑[A007814(Δ[A048702(n)])]`
-/

namespace A239091.P1754065493587746038
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048702 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239091.P1754065493587746038

namespace A239091

/-- `∑[A007814(Δ[A048702(n)])]` -/
def P1754065493587746038.Spec : Prop :=
  ∀ n, P1754065493587746038.a n = A239091 (n + 1)

end A239091

/-!
# A239092: Prefix overlap of dictionary consisting of decimal expansions of 0 through n.

The programs for A239092, the canonical program `A239092.P18234882967802585146` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239092 has offset 1).

The definition of A239092 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A239092.P18234882967802585146

`∑[∑{digits}[n+1, (#%2)!]-1-val(n+1, 10)]`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239092

/-- `∑[∑{digits}[n+1, (#%2)!]-1-val(n+1, 10)]` -/
def P18234882967802585146.Spec : Prop :=
  ∀ n, P18234882967802585146.a n = A239092 (n + 1)

theorem P18234882967802585146.correct : P18234882967802585146.Spec := by
  intro n
  simp only [A239092, Nat.add_sub_cancel]

end A239092

/-! ## A239092.P11187744621155209685

`∑[A160093(n+1)-1]`
-/

namespace A239092.P11187744621155209685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160093 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P11187744621155209685

namespace A239092

/-- `∑[A160093(n+1)-1]` -/
def P11187744621155209685.Spec : Prop :=
  ∀ n, P11187744621155209685.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P14075599932854536854

`∑[A004216(n+1)-val(n+1, 10)]`
-/

namespace A239092.P14075599932854536854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (n + 1) - (SequenceMachineLib.valuation (n + 1) 10 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P14075599932854536854

namespace A239092

/-- `∑[A004216(n+1)-val(n+1, 10)]` -/
def P14075599932854536854.Spec : Prop :=
  ∀ n, P14075599932854536854.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P13038103560995931224

`∑[A055642(n+1)-(val(n+1, 10)+1)]`
-/

namespace A239092.P13038103560995931224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (n + 1) - (SequenceMachineLib.valuation (n + 1) 10 + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P13038103560995931224

namespace A239092

/-- `∑[A055642(n+1)-(val(n+1, 10)+1)]` -/
def P13038103560995931224.Spec : Prop :=
  ∀ n, P13038103560995931224.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P17574886929875540441

`A058183(n+1)-∑[val(n+1, 10)+1]`
-/

namespace A239092.P17574886929875540441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 10 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058183 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A239092.P17574886929875540441

namespace A239092

/-- `A058183(n+1)-∑[val(n+1, 10)+1]` -/
def P17574886929875540441.Spec : Prop :=
  ∀ n, P17574886929875540441.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P14862051772901928229

`∑[A004216((n+1)/10^val(n+1, 10))]`
-/

namespace A239092.P14862051772901928229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (10 ^ SequenceMachineLib.valuation (n + 1) 10 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P14862051772901928229

namespace A239092

/-- `∑[A004216((n+1)/10^val(n+1, 10))]` -/
def P14862051772901928229.Spec : Prop :=
  ∀ n, P14862051772901928229.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P4893332120054876026

`∑[A004216(A004086(n+1))]`
-/

namespace A239092.P4893332120054876026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (A004086 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P4893332120054876026

namespace A239092

/-- `∑[A004216(A004086(n+1))]` -/
def P4893332120054876026.Spec : Prop :=
  ∀ n, P4893332120054876026.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P15854309394670319337

`∑[A004216(A004151(n+1))]`
-/

namespace A239092.P15854309394670319337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (A004151 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P15854309394670319337

namespace A239092

/-- `∑[A004216(A004151(n+1))]` -/
def P15854309394670319337.Spec : Prop :=
  ∀ n, P15854309394670319337.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P1583756664997331881

`∑[A004216(A068636(n+1))]`
-/

namespace A239092.P1583756664997331881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (A068636 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P1583756664997331881

namespace A239092

/-- `∑[A004216(A068636(n+1))]` -/
def P1583756664997331881.Spec : Prop :=
  ∀ n, P1583756664997331881.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P12991398541296572973

`∑[A055642(A267193(n))-1]`
-/

namespace A239092.P12991398541296572973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A267193 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P12991398541296572973

namespace A239092

/-- `∑[A055642(A267193(n))-1]` -/
def P12991398541296572973.Spec : Prop :=
  ∀ n, P12991398541296572973.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P9105497910292187710

`∑[A055640(A087052(n)-n)]`
-/

namespace A239092.P9105497910292187710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055640 (A087052 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P9105497910292187710

namespace A239092

/-- `∑[A055640(A087052(n)-n)]` -/
def P9105497910292187710.Spec : Prop :=
  ∀ n, P9105497910292187710.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P4123737011680933999

`∑[floor(A305493(n)/A329562(n))]`
-/

namespace A239092.P4123737011680933999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A305493 n : ℚ) / (A329562 n : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P4123737011680933999

namespace A239092

/-- `∑[floor(A305493(n)/A329562(n))]` -/
def P4123737011680933999.Spec : Prop :=
  ∀ n, P4123737011680933999.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P1188128446119000169

`∑[A017653(n)%A160093(n+1)]`
-/

namespace A239092.P1188128446119000169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017653 n) (A160093 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P1188128446119000169

namespace A239092

/-- `∑[A017653(n)%A160093(n+1)]` -/
def P1188128446119000169.Spec : Prop :=
  ∀ n, P1188128446119000169.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P10816284456614480401

`∑[A128468(n)%A160093(n+1)]`
-/

namespace A239092.P10816284456614480401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A128468 n) (A160093 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P10816284456614480401

namespace A239092

/-- `∑[A128468(n)%A160093(n+1)]` -/
def P10816284456614480401.Spec : Prop :=
  ∀ n, P10816284456614480401.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P15380554699959890719

`A058183(n+1)-A065039(n+1)`
-/

namespace A239092.P15380554699959890719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058183 (n + 1) - A065039 (n + 1)

end

end A239092.P15380554699959890719

namespace A239092

/-- `A058183(n+1)-A065039(n+1)` -/
def P15380554699959890719.Spec : Prop :=
  ∀ n, P15380554699959890719.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P12633545869651729582

`∑[A004216(n+1)-A122840(n+1)]`
-/

namespace A239092.P12633545869651729582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (n + 1) - A122840 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P12633545869651729582

namespace A239092

/-- `∑[A004216(n+1)-A122840(n+1)]` -/
def P12633545869651729582.Spec : Prop :=
  ∀ n, P12633545869651729582.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P6696326093458031887

`∑[A001359(n+1)%A160093(n+1)]`
-/

namespace A239092.P6696326093458031887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001359 (n + 1)) (A160093 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P6696326093458031887

namespace A239092

/-- `∑[A001359(n+1)%A160093(n+1)]` -/
def P6696326093458031887.Spec : Prop :=
  ∀ n, P6696326093458031887.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P15778622735868310930

`∑[A045637(n+1)%A160093(n+1)]`
-/

namespace A239092.P15778622735868310930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A045637 (n + 1)) (A160093 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P15778622735868310930

namespace A239092

/-- `∑[A045637(n+1)%A160093(n+1)]` -/
def P15778622735868310930.Spec : Prop :=
  ∀ n, P15778622735868310930.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P10227357238919232114

`∑[A139928(n+1)%A160093(n+1)]`
-/

namespace A239092.P10227357238919232114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A139928 (n + 1)) (A160093 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P10227357238919232114

namespace A239092

/-- `∑[A139928(n+1)%A160093(n+1)]` -/
def P10227357238919232114.Spec : Prop :=
  ∀ n, P10227357238919232114.a n = A239092 (n + 1)

end A239092

/-! ## A239092.P8258362299180255448

`∑[A001222(A138902((n+1)/10^val(n+1, 10)))]`
-/

namespace A239092.P8258362299180255448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A138902 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (10 ^ SequenceMachineLib.valuation (n + 1) 10 : ℚ))).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239092.P8258362299180255448

namespace A239092

/-- `∑[A001222(A138902((n+1)/10^val(n+1, 10)))]` -/
def P8258362299180255448.Spec : Prop :=
  ∀ n, P8258362299180255448.a n = A239092 (n + 1)

end A239092

/-!
# A239094: a(n) = (5*n^9 - 30*n^7 + 63*n^5 - 50*n^3 + 12*n)/360.

The programs for A239094, the canonical program `A239094.P12982977801086125285` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239094 has offset 0).

The definition of A239094 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A239094.anchor (n : ℕ) : (A239094 n : ℚ) = ((5 * n ^ 9 : ℤ) - (30 * n ^ 7 : ℤ) + (63 * n ^ 5 : ℤ) - (50 * n ^ 3 : ℤ) + (12 * n : ℤ) : ℚ) / 360` in `Proof.A239.A239094`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A239094.P12982977801086125285

`(5*n^9-30*n^7+63*n^5-50*n^3+12*n)/360`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239094

/-- `(5*n^9-30*n^7+63*n^5-50*n^3+12*n)/360` -/
def P12982977801086125285.Spec : Prop :=
  ∀ n, P12982977801086125285.a n = (A239094 n : ℚ)

end A239094

/-! ## A239094.P8996119644680232202

`∑[(n-1)^7+a(n-1)]` with `a(0)=0`
-/

namespace A239094.P8996119644680232202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  ((n : ℤ) - 1) ^ 7 + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239094.P8996119644680232202

namespace A239094

/-- `∑[(n-1)^7+a(n-1)]` -/
def P8996119644680232202.Spec : Prop :=
  ∀ n, P8996119644680232202.a n = A239094 n

end A239094

/-! ## A239094.P11962903219485912983

`∑[∑[(A028310(n)-1)^7]]`
-/

namespace A239094.P11962903219485912983
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A028310 n - 1) ^ 7

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239094.P11962903219485912983

namespace A239094

/-- `∑[∑[(A028310(n)-1)^7]]` -/
def P11962903219485912983.Spec : Prop :=
  ∀ n, P11962903219485912983.a n = A239094 n

end A239094

/-! ## A239094.P12608857997839553966

`A000541(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A239094.P12608857997839553966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A000541 (n - 1) + a (n - 1)

end

end A239094.P12608857997839553966

namespace A239094

/-- `A000541(n-1)+a(n-1)` -/
def P12608857997839553966.Spec : Prop :=
  ∀ n, P12608857997839553966.a n = A239094 n

end A239094

/-! ## A239094.P17484085975034911543

`∑[A000541(A057428(n)+n)]`
-/

namespace A239094.P17484085975034911543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000541 (A057428 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239094.P17484085975034911543

namespace A239094

/-- `∑[A000541(A057428(n)+n)]` -/
def P17484085975034911543.Spec : Prop :=
  ∀ n, P17484085975034911543.a n = A239094 n

end A239094

/-! ## A239094.P13712911411052123952

`∑[A000541(n)]-A000541(n)`
-/

namespace A239094.P13712911411052123952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000541 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000541 n

end

end A239094.P13712911411052123952

namespace A239094

/-- `∑[A000541(n)]-A000541(n)` -/
def P13712911411052123952.Spec : Prop :=
  ∀ n, P13712911411052123952.a n = A239094 n

end A239094

/-! ## A239094.P13732541090670216054

`n*A000541(n)-A000542(n)`
-/

namespace A239094.P13732541090670216054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000541 n - A000542 n

end

end A239094.P13732541090670216054

namespace A239094

/-- `n*A000541(n)-A000542(n)` -/
def P13732541090670216054.Spec : Prop :=
  ∀ n, P13732541090670216054.a n = A239094 n

end A239094

/-! ## A239094.P2514335229585962306

`A250212(n+1)-∑[A036085(n)]`
-/

namespace A239094.P2514335229585962306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036085 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250212 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239094.P2514335229585962306

namespace A239094

/-- `A250212(n+1)-∑[A036085(n)]` -/
def P2514335229585962306.Spec : Prop :=
  ∀ n, P2514335229585962306.a n = A239094 n

end A239094

/-! ## A239094.P601004120541903230

`A250212(n+1)-(A000541(n+1)+A000541(n))`
-/

namespace A239094.P601004120541903230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250212 (n + 1) - (A000541 (n + 1) + A000541 n)

end

end A239094.P601004120541903230

namespace A239094

/-- `A250212(n+1)-(A000541(n+1)+A000541(n))` -/
def P601004120541903230.Spec : Prop :=
  ∀ n, P601004120541903230.a n = A239094 n

end A239094

/-! ## A239094.P17677959928301268405

`∑[∑[A003056(A161680(n))^7]]`
-/

namespace A239094.P17677959928301268405
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A161680 n).toNat ^ 7

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A239094.P17677959928301268405

namespace A239094

/-- `∑[∑[A003056(A161680(n))^7]]` -/
def P17677959928301268405.Spec : Prop :=
  ∀ n, P17677959928301268405.a n = A239094 n

end A239094

/-!
# A239095: a(n) = (n^7 - 21*n^3 + 20*n)/210.

The programs for A239095, the canonical program `A239095.P5018079448449239445` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239095 has offset 0).

The definition of A239095 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A239095.anchor (n : ℕ) : (A239095 n : ℚ) = ((n ^ 7 : ℤ) - (21 * n ^ 3 : ℤ) + (20 * n : ℤ) : ℚ) / 210` in `Proof.A239.A239095`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A239095.P5018079448449239445

`(n^7-21*n^3+20*n)/210`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239095

/-- `(n^7-21*n^3+20*n)/210` -/
def P5018079448449239445.Spec : Prop :=
  ∀ n, P5018079448449239445.a n = (A239095 n : ℚ)

end A239095

/-! ## A239095.P7624364124588693904

`ogf((8x^3+8x^4+8x^5)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`
-/

namespace A239095.P7624364124588693904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 8, 8, 8] [1, -8, 28, -56, 70, -56, 28, -8, 1] n

end

end A239095.P7624364124588693904

namespace A239095

/-- `ogf((8x^3+8x^4+8x^5)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P7624364124588693904.Spec : Prop :=
  ∀ n, P7624364124588693904.a n = A239095 n

end A239095

/-!
# A239096: a(n) = (n^9 + 21*n^5 - 190*n^3 + 168*n)/1260.

The programs for A239096, the canonical program `A239096.P13000355346016357931` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239096 has offset 0).

The definition of A239096 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A239096.P13000355346016357931

`ogf((16x^3+56x^4+144x^5+56x^6+16x^7)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239096

/-- `ogf((16x^3+56x^4+144x^5+56x^6+16x^7)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P13000355346016357931.Spec : Prop :=
  ∀ n, P13000355346016357931.a n = A239096 n

theorem P13000355346016357931.correct : P13000355346016357931.Spec := by
  intro n
  simp only [A239096]

end A239096

/-! ## A239096.P4210947597277073647

`((8*n+4)*(n+1)²)%A333431(comp[∑[n]])`
-/

namespace A239096.P4210947597277073647
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((8 * n + 4) * (n + 1) ^ 2 : ℤ) (A333431 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n))

end

end A239096.P4210947597277073647

namespace A239096

/-- `((8*n+4)*(n+1)²)%A333431(comp[∑[n]])` -/
def P4210947597277073647.Spec : Prop :=
  ∀ n, P4210947597277073647.a n = A239096 n

end A239096

/-!
# A239098: Triangle read by rows: T(0,0)=1; T(m,0)=0; otherwise T(m,n) = (m-1)*T(m-1,n)+(m-1+n)*T(m-1,n-1).

The programs for A239098, the canonical program `A239098.P12753148256996291465` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A239098 has offset 0).

The definition of A239098 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)-1)*T(n-1,k)+(row(n)-1+col(n))*T(n-1,k-1)` (program `A239098.P12753148256996291465`, by `A239098.P12753148256996291465.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A239098.P12753148256996291465

`(row(n)-1)*T(n-1,k)+(row(n)-1+col(n))*T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A239098

/-- `(row(n)-1)*T(n-1,k)+(row(n)-1+col(n))*T(n-1,k-1)` -/
def P12753148256996291465.Spec : Prop :=
  ∀ n, P12753148256996291465.a n = A239098 n

theorem P12753148256996291465.correct : P12753148256996291465.Spec := by
  intro n
  simp only [A239098]

end A239098

/-! ## A239098.P1606360712988283473

`col(n)*T(n-1,k-1)+(T(n-1,k-1)+T(n-1,k))*(row(n)-1)` with `a(0)=1`
-/

namespace A239098.P1606360712988283473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) * SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) * ((SequenceMachineLib.triRow n : ℤ) - 1)

end

end A239098.P1606360712988283473

namespace A239098

/-- `col(n)*T(n-1,k-1)+(T(n-1,k-1)+T(n-1,k))*(row(n)-1)` -/
def P1606360712988283473.Spec : Prop :=
  ∀ n, P1606360712988283473.a n = A239098 n

end A239098

/-! ## A239098.P16884533914259363968

`A269939(n)*A327722(A329070(n))`
-/

namespace A239098.P16884533914259363968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269939 n * A327722 (A329070 n).toNat

end

end A239098.P16884533914259363968

namespace A239098

/-- `A269939(n)*A327722(A329070(n))` -/
def P16884533914259363968.Spec : Prop :=
  ∀ n, P16884533914259363968.a n = A239098 n

end A239098

/-! ## A239098.P3460474153072106679

`(A132393(n)-A267142(A093794(n+1)))*A195892(n+1)`
-/

namespace A239098.P3460474153072106679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A132393 n - A267142 (A093794 (n + 1)).toNat) * A195892 (n + 1)

end

end A239098.P3460474153072106679

namespace A239098

/-- `(A132393(n)-A267142(A093794(n+1)))*A195892(n+1)` -/
def P3460474153072106679.Spec : Prop :=
  ∀ n, P3460474153072106679.a n = A239098 n

end A239098

