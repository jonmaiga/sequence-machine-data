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
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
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
import Seq.Opaque.C011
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A249800: a(n) is the smallest prime q such that n(q+1)+1 is prime, that is, the smallest prime q such that n = (p-1)/(q+1) with p prime; or a(n) = -1 if no such q exists.

The programs for A249800, there is no canonical definition to state claims against.
-/

/-! ## A249800.P14730682218160477024

`(A249801(n+1)-(n+2))/(n+1)`
-/

namespace A249800.P14730682218160477024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249801 (n + 1) - (n + 2 : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A249800.P14730682218160477024

/-! ## A249800.P17569818280364382474

`A233583((A249801(n+1)-1)/(n+1))`
-/

namespace A249800.P17569818280364382474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (SequenceMachineLib.roundAway ((A249801 (n + 1) - 1 : ℚ) / (n + 1 : ℚ))).toNat

end

end A249800.P17569818280364382474

/-! ## A249800.P1163093433971245387

`floor(A049820(A249801(1+n))/(n+1))`
-/

namespace A249800.P1163093433971245387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A049820 (A249801 (1 + n)).toNat : ℚ) / (n + 1 : ℚ)⌋

end

end A249800.P1163093433971245387

/-! ## A249800.P4824275780491741308

`A007913((n+1)*(A249801(n+1)-(n+1))-(n+1))`
-/

namespace A249800.P4824275780491741308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 ((n + 1 : ℤ) * (A249801 (n + 1) - (n + 1 : ℤ)) - (n + 1 : ℤ)).toNat

end

end A249800.P4824275780491741308

/-! ## A249800.P1585660267908879401

`A112047(A079267(n+3)*A112047(n+5))`
-/

namespace A249800.P1585660267908879401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112047 (A079267 (n + 3) * A112047 (n + 5)).toNat

end

end A249800.P1585660267908879401

/-!
# A249801: Take smallest prime q such that n*(q+1)+1 is prime (A249800), that is, the smallest prime q so that n = (p-1)/(q+1) with p prime; sequence gives values of p; or -1 if A249800(n) = -1.

The programs for A249801, there is no canonical definition to state claims against.
-/

/-! ## A249801.P3604772503911099936

`(n+1)*(A249800(n+1)+1)+1`
-/

namespace A249801.P3604772503911099936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A249800 (n + 1) + 1) + 1

end

end A249801.P3604772503911099936

/-! ## A249801.P3319220390123911337

`(1+n)*A000203(A249800(n+1))+1`
-/

namespace A249801.P3319220390123911337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A000203 (A249800 (n + 1)).toNat + 1

end

end A249801.P3319220390123911337

/-! ## A249801.P10298598260216970961

`A034694((n+1)*(A249800(n+1)+1))`
-/

namespace A249801.P10298598260216970961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034694 ((n + 1 : ℤ) * (A249800 (n + 1) + 1)).toNat

end

end A249801.P10298598260216970961

/-! ## A249801.P9386713267593547294

`A064632((n+1)*(A249800(n+1)+1))`
-/

namespace A249801.P9386713267593547294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064632 ((n + 1 : ℤ) * (A249800 (n + 1) + 1)).toNat

end

end A249801.P9386713267593547294

/-! ## A249801.P15273455681798672942

`A165998((A249800(n+1)+1)*(n+1))`
-/

namespace A249801.P15273455681798672942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165998 ((A249800 (n + 1) + 1) * (n + 1 : ℤ)).toNat

end

end A249801.P15273455681798672942

/-!
# A249802: a(n) is the smallest prime q such that n(q-1)-1 is prime, that is, the smallest prime q so that n = (p+1)/(q-1) with p prime; or a(n) = -1 if no such q exists.

The programs for A249802, there is no canonical definition to state claims against.
-/

/-! ## A249802.P4971199592758424247

`floor(A249803(n+1)/(n+1))+2`
-/

namespace A249802.P4971199592758424247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A249803 (n + 1) : ℚ) / (n + 1 : ℚ)⌋ + 2

end

end A249802.P4971199592758424247

/-! ## A249802.P14935302951664613072

`ceil(A088580(A249803(n+1))/(n+1))`
-/

namespace A249802.P14935302951664613072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A088580 (A249803 (n + 1)).toNat : ℚ) / (n + 1 : ℚ)⌉

end

end A249802.P14935302951664613072

/-! ## A249802.P15711764816010777080

`A004768(A249803(1+n))%A004771(n)`
-/

namespace A249802.P15711764816010777080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004768 (A249803 (1 + n)).toNat) (A004771 n)

end

end A249802.P15711764816010777080

/-! ## A249802.P6819696114287334809

`A065854(3^A040081(n+1))`
-/

namespace A249802.P6819696114287334809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065854 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A040081 (n + 1) : ℤ))).toNat

end

end A249802.P6819696114287334809

/-! ## A249802.P4362867395105362192

`A283273(17^A040081(n+1))`
-/

namespace A249802.P4362867395105362192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283273 (SequenceMachineLib.roundAway ((17 : ℚ) ^ (A040081 (n + 1) : ℤ))).toNat

end

end A249802.P4362867395105362192

/-!
# A249803: Take smallest prime q such that n(q-1)-1 is prime (A249802), that is, the smallest prime q so that n = (p+1)/(q-1) with p prime; sequence gives values of p; or -1 if A249802(n) = -1.

The programs for A249803, there is no canonical definition to state claims against.
-/

/-! ## A249803.P9604078670758993218

`(n+1)*A249802(n+1)-(n+2)`
-/

namespace A249803.P9604078670758993218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A249802 (n + 1) - (n + 2 : ℤ)

end

end A249803.P9604078670758993218

/-! ## A249803.P1461361024022675171

`(1+n)*A049820(A249802(1+n))+n`
-/

namespace A249803.P1461361024022675171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A049820 (A249802 (1 + n)).toNat + (n : ℤ)

end

end A249803.P1461361024022675171

/-! ## A249803.P11086926433517260764

`A038700(lcm(A003589(n), A187829(n+1)))`
-/

namespace A249803.P11086926433517260764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038700 (Int.lcm (A003589 n) (A187829 (n + 1)))

end

end A249803.P11086926433517260764

/-! ## A249803.P9841206732051455603

`A038700(lcm(A003589(n), A077168(n)))`
-/

namespace A249803.P9841206732051455603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038700 (Int.lcm (A003589 n) (A077168 n))

end

end A249803.P9841206732051455603

/-! ## A249803.P9226618008315738713

`A038699(lcm(n+1, A293724(n)))`
-/

namespace A249803.P9226618008315738713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038699 (Int.lcm (n + 1 : ℤ) (A293724 n))

end

end A249803.P9226618008315738713

/-!
# A249806: Smallest odd number k>1 such that k*2^prime(n)-1 is also prime.

The programs for A249806, there is no canonical definition to state claims against.
-/

/-! ## A249806.P1848808519015479695

`A247202(p?[comp[n²]])`
-/

namespace A249806.P1848808519015479695
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247202 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A249806.P1848808519015479695

/-!
# A249807: a(0) = 1; afterwards a(n) is the smallest positive square that added to all previous terms produces a prime.

The programs for A249807, there is no canonical definition to state claims against.
-/

/-! ## A249807.P14459626886526187989

`A179478(floor(n-atan(n)))²`
-/

namespace A249807.P14459626886526187989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179478 ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat ^ 2

end

end A249807.P14459626886526187989

/-! ## A249807.P15385209397190411526

`A179478(A289207(n))²`
-/

namespace A249807.P15385209397190411526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179478 (A289207 n).toNat ^ 2

end

end A249807.P15385209397190411526

/-! ## A249807.P4562577978339714173

`A292154(A326512(n))`
-/

namespace A249807.P4562577978339714173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292154 (A326512 n).toNat

end

end A249807.P4562577978339714173

/-! ## A249807.P3918913401796281632

`A365837(A377117(n+1))`
-/

namespace A249807.P3918913401796281632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365837 (A377117 (n + 1)).toNat

end

end A249807.P3918913401796281632

/-!
# A249808: Triangular table read by rows, a lower right triangular region of square array A(n,k) is the number of times prime p_k has occurred as the smallest prime factor of numbers 1..n.

The programs for A249808, there is no canonical definition to state claims against.
-/

/-! ## A249808.P2942775522717103187

`A357705(A096164(n+1))`
-/

namespace A249808.P2942775522717103187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357705 (A096164 (n + 1)).toNat

end

end A249808.P2942775522717103187

/-! ## A249808.P17409885295790707380

`A275947(A049029(n+1))`
-/

namespace A249808.P17409885295790707380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275947 (A049029 (n + 1)).toNat

end

end A249808.P17409885295790707380

/-! ## A249808.P14850308338148477855

`A326787(A375835(n+1))`
-/

namespace A249808.P14850308338148477855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326787 (A375835 (n + 1)).toNat

end

end A249808.P14850308338148477855

/-! ## A249808.P16452146390458127755

`A353846(A372329(n+1))`
-/

namespace A249808.P16452146390458127755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353846 (A372329 (n + 1)).toNat

end

end A249808.P16452146390458127755

/-!
# A249809: Irregular table read by rows: T(n, k) is the number of times prime p_k has occurred as the smallest prime factor of numbers 1 .. n. (T(1,1) = 0, and for each n > 1, k = 1 .. A000720(n)).

The programs for A249809, there is no canonical definition to state claims against.
-/

/-! ## A249809.P9511721405751274811

`A249808(C(A249728(n+1), 2)+A249727(n+1))`
-/

namespace A249809.P9511721405751274811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249808 ((Nat.choose (A249728 (n + 1)).toNat 2 : ℤ) + A249727 (n + 1)).toNat

end

end A249809.P9511721405751274811

/-! ## A249809.P17853019115334132153

`ceil(A000194(n)/A331852(A128099(n)))`
-/

namespace A249809.P17853019115334132153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000194 n : ℚ) / (A331852 (A128099 n).toNat : ℚ)⌉

end

end A249809.P17853019115334132153

/-! ## A249809.P1235609416844857260

`A394052(n+1)%A078845(n)`
-/

namespace A249809.P1235609416844857260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A394052 (n + 1)) (A078845 n)

end

end A249809.P1235609416844857260

/-! ## A249809.P4958884721067745681

`floor(sqrt(n))^A271102(A136394(n))`
-/

namespace A249809.P4958884721067745681
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.sqrt n : ℚ) ^ (A271102 (A136394 n).toNat : ℤ)

end

end A249809.P4958884721067745681

/-! ## A249809.P12413148712443203144

`gcd(n, A185236(n+4)-A014420(n))`
-/

namespace A249809.P12413148712443203144
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A185236 (n + 4) - A014420 n)

end

end A249809.P12413148712443203144

/-!
# A249810: a(1) = 0, a(n) = A078898(A003961(n)).

The programs for A249810, there is no canonical definition to state claims against.
-/

/-! ## A249810.P1953113067865986248

`A078898(A003961(n+1)-floor(acot(n)))`
-/

namespace A249810.P1953113067865986248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A003961 (n + 1) - ⌊SequenceMachineLib.acot (n : ℝ)⌋).toNat

end

end A249810.P1953113067865986248

/-! ## A249810.P1909967291823578808

`A078898(A003961(n+1))%A000118(n)`
-/

namespace A249810.P1909967291823578808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A078898 (A003961 (n + 1)).toNat) (A000118 n)

end

end A249810.P1909967291823578808

/-! ## A249810.P9100465600745795127

`A246277(n+1)-A280492(A003961(n+1))`
-/

namespace A249810.P9100465600745795127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246277 (n + 1) - A280492 (A003961 (n + 1)).toNat

end

end A249810.P9100465600745795127

/-! ## A249810.P2734823291067585260

`A055396(A030101(n)+1)*A078898(A003961(n+1))`
-/

namespace A249810.P2734823291067585260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A030101 n + 1).toNat * A078898 (A003961 (n + 1)).toNat

end

end A249810.P2734823291067585260

/-! ## A249810.P3268186333611714280

`A249820(n+1)+A246277(A249818(n+1))`
-/

namespace A249810.P3268186333611714280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249820 (n + 1) + A246277 (A249818 (n + 1)).toNat

end

end A249810.P3268186333611714280

/-! ## A249810.P13761853556251044571

`A246277(A249818(A266646(n+1)))`
-/

namespace A249810.P13761853556251044571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246277 (A249818 (A266646 (n + 1)).toNat).toNat

end

end A249810.P13761853556251044571

/-! ## A249810.P13963201093232393333

`A246277(A249818(A003961(n+1)))`
-/

namespace A249810.P13963201093232393333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246277 (A249818 (A003961 (n + 1)).toNat).toNat

end

end A249810.P13963201093232393333

/-!
# A249811: Permutation of natural numbers: a(n) = A249741(A001511(n), A003602(n)).

The programs for A249811, there is no canonical definition to state claims against.
-/

/-! ## A249811.P16224836007810061708

`A249741(A249725(n+1))`
-/

namespace A249811.P16224836007810061708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249741 (A249725 (n + 1)).toNat

end

end A249811.P16224836007810061708

/-! ## A249811.P18398962963584004655

`A249815(A246676(n+1))`
-/

namespace A249811.P18398962963584004655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249815 (A246676 (n + 1)).toNat

end

end A249811.P18398962963584004655

/-! ## A249811.P640455225170665087

`A114881(A209268(n+1))`
-/

namespace A249811.P640455225170665087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114881 (A209268 (n + 1)).toNat

end

end A249811.P640455225170665087

/-! ## A249811.P16517380216759030358

`A207801(n+2)-1`
-/

namespace A249811.P16517380216759030358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207801 (n + 2) - 1

end

end A249811.P16517380216759030358

/-! ## A249811.P504467005973905672

`∑[-Δ[-A207801(n+1)]]`
-/

namespace A249811.P504467005973905672
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A207801 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249811.P504467005973905672

/-! ## A249811.P1348824441431379324

`∑{d}[A207801(n+2), A000010(#)%#]`
-/

namespace A249811.P1348824441431379324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207801 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Int.tmod (A000010 d) (d : ℤ)

end

end A249811.P1348824441431379324

/-! ## A249811.P12126608362971247650

`∑[Δ[A207801(n+1)]%A264961(n+1)]`
-/

namespace A249811.P12126608362971247650
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207801 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A264961 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249811.P12126608362971247650

/-! ## A249811.P2436286421320549392

`A023443(A207801(n+2))`
-/

namespace A249811.P2436286421320549392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A207801 (n + 2)).toNat

end

end A249811.P2436286421320549392

/-! ## A249811.P17954362605660689619

`A065190(A207801(A065190(n+1)))`
-/

namespace A249811.P17954362605660689619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (A207801 (A065190 (n + 1)).toNat).toNat

end

end A249811.P17954362605660689619

/-! ## A249811.P16496623375277294604

`fo[A249812(n+1)-1]+1`
-/

namespace A249811.P16496623375277294604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249812 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249811.P16496623375277294604

/-!
# A249812: Permutation of natural numbers: a(n) = A000079(A055396(n+1)-1) * ((2*A078898(n+1))-1).

The programs for A249812, there is no canonical definition to state claims against.
-/

/-! ## A249812.P14933469865790616040

`A000079(A055396(n+2)-1)*(2*A078898(n+2)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A249812.P14933469865790616040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A055396 (n + 2) - 1).toNat * (2 * A078898 (n + 2) - 1)

end

end A249812.P14933469865790616040

/-! ## A249812.P17678016987686671498

`A135764(A249742(n+1))`
-/

namespace A249812.P17678016987686671498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135764 (A249742 (n + 1)).toNat

end

end A249812.P17678016987686671498

/-! ## A249812.P4589879559358287209

`A054582(A250252(n+1)-1)`
-/

namespace A249812.P4589879559358287209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054582 (A250252 (n + 1) - 1).toNat

end

end A249812.P4589879559358287209

/-! ## A249812.P12410530892570271502

`A246675(A249816(n+1))`
-/

namespace A249812.P12410530892570271502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246675 (A249816 (n + 1)).toNat

end

end A249812.P12410530892570271502

/-! ## A249812.P1070820745753716154

`fo[A207801(n+1)-2]`
-/

namespace A249812.P1070820745753716154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207801 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A249812.P1070820745753716154

/-!
# A249813: Permutation of natural numbers: a(1) = 1, a(n) = A000079(A055396(n+1)-1) * ((2 * a(A078898(n+1))) - 1).

The programs for A249813, there is no canonical definition to state claims against.
-/

/-! ## A249813.P11000864156693775912

`A000079(A055396(n+2)-1)*(2*a(A078898(n+2)-1)-1)` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A249813.P11000864156693775912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000079 (A055396 (n + 2) - 1).toNat * (2 * a (A078898 (n + 2) - 1).toNat - 1)

end

end A249813.P11000864156693775912

/-! ## A249813.P15514057075731692288

`A246683(A250243(n+1))`
-/

namespace A249813.P15514057075731692288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246683 (A250243 (n + 1)).toNat

end

end A249813.P15514057075731692288

/-! ## A249813.P6298801763182126867

`fo[A249814(n+1)-1]+1`
-/

namespace A249813.P6298801763182126867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249814 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249813.P6298801763182126867

/-!
# A249814: "Mountains of Eratosthenes" permutation: a(1) = 1, a(n) = A249741(A001511(n), a(A003602(n))).

The programs for A249814, there is no canonical definition to state claims against.
-/

/-! ## A249814.P6450200014209274984

`A250244(A246684(n+1))`
-/

namespace A249814.P6450200014209274984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250244 (A246684 (n + 1)).toNat

end

end A249814.P6450200014209274984

/-! ## A249814.P4941849701816706421

`fo[A249813(n+1)-1]+1`
-/

namespace A249814.P4941849701816706421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249813 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249814.P4941849701816706421

/-!
# A249815: Permutation of natural numbers: a(n) = A249741(A055396(n+1), A246277(n+1)).

The programs for A249815, there is no canonical definition to state claims against.
-/

/-! ## A249815.P13514387098565084764

`A249817(n+2)-1`
-/

namespace A249815.P13514387098565084764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249817 (n + 2) - 1

end

end A249815.P13514387098565084764

/-! ## A249815.P408442362730884488

`A249811(A246675(n+1))`
-/

namespace A249815.P408442362730884488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249811 (A246675 (n + 1)).toNat

end

end A249815.P408442362730884488

/-! ## A249815.P16200036254346182912

`A020639(n+2)*A280497(n+2)-1`
-/

namespace A249815.P16200036254346182912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) * A280497 (n + 2) - 1

end

end A249815.P16200036254346182912

/-! ## A249815.P12866037592932543297

`fo[A249818(n+1)-2]`
-/

namespace A249815.P12866037592932543297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249818 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A249815.P12866037592932543297

/-! ## A249815.P11361084183321227758

`fo[A249816(n+1)-1]+1`
-/

namespace A249815.P11361084183321227758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249816 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249815.P11361084183321227758

/-! ## A249815.P14143044297215266056

`A023443(A249817(n+2))`
-/

namespace A249815.P14143044297215266056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A249817 (n + 2)).toNat

end

end A249815.P14143044297215266056

/-! ## A249815.P8650396790909205958

`A023444(A249817(n+2)+1)`
-/

namespace A249815.P8650396790909205958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A249817 (n + 2) + 1).toNat

end

end A249815.P8650396790909205958

/-! ## A249815.P10159315292514244704

`A249738(2*A249817(n+2))`
-/

namespace A249815.P10159315292514244704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249738 (2 * A249817 (n + 2)).toNat

end

end A249815.P10159315292514244704

/-! ## A249815.P4944691737778549592

`A078898(∑[2*Δ[A249817(n+1)]])`
-/

namespace A249815.P4944691737778549592
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249817 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A249815.P4944691737778549592

/-! ## A249815.P17239491823130409526

`A249741(A246276(n+1))`
-/

namespace A249815.P17239491823130409526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249741 (A246276 (n + 1)).toNat

end

end A249815.P17239491823130409526

/-! ## A249815.P17235250220253976881

`A083221(A252752(n+2))-1`
-/

namespace A249815.P17235250220253976881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083221 (A252752 (n + 2)).toNat - 1

end

end A249815.P17235250220253976881

/-! ## A249815.P1917521889537677633

`A250479(A003961(n+2))-1`
-/

namespace A249815.P1917521889537677633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250479 (A003961 (n + 2)).toNat - 1

end

end A249815.P1917521889537677633

/-! ## A249815.P15706299182983039294

`A250479(A045965(n+2))-1`
-/

namespace A249815.P15706299182983039294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250479 (A045965 (n + 2)).toNat - 1

end

end A249815.P15706299182983039294

/-!
# A249816: Permutation of natural numbers: a(n) = A246275(A055396(n+1), A078898(n+1)).

The programs for A249816, there is no canonical definition to state claims against.
-/

/-! ## A249816.P15873796875910511566

`A249818(n+2)-1`
-/

namespace A249816.P15873796875910511566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249818 (n + 2) - 1

end

end A249816.P15873796875910511566

/-! ## A249816.P2007299247703653400

`A246676(A249812(n+1))`
-/

namespace A249816.P2007299247703653400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246676 (A249812 (n + 1)).toNat

end

end A249816.P2007299247703653400

/-! ## A249816.P3863668284944071493

`xor(-A249818(2+n), -1)`
-/

namespace A249816.P3863668284944071493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-A249818 (2 + n)) (-1)

end

end A249816.P3863668284944071493

/-! ## A249816.P13909730651896522683

`∑[2*Δ[A249818(n+1)/2]]`
-/

namespace A249816.P13909730651896522683
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249818 (n + 1) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249816.P13909730651896522683

/-! ## A249816.P17235774680738769221

`A020639(n+2)*A280498(n+2)-1`
-/

namespace A249816.P17235774680738769221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) * A280498 (n + 2) - 1

end

end A249816.P17235774680738769221

/-! ## A249816.P9057625853795614587

`fo[A249817(n+1)-2]`
-/

namespace A249816.P9057625853795614587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249817 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A249816.P9057625853795614587

/-! ## A249816.P7213251279828922962

`fo[A249815(n+1)-1]+1`
-/

namespace A249816.P7213251279828922962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249815 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249816.P7213251279828922962

/-! ## A249816.P7719346898872925521

`A023443(A249818(n+2))`
-/

namespace A249816.P7719346898872925521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A249818 (n + 2)).toNat

end

end A249816.P7719346898872925521

/-! ## A249816.P1827629454222269838

`A249738(2*A249818(n+2))`
-/

namespace A249816.P1827629454222269838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249738 (2 * A249818 (n + 2)).toNat

end

end A249816.P1827629454222269838

/-! ## A249816.P2221225991122159343

`A078898(∑[2*Δ[A249818(n+1)]])`
-/

namespace A249816.P2221225991122159343
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249818 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A249816.P2221225991122159343

/-! ## A249816.P8948355008662463039

`and(A249818(n+2)+A126646(n+1), A126646(n+1))`
-/

namespace A249816.P8948355008662463039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A249818 (n + 2) + A126646 (n + 1)) (A126646 (n + 1))

end

end A249816.P8948355008662463039

/-! ## A249816.P15393101030686151989

`A246275(A249742(n+1))`
-/

namespace A249816.P15393101030686151989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246275 (A249742 (n + 1)).toNat

end

end A249816.P15393101030686151989

/-! ## A249816.P12014607081787610829

`A246273(A250252(n+1))`
-/

namespace A249816.P12014607081787610829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246273 (A250252 (n + 1)).toNat

end

end A249816.P12014607081787610829

/-! ## A249816.P2246077334240377270

`A246278(A252460(n+2))-1`
-/

namespace A249816.P2246077334240377270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246278 (A252460 (n + 2)).toNat - 1

end

end A249816.P2246077334240377270

/-!
# A249817: Permutation of natural numbers: a(1) = 1, a(n) = A083221(A055396(n),A246277(n)).

The programs for A249817, there is no canonical definition to state claims against.
-/

/-! ## A249817.P8577698116819152994

`A020639(n+1)*A280497(n+1)`
-/

namespace A249817.P8577698116819152994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) * A280497 (n + 1)

end

end A249817.P8577698116819152994

/-! ## A249817.P10447051367363553804

`∏{p}[A028233(n+1), #*A280497(n+1)]`
-/

namespace A249817.P10447051367363553804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028233 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (p : ℤ) * A280497 (n + 1)

end

end A249817.P10447051367363553804

/-! ## A249817.P14306930269188203967

`(n+1)/A032742(n+1)*A280497(n+1)`
-/

namespace A249817.P14306930269188203967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A032742 (n + 1) : ℚ) * (A280497 (n + 1) : ℚ)

end

end A249817.P14306930269188203967

/-! ## A249817.P10352708043288782183

`A006530(A028233(n+1))*A280497(n+1)`
-/

namespace A249817.P10352708043288782183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A028233 (n + 1)).toNat * A280497 (n + 1)

end

end A249817.P10352708043288782183

/-! ## A249817.P3473139458116887323

`A249818(n+1)*A280497(n+1)/A280498(n+1)`
-/

namespace A249817.P3473139458116887323
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249818 (n + 1) * A280497 (n + 1) : ℚ) / (A280498 (n + 1) : ℚ)

end

end A249817.P3473139458116887323

/-! ## A249817.P15054952724152306297

`A250245(n+1)/A280495(n+1)*A280497(n+1)`
-/

namespace A249817.P15054952724152306297
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250245 (n + 1) : ℚ) / (A280495 (n + 1) : ℚ) * (A280497 (n + 1) : ℚ)

end

end A249817.P15054952724152306297

/-! ## A249817.P180130397234543874

`A250246(n+1)/A280496(n+1)*A280497(n+1)`
-/

namespace A249817.P180130397234543874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250246 (n + 1) : ℚ) / (A280496 (n + 1) : ℚ) * (A280497 (n + 1) : ℚ)

end

end A249817.P180130397234543874

/-! ## A249817.P18393344555481466235

`A266645(n+1)*A280497(n+1)/A283463(n+1)`
-/

namespace A249817.P18393344555481466235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266645 (n + 1) * A280497 (n + 1) : ℚ) / (A283463 (n + 1) : ℚ)

end

end A249817.P18393344555481466235

/-! ## A249817.P15175201543691872651

`A020639(n+1)+A250247(n+1)-A250247(A020639(n+1))`
-/

namespace A249817.P15175201543691872651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) + (A250247 (n + 1) - A250247 (A020639 (n + 1)).toNat)

end

end A249817.P15175201543691872651

/-! ## A249817.P6611731684690131176

`fo[A249818(n+1)-1]+1`
-/

namespace A249817.P6611731684690131176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249818 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249817.P6611731684690131176

/-! ## A249817.P15796609479373921211

`A266646(n+1)*A280497(n+1)/A283464(n+1)`
-/

namespace A249817.P15796609479373921211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266646 (n + 1) * A280497 (n + 1) : ℚ) / (A283464 (n + 1) : ℚ)

end

end A249817.P15796609479373921211

/-! ## A249817.P11175114962940768879

`A250479(A003961(n+1))`
-/

namespace A249817.P11175114962940768879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250479 (A003961 (n + 1)).toNat

end

end A249817.P11175114962940768879

/-! ## A249817.P17852295834062631579

`A250470(2*A003961(n+1))`
-/

namespace A249817.P17852295834062631579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250470 (2 * A003961 (n + 1)).toNat

end

end A249817.P17852295834062631579

/-!
# A249818: Permutation of natural numbers: a(1) = 1, a(n) = A246278(A055396(n),A078898(n)).

The programs for A249818, there is no canonical definition to state claims against.
-/

/-! ## A249818.P8382363420407875492

`A249816(n)+a(A007814(A000265(n)))` with `a(0)=1`
-/

namespace A249818.P8382363420407875492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A249816 n + a (A007814 (A000265 n).toNat).toNat

end

end A249818.P8382363420407875492

/-! ## A249818.P2031229767794952169

`A020639(n+1)*A280498(n+1)`
-/

namespace A249818.P2031229767794952169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) * A280498 (n + 1)

end

end A249818.P2031229767794952169

/-! ## A249818.P2895858377775812982

`A006530(A074828(n+1))*A280498(n+1)`
-/

namespace A249818.P2895858377775812982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A074828 (n + 1)).toNat * A280498 (n + 1)

end

end A249818.P2895858377775812982

/-! ## A249818.P10737686703514315340

`A088835(A068794(n+1))*A280498(n+1)`
-/

namespace A249818.P10737686703514315340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088835 (A068794 (n + 1)).toNat * A280498 (n + 1)

end

end A249818.P10737686703514315340

/-! ## A249818.P13321483017249838152

`A249817(n+1)/A280497(n+1)*A280498(n+1)`
-/

namespace A249818.P13321483017249838152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249817 (n + 1) : ℚ) / (A280497 (n + 1) : ℚ) * (A280498 (n + 1) : ℚ)

end

end A249818.P13321483017249838152

/-! ## A249818.P16506510862685750188

`A250245(n+1)/A280495(n+1)*A280498(n+1)`
-/

namespace A249818.P16506510862685750188
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250245 (n + 1) : ℚ) / (A280495 (n + 1) : ℚ) * (A280498 (n + 1) : ℚ)

end

end A249818.P16506510862685750188

/-! ## A249818.P10652598010061779055

`A250246(n+1)/A280496(n+1)*A280498(n+1)`
-/

namespace A249818.P10652598010061779055
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250246 (n + 1) : ℚ) / (A280496 (n + 1) : ℚ) * (A280498 (n + 1) : ℚ)

end

end A249818.P10652598010061779055

/-! ## A249818.P15676668949448948637

`A020639(n+1)+A250248(n+1)-A250248(A020639(n+1))`
-/

namespace A249818.P15676668949448948637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) + (A250248 (n + 1) - A250248 (A020639 (n + 1)).toNat)

end

end A249818.P15676668949448948637

/-! ## A249818.P13820141113142389260

`A249816(n)+a(A007814(A003961(n)))` with `a(0)=1`
-/

namespace A249818.P13820141113142389260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A249816 n + a (A007814 (A003961 n).toNat).toNat

end

end A249818.P13820141113142389260

/-! ## A249818.P12333606333436525148

`fo[A249817(n+1)-1]+1`
-/

namespace A249818.P12333606333436525148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249817 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249818.P12333606333436525148

/-! ## A249818.P12583313398185500445

`A074828((n+1)²)*A280498(n+1)`
-/

namespace A249818.P12583313398185500445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074828 ((n + 1) ^ 2) * A280498 (n + 1)

end

end A249818.P12583313398185500445

/-!
# A249819: Composite natural numbers n for which there are exactly two distinct 0 < k < n^2 such that 2^k - 1 is divisible by n^2.

The programs for A249819, there is no canonical definition to state claims against.
-/

/-! ## A249819.P14688993247707805917

`filter[A246717(1+n), A005171(#)]`
-/

namespace A249819.P14688993247707805917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246717 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A249819.P14688993247707805917

/-! ## A249819.P15683184430595503588

`filter[A246717(n+1), A066247(#)]`
-/

namespace A249819.P15683184430595503588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246717 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A249819.P15683184430595503588

/-! ## A249819.P382298283507091749

`filter[A246717(1+n), A202238(#)]`
-/

namespace A249819.P382298283507091749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246717 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A249819.P382298283507091749

/-! ## A249819.P2930378847535109122

`filter[A246717(n+1), A292438(#)]`
-/

namespace A249819.P2930378847535109122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246717 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A249819.P2930378847535109122

/-! ## A249819.P2872042774169893283

`filter[A246717(n+1), A323162(#)]`
-/

namespace A249819.P2872042774169893283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246717 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323162 (f1 j).toNat = 1) n)

end

end A249819.P2872042774169893283

/-! ## A249819.P8103131601285212982

`∩[A002808(n+1), A246717(n+1)]`
-/

namespace A249819.P8103131601285212982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249819.P8103131601285212982

/-! ## A249819.P2663154213833984119

`∩[A005381(n+1), A246717(n+1)]`
-/

namespace A249819.P2663154213833984119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249819.P2663154213833984119

/-! ## A249819.P17684349959844150744

`∩[A009188(n+1), A246717(n+1)]`
-/

namespace A249819.P17684349959844150744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249819.P17684349959844150744

/-! ## A249819.P15822109630577056712

`∩[A014076(n+1), A246717(n+1)]`
-/

namespace A249819.P15822109630577056712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249819.P15822109630577056712

/-! ## A249819.P15130575932754180853

`∩[A018252(n+1), A246717(n+1)]`
-/

namespace A249819.P15130575932754180853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A249819.P15130575932754180853

/-!
# A249820: a(1) = 0 and for n > 1: a(n) = A249810(n) - A078898(n) = A078898(A003961(n)) - A078898(n).

The programs for A249820, there is no canonical definition to state claims against.
-/

/-! ## A249820.P5286480225488908621

`A078898(A003961(n+1))-A078898(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A249820.P5286480225488908621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A003961 (n + 1)).toNat - A078898 (n + 1)

end

end A249820.P5286480225488908621

/-! ## A249820.P13914314905608756406

`A249810(n+1)-A249810(A266645(n+1))`
-/

namespace A249820.P13914314905608756406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249810 (n + 1) - A249810 (A266645 (n + 1)).toNat

end

end A249820.P13914314905608756406

/-! ## A249820.P15604996847159481471

`A078898(A266646(1+n))-A078898(n+1)`
-/

namespace A249820.P15604996847159481471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A266646 (1 + n)).toNat - A078898 (n + 1)

end

end A249820.P15604996847159481471

/-! ## A249820.P15313428257725329281

`A280492(n+1)-A280492(A003961(n+1))`
-/

namespace A249820.P15313428257725329281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280492 (n + 1) - A280492 (A003961 (n + 1)).toNat

end

end A249820.P15313428257725329281

/-! ## A249820.P11344354688765541296

`A280492(n+1)-A280492(A045965(n+1))`
-/

namespace A249820.P11344354688765541296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280492 (n + 1) - A280492 (A045965 (n + 1)).toNat

end

end A249820.P11344354688765541296

/-! ## A249820.P12384157458002507166

`A078898(A297166(2*(n+1)))-A078898(n+1)`
-/

namespace A249820.P12384157458002507166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A297166 (2 * (n + 1))).toNat - A078898 (n + 1)

end

end A249820.P12384157458002507166

/-! ## A249820.P14771323365847990174

`A249810(n+1)-A246277(A249818(n+1))`
-/

namespace A249820.P14771323365847990174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249810 (n + 1) - A246277 (A249818 (n + 1)).toNat

end

end A249820.P14771323365847990174

/-! ## A249820.P5566728908321226300

`A249810(n+1)-A246277(A250248(n+1))`
-/

namespace A249820.P5566728908321226300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249810 (n + 1) - A246277 (A250248 (n + 1)).toNat

end

end A249820.P5566728908321226300

/-!
# A249821: Square array of permutations: A(row,col) = A246277(A083221(row,col)), read by antidiagonals A(1,1), A(1,2), A(2,1), A(1,3), A(2,2), A(3,1), ... .

The programs for A249821, there is no canonical definition to state claims against.
-/

/-! ## A249821.P1872051118686097008

`A246277(A083221(2+n))`
-/

namespace A249821.P1872051118686097008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246277 (A083221 (2 + n)).toNat

end

end A249821.P1872051118686097008

/-! ## A249821.P2587089316923950152

`A305897(A083221(n+2))-1`
-/

namespace A249821.P2587089316923950152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305897 (A083221 (n + 2)).toNat - 1

end

end A249821.P2587089316923950152

/-! ## A249821.P6343691521019919598

`A305897(A249741(n+1)+1)-1`
-/

namespace A249821.P6343691521019919598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305897 (A249741 (n + 1) + 1).toNat - 1

end

end A249821.P6343691521019919598

/-! ## A249821.P1060542559262122206

`A348717(A249741(n+1)+1)/2`
-/

namespace A249821.P1060542559262122206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348717 (A249741 (n + 1) + 1).toNat : ℚ) / 2

end

end A249821.P1060542559262122206

/-! ## A249821.P4228412729114834227

`A078898(A249815(A249741(n+1))+1)`
-/

namespace A249821.P4228412729114834227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A249815 (A249741 (n + 1)).toNat + 1).toNat

end

end A249821.P4228412729114834227

/-! ## A249821.P12860722661656369805

`A252759(A083221(n+2))-A002262(n)`
-/

namespace A249821.P12860722661656369805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252759 (A083221 (n + 2)).toNat - A002262 n

end

end A249821.P12860722661656369805

/-!
# A249822: Square array of permutations: A(row,col) = A078898(A246278(row,col)), read by antidiagonals A(1,1), A(1,2), A(2,1), A(1,3), A(2,2), A(3,1), ...

The programs for A249822, there is no canonical definition to state claims against.
-/

/-! ## A249822.P9323326653316616183

`∑{d}[A246278(2+n), A305804(#)]`
-/

namespace A249822.P9323326653316616183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246278 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A305804 d

end

end A249822.P9323326653316616183

/-! ## A249822.P3491788603521868287

`∑{d}[A246275(n+1)+1, A305804(#)]`
-/

namespace A249822.P3491788603521868287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246275 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A305804 d

end

end A249822.P3491788603521868287

/-! ## A249822.P17415120741833916775

`∑{d}[A249818(A083221(2+n)), A305804(#)]`
-/

namespace A249822.P17415120741833916775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249818 (A083221 (2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A305804 d

end

end A249822.P17415120741833916775

/-! ## A249822.P6353899170530467124

`∑{d}[A279336(A256997(n+2)), A305804(#)]`
-/

namespace A249822.P6353899170530467124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279336 (A256997 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A305804 d

end

end A249822.P6353899170530467124

/-! ## A249822.P279129761497287196

`∑{d}[A005940(A253551(n+1)+1), A305804(#)]`
-/

namespace A249822.P279129761497287196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (A253551 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A305804 d

end

end A249822.P279129761497287196

/-! ## A249822.P354098712967302119

`∑{d}[A246273(A038722(n+1))+1, A305804(#)]`
-/

namespace A249822.P354098712967302119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246273 (A038722 (n + 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A305804 d

end

end A249822.P354098712967302119

/-! ## A249822.P12872737271815522361

`∑{d}[A246676(A135764(n+1))+1, A305804(#)]`
-/

namespace A249822.P12872737271815522361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246676 (A135764 (n + 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A305804 d

end

end A249822.P12872737271815522361

/-! ## A249822.P2233546431097461410

`∑{d}[A249816(A083221(n+2)-1)+1, A305804(#)]`
-/

namespace A249822.P2233546431097461410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249816 (A083221 (n + 2) - 1).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A305804 d

end

end A249822.P2233546431097461410

/-! ## A249822.P1187601995086087834

`A078898(A246278(n+2))`
-/

namespace A249822.P1187601995086087834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A246278 (n + 2)).toNat

end

end A249822.P1187601995086087834

/-!
# A249823: Permutation of natural numbers: a(n) = A246277(A084967(n)).

The programs for A249823, the canonical program `A249823.P12401899726312017611` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249823 has offset 1).

The definition of A249823 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A246277, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A249823.P164886389371184768

`A064216(A249745(n+1))`
-/

namespace A249823.P164886389371184768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064216 (A249745 (n + 1)).toNat

end

end A249823.P164886389371184768

namespace A249823

/-- `A064216(A249745(n+1))` -/
def P164886389371184768.Spec : Prop :=
  ∀ n, P164886389371184768.a n = A249823 (n + 1)

end A249823

/-! ## A249823.P17767486889704963751

`A249825(A250476(n+1))`
-/

namespace A249823.P17767486889704963751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249825 (A250476 (n + 1)).toNat

end

end A249823.P17767486889704963751

namespace A249823

/-- `A249825(A250476(n+1))` -/
def P17767486889704963751.Spec : Prop :=
  ∀ n, P17767486889704963751.a n = A249823 (n + 1)

end A249823

/-! ## A249823.P12401899726312017611

`A246277(A084967(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A249823

/-- `A246277(A084967(n+1))` -/
def P12401899726312017611.Spec : Prop :=
  ∀ n, P12401899726312017611.a n = A249823 (n + 1)

theorem P12401899726312017611.correct : P12401899726312017611.Spec := by
  intro n
  simp only [A249823, Nat.add_sub_cancel]

end A249823

/-! ## A249823.P16474514295923041161

`A064989(A254050(n+1))`
-/

namespace A249823.P16474514295923041161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A254050 (n + 1)).toNat

end

end A249823.P16474514295923041161

namespace A249823

/-- `A064989(A254050(n+1))` -/
def P16474514295923041161.Spec : Prop :=
  ∀ n, P16474514295923041161.a n = A249823 (n + 1)

end A249823

/-! ## A249823.P15856272815994295231

`A283463(A254050(n+1)+1)`
-/

namespace A249823.P15856272815994295231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283463 (A254050 (n + 1) + 1).toNat

end

end A249823.P15856272815994295231

namespace A249823

/-- `A283463(A254050(n+1)+1)` -/
def P15856272815994295231.Spec : Prop :=
  ∀ n, P15856272815994295231.a n = A249823 (n + 1)

end A249823

/-! ## A249823.P7277351955842127908

`A285727(A038179(n+2))`
-/

namespace A249823.P7277351955842127908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285727 (A038179 (n + 2)).toNat

end

end A249823.P7277351955842127908

namespace A249823

/-- `A285727(A038179(n+2))` -/
def P7277351955842127908.Spec : Prop :=
  ∀ n, P7277351955842127908.a n = A249823 (n + 1)

end A249823

/-! ## A249823.P1640013592795544270

`A285728(A306771(n+1))`
-/

namespace A249823.P1640013592795544270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285728 (A306771 (n + 1)).toNat

end

end A249823.P1640013592795544270

namespace A249823

/-- `A285728(A306771(n+1))` -/
def P1640013592795544270.Spec : Prop :=
  ∀ n, P1640013592795544270.a n = A249823 (n + 1)

end A249823

/-! ## A249823.P8302466392372760118

`A254116(A254104(A249745(A249745(A249746(n+1)))))`
-/

namespace A249823.P8302466392372760118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254116 (A254104 (A249745 (A249745 (A249746 (n + 1)).toNat).toNat).toNat).toNat

end

end A249823.P8302466392372760118

namespace A249823

/-- `A254116(A254104(A249745(A249745(A249746(n+1)))))` -/
def P8302466392372760118.Spec : Prop :=
  ∀ n, P8302466392372760118.a n = A249823 (n + 1)

end A249823

/-! ## A249823.P5183052822086829682

`fo[A249824(n+1)-1]+1`
-/

namespace A249823.P5183052822086829682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249824 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249823.P5183052822086829682

namespace A249823

/-- `fo[A249824(n+1)-1]+1` -/
def P5183052822086829682.Spec : Prop :=
  ∀ n, (P5183052822086829682.a n : ℤ) = A249823 (n + 1)

end A249823

/-!
# A249824: Permutation of natural numbers: a(n) = A078898(A003961(A003961(2*n))).

The programs for A249824, the canonical program `A249824.P7083060918856720053` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249824 has offset 1).

The definition of A249824 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A243071, A275716, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A249824.P241283732934422950

`A249746(A048673(n+1))`
-/

namespace A249824.P241283732934422950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249746 (A048673 (n + 1)).toNat

end

end A249824.P241283732934422950

namespace A249824

/-- `A249746(A048673(n+1))` -/
def P241283732934422950.Spec : Prop :=
  ∀ n, P241283732934422950.a n = A249824 (n + 1)

end A249824

/-! ## A249824.P11955548950236043545

`A250475(A249826(n+1))`
-/

namespace A249824.P11955548950236043545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250475 (A249826 (n + 1)).toNat

end

end A249824.P11955548950236043545

namespace A249824

/-- `A250475(A249826(n+1))` -/
def P11955548950236043545.Spec : Prop :=
  ∀ n, P11955548950236043545.a n = A249824 (n + 1)

end A249824

/-! ## A249824.P7083060918856720053

`A275716(A243071(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A249824

/-- `A275716(A243071(n+1))` -/
def P7083060918856720053.Spec : Prop :=
  ∀ n, P7083060918856720053.a n = A249824 (n + 1)

theorem P7083060918856720053.correct : P7083060918856720053.Spec := by
  intro n
  simp only [A249824, Nat.add_sub_cancel]

end A249824

/-! ## A249824.P15449794337509025449

`A078898(A003961(A249734(n+1)))`
-/

namespace A249824.P15449794337509025449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A003961 (A249734 (n + 1)).toNat).toNat

end

end A249824.P15449794337509025449

namespace A249824

/-- `A078898(A003961(A249734(n+1)))` -/
def P15449794337509025449.Spec : Prop :=
  ∀ n, P15449794337509025449.a n = A249824 (n + 1)

end A249824

/-! ## A249824.P4088908236146089935

`A078898(A003961(A003961(2*(n+1))))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A249824.P4088908236146089935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A003961 (A003961 (2 * (n + 1))).toNat).toNat

end

end A249824.P4088908236146089935

namespace A249824

/-- `A078898(A003961(A003961(2*(n+1))))` -/
def P4088908236146089935.Spec : Prop :=
  ∀ n, P4088908236146089935.a n = A249824 (n + 1)

end A249824

/-! ## A249824.P2134041712492452703

`ceil(A045966(n+1)/3)`
-/

namespace A249824.P2134041712492452703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A045966 (n + 1) : ℚ) / 3⌉

end

end A249824.P2134041712492452703

namespace A249824

/-- `ceil(A045966(n+1)/3)` -/
def P2134041712492452703.Spec : Prop :=
  ∀ n, P2134041712492452703.a n = A249824 (n + 1)

end A249824

/-! ## A249824.P5168142190661708497

`A353420(A003961(n+1))`
-/

namespace A249824.P5168142190661708497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353420 (A003961 (n + 1)).toNat

end

end A249824.P5168142190661708497

namespace A249824

/-- `A353420(A003961(n+1))` -/
def P5168142190661708497.Spec : Prop :=
  ∀ n, P5168142190661708497.a n = A249824 (n + 1)

end A249824

/-! ## A249824.P2286869087630482910

`ceil((A253885(A253885(n))+1)/3)`
-/

namespace A249824.P2286869087630482910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A253885 (A253885 n).toNat + 1 : ℚ) / 3⌉

end

end A249824.P2286869087630482910

namespace A249824

/-- `ceil((A253885(A253885(n))+1)/3)` -/
def P2286869087630482910.Spec : Prop :=
  ∀ n, P2286869087630482910.a n = A249824 (n + 1)

end A249824

/-! ## A249824.P3534553261531640567

`A353336(2*2*A003961(n+1))`
-/

namespace A249824.P3534553261531640567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353336 (2 * (2 * A003961 (n + 1))).toNat

end

end A249824.P3534553261531640567

namespace A249824

/-- `A353336(2*2*A003961(n+1))` -/
def P3534553261531640567.Spec : Prop :=
  ∀ n, P3534553261531640567.a n = A249824 (n + 1)

end A249824

/-! ## A249824.P14485634264384334400

`fo[A249823(n+1)-1]+1`
-/

namespace A249824.P14485634264384334400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249823 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249824.P14485634264384334400

namespace A249824

/-- `fo[A249823(n+1)-1]+1` -/
def P14485634264384334400.Spec : Prop :=
  ∀ n, (P14485634264384334400.a n : ℤ) = A249824 (n + 1)

end A249824

/-!
# A249825: Permutation of natural numbers: a(n) = A246277(A084968(n)).

The programs for A249825, the canonical program `A249825.P14909267048199308263` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249825 has offset 1).

The definition of A249825 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A246277, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A249825.P17560769283108158928

`A249823(A250475(n+1))`
-/

namespace A249825.P17560769283108158928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249823 (A250475 (n + 1)).toNat

end

end A249825.P17560769283108158928

namespace A249825

/-- `A249823(A250475(n+1))` -/
def P17560769283108158928.Spec : Prop :=
  ∀ n, P17560769283108158928.a n = A249825 (n + 1)

end A249825

/-! ## A249825.P16744170655491107728

`A064216(A249745(A250475(n+1)))`
-/

namespace A249825.P16744170655491107728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064216 (A249745 (A250475 (n + 1)).toNat).toNat

end

end A249825.P16744170655491107728

namespace A249825

/-- `A064216(A249745(A250475(n+1)))` -/
def P16744170655491107728.Spec : Prop :=
  ∀ n, P16744170655491107728.a n = A249825 (n + 1)

end A249825

/-! ## A249825.P14909267048199308263

`A246277(A084968(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A249825

/-- `A246277(A084968(n+1))` -/
def P14909267048199308263.Spec : Prop :=
  ∀ n, P14909267048199308263.a n = A249825 (n + 1)

theorem P14909267048199308263.correct : P14909267048199308263.Spec := by
  intro n
  simp only [A249825, Nat.add_sub_cancel]

end A249825

/-! ## A249825.P9210367302922827143

`A064989(A064989(A064989(A007775(n+1))))`
-/

namespace A249825.P9210367302922827143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A064989 (A064989 (A007775 (n + 1)).toNat).toNat).toNat

end

end A249825.P9210367302922827143

namespace A249825

/-- `A064989(A064989(A064989(A007775(n+1))))` -/
def P9210367302922827143.Spec : Prop :=
  ∀ n, P9210367302922827143.a n = A249825 (n + 1)

end A249825

/-! ## A249825.P1385546789178027288

`A285728(5*A007775(n+1))`
-/

namespace A249825.P1385546789178027288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285728 (5 * A007775 (n + 1)).toNat

end

end A249825.P1385546789178027288

namespace A249825

/-- `A285728(5*A007775(n+1))` -/
def P1385546789178027288.Spec : Prop :=
  ∀ n, P1385546789178027288.a n = A249825 (n + 1)

end A249825

/-!
# A249826: Permutation of natural numbers: a(n) = A078898(A003961(A003961(A003961(2*n)))).

The programs for A249826, the canonical program `A249826.P1094415431109539570` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249826 has offset 1).

The definition of A249826 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A249824, A250476, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A249826.P1094415431109539570

`A250476(A249824(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A249826

/-- `A250476(A249824(n+1))` -/
def P1094415431109539570.Spec : Prop :=
  ∀ n, P1094415431109539570.a n = A249826 (n + 1)

theorem P1094415431109539570.correct : P1094415431109539570.Spec := by
  intro n
  simp only [A249826, Nat.add_sub_cancel]

end A249826

/-! ## A249826.P17523900666884314616

`A250476(A249746(A048673(n+1)))`
-/

namespace A249826.P17523900666884314616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250476 (A249746 (A048673 (n + 1)).toNat).toNat

end

end A249826.P17523900666884314616

namespace A249826

/-- `A250476(A249746(A048673(n+1)))` -/
def P17523900666884314616.Spec : Prop :=
  ∀ n, P17523900666884314616.a n = A249826 (n + 1)

end A249826

/-! ## A249826.P8817996402006755376

`A078898(A003961(A003961(A003961(2*(n+1)))))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A249826.P8817996402006755376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A003961 (A003961 (A003961 (2 * (n + 1))).toNat).toNat).toNat

end

end A249826.P8817996402006755376

namespace A249826

/-- `A078898(A003961(A003961(A003961(2*(n+1)))))` -/
def P8817996402006755376.Spec : Prop :=
  ∀ n, P8817996402006755376.a n = A249826 (n + 1)

end A249826

/-! ## A249826.P5025438092929250665

`fo[A249825(n+1)-1]+1`
-/

namespace A249826.P5025438092929250665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249825 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A249826.P5025438092929250665

namespace A249826

/-- `fo[A249825(n+1)-1]+1` -/
def P5025438092929250665.Spec : Prop :=
  ∀ n, (P5025438092929250665.a n : ℤ) = A249826 (n + 1)

end A249826

/-! ## A249826.P1361044525808624354

`A379006(A045968(n+1))`
-/

namespace A249826.P1361044525808624354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379006 (A045968 (n + 1)).toNat

end

end A249826.P1361044525808624354

namespace A249826

/-- `A379006(A045968(n+1))` -/
def P1361044525808624354.Spec : Prop :=
  ∀ n, P1361044525808624354.a n = A249826 (n + 1)

end A249826

/-!
# A249827: Row 3 of A246278: replace in 2n each prime factor p(k) with prime p(k+2).

The programs for A249827, the canonical program `A249827.P16919169426164711209` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249827 has offset 1).

The definition of A249827 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A249824, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A249827.P7928673562404690782

`A003961(A249734(n+1))`
-/

namespace A249827.P7928673562404690782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A249734 (n + 1)).toNat

end

end A249827.P7928673562404690782

namespace A249827

/-- `A003961(A249734(n+1))` -/
def P7928673562404690782.Spec : Prop :=
  ∀ n, P7928673562404690782.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P14793825697894184789

`A003961(A016945(A048673(n+1)-1))`
-/

namespace A249827.P14793825697894184789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A016945 (A048673 (n + 1) - 1).toNat).toNat

end

end A249827.P14793825697894184789

namespace A249827

/-- `A003961(A016945(A048673(n+1)-1))` -/
def P14793825697894184789.Spec : Prop :=
  ∀ n, P14793825697894184789.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P16919169426164711209

`A084967(A249824(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A249827

/-- `A084967(A249824(n+1))` -/
def P16919169426164711209.Spec : Prop :=
  ∀ n, P16919169426164711209.a n = A249827 (n + 1)

theorem P16919169426164711209.correct : P16919169426164711209.Spec := by
  intro n
  simp only [A249827, Nat.add_sub_cancel]

end A249827

/-! ## A249827.P2411376007500193553

`A045966(2*(n+1))`
-/

namespace A249827.P2411376007500193553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045966 (2 * (n + 1))

end

end A249827.P2411376007500193553

namespace A249827

/-- `A045966(2*(n+1))` -/
def P2411376007500193553.Spec : Prop :=
  ∀ n, P2411376007500193553.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P3841135735364803905

`A357852(2*(n+1))`
-/

namespace A249827.P3841135735364803905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357852 (2 * (n + 1))

end

end A249827.P3841135735364803905

namespace A249827

/-- `A357852(2*(n+1))` -/
def P3841135735364803905.Spec : Prop :=
  ∀ n, P3841135735364803905.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P849521906467370027

`A279336(A005187(A005187(A055938(n+1))))`
-/

namespace A249827.P849521906467370027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279336 (A005187 (A005187 (A055938 (n + 1)).toNat).toNat).toNat

end

end A249827.P849521906467370027

namespace A249827

/-- `A279336(A005187(A005187(A055938(n+1))))` -/
def P849521906467370027.Spec : Prop :=
  ∀ n, P849521906467370027.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P8661774815263773753

`A246676(8*n+4)+1`
-/

namespace A249827.P8661774815263773753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246676 (8 * n + 4) + 1

end

end A249827.P8661774815263773753

namespace A249827

/-- `A246676(8*n+4)+1` -/
def P8661774815263773753.Spec : Prop :=
  ∀ n, P8661774815263773753.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P2240197080253735571

`A249818(A084967(n+1))`
-/

namespace A249827.P2240197080253735571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249818 (A084967 (n + 1)).toNat

end

end A249827.P2240197080253735571

namespace A249827

/-- `A249818(A084967(n+1))` -/
def P2240197080253735571.Spec : Prop :=
  ∀ n, P2240197080253735571.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P14997989649494515055

`A249735(A048673(2*(n+1)))`
-/

namespace A249827.P14997989649494515055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249735 (A048673 (2 * (n + 1))).toNat

end

end A249827.P14997989649494515055

namespace A249827

/-- `A249735(A048673(2*(n+1)))` -/
def P14997989649494515055.Spec : Prop :=
  ∀ n, P14997989649494515055.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P7900042752334085478

`5*A003961(A003961(n+1))`
-/

namespace A249827.P7900042752334085478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A003961 (A003961 (n + 1)).toNat

end

end A249827.P7900042752334085478

namespace A249827

/-- `5*A003961(A003961(n+1))` -/
def P7900042752334085478.Spec : Prop :=
  ∀ n, P7900042752334085478.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P7181041344457050153

`sqrt(A379481(sqrt(A379481(2*(n+1)))))`
-/

namespace A249827.P7181041344457050153
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A379481 (SequenceMachineLib.roundAway (Real.sqrt (A379481 (2 * (n + 1)) : ℝ))).toNat : ℝ)

end

end A249827.P7181041344457050153

namespace A249827

/-- `sqrt(A379481(sqrt(A379481(2*(n+1)))))` -/
def P7181041344457050153.Spec : Prop :=
  ∀ n, P7181041344457050153.a n = (A249827 (n + 1) : ℝ)

end A249827

/-! ## A249827.P1142239742300043929

`A280498(A084967(2*(n+1)))`
-/

namespace A249827.P1142239742300043929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280498 (A084967 (2 * (n + 1))).toNat

end

end A249827.P1142239742300043929

namespace A249827

/-- `A280498(A084967(2*(n+1)))` -/
def P1142239742300043929.Spec : Prop :=
  ∀ n, P1142239742300043929.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P7591328868540867301

`A045965(A045965(2*(n+1)))`
-/

namespace A249827.P7591328868540867301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045965 (A045965 (2 * (n + 1))).toNat

end

end A249827.P7591328868540867301

namespace A249827

/-- `A045965(A045965(2*(n+1)))` -/
def P7591328868540867301.Spec : Prop :=
  ∀ n, P7591328868540867301.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P15433769990392362163

`A283980(A003961(2*(n+1)))`
-/

namespace A249827.P15433769990392362163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283980 (A003961 (2 * (n + 1))).toNat

end

end A249827.P15433769990392362163

namespace A249827

/-- `A283980(A003961(2*(n+1)))` -/
def P15433769990392362163.Spec : Prop :=
  ∀ n, P15433769990392362163.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P3729325510088115352

`A253885(A249734(n+1)-1)+1`
-/

namespace A249827.P3729325510088115352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253885 (A249734 (n + 1) - 1).toNat + 1

end

end A249827.P3729325510088115352

namespace A249827

/-- `A253885(A249734(n+1)-1)+1` -/
def P3729325510088115352.Spec : Prop :=
  ∀ n, P3729325510088115352.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P12375908434625424008

`A253885(A253885(2*n+1))+1`
-/

namespace A249827.P12375908434625424008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253885 (A253885 (2 * n + 1)).toNat + 1

end

end A249827.P12375908434625424008

namespace A249827

/-- `A253885(A253885(2*n+1))+1` -/
def P12375908434625424008.Spec : Prop :=
  ∀ n, P12375908434625424008.a n = A249827 (n + 1)

end A249827

/-! ## A249827.P5861683204676826806

`A389909(2*A249734(n+1))`
-/

namespace A249827.P5861683204676826806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389909 (2 * A249734 (n + 1)).toNat

end

end A249827.P5861683204676826806

namespace A249827

/-- `A389909(2*A249734(n+1))` -/
def P5861683204676826806.Spec : Prop :=
  ∀ n, P5861683204676826806.a n = A249827 (n + 1)

end A249827

/-!
# A249830: Natural numbers having no valid Luhn mod 10 check digit.

The programs for A249830, there is no canonical definition to state claims against.
-/

/-! ## A249830.P1765810762537956754

`comp[A093018(n)]`
-/

namespace A249830.P1765810762537956754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093018 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A249830.P1765810762537956754

/-! ## A249830.P6143621057569433493

`comp[A093019(n)+10*n]`
-/

namespace A249830.P6143621057569433493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093019 n + (10 * n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A249830.P6143621057569433493

/-! ## A249830.P4126471591959754078

`eq[0, A249832(n)]`
-/

namespace A249830.P4126471591959754078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249832 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A249830.P4126471591959754078

/-! ## A249830.P16009329344889827428

`lt[0, A093017(n)%10]`
-/

namespace A249830.P16009329344889827428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A093017 n) 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A249830.P16009329344889827428

/-! ## A249830.P1863156367441019467

`record[(n+1)*(1-A249832(n+1))]`
-/

namespace A249830.P1863156367441019467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (1 - A249832 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249830.P1863156367441019467

/-! ## A249830.P4869339082330464424

`lt[A028552(n*A249832(n)), n]`
-/

namespace A249830.P4869339082330464424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028552 ((n : ℤ) * A249832 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A249830.P4869339082330464424

/-! ## A249830.P6762129184564330195

`lt[A249832(n), n/A004277(n)²]`
-/

namespace A249830.P6762129184564330195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249832 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A004277 n ^ 2 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A249830.P6762129184564330195

/-! ## A249830.P748461087961732135

`lt[A249832(n), n/A028310(n)²]`
-/

namespace A249830.P748461087961732135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249832 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A028310 n ^ 2 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A249830.P748461087961732135

/-! ## A249830.P8733884724318349670

`lt[A249832(n)*A296119(n+1), 1]`
-/

namespace A249830.P8733884724318349670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249832 n * A296119 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A249830.P8733884724318349670

/-! ## A249830.P11835525447925951309

`lt[A249832(n), 1/A020639(n+1)]`
-/

namespace A249830.P11835525447925951309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249832 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A020639 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A249830.P11835525447925951309

/-! ## A249830.P4651252124261258648

`record[(n+1)*A249832(n*A249832(n+1))]`
-/

namespace A249830.P4651252124261258648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A249832 ((n : ℤ) * A249832 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249830.P4651252124261258648

/-! ## A249830.P15599100872261323340

`lt[A131740(n+1)*A249832(n), 1]`
-/

namespace A249830.P15599100872261323340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131740 (n + 1) * A249832 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A249830.P15599100872261323340

/-! ## A249830.P10533193759559697045

`lt[A249832(n), 1/A080427(n+1)]`
-/

namespace A249830.P10533193759559697045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249832 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A080427 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A249830.P10533193759559697045

/-! ## A249830.P4330192237439402272

`lt[A130520(n+1)*A249832(n), n]`
-/

namespace A249830.P4330192237439402272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130520 (n + 1) * A249832 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A249830.P4330192237439402272

/-! ## A249830.P12335409528007261723

`lt[A249832(n), n/A000040(n+1)]`
-/

namespace A249830.P12335409528007261723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249832 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A000040 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A249830.P12335409528007261723

/-! ## A249830.P14804996964634858521

`lt[A000040(n+2)*A249832(n), 1]`
-/

namespace A249830.P14804996964634858521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) * A249832 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A249830.P14804996964634858521

/-! ## A249830.P18417378142901306925

`comp[filter[A004443(n), A249832(#)]]`
-/

namespace A249830.P18417378142901306925
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004443 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => A249832 (f2 j).toNat = 1) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A249830.P18417378142901306925

/-! ## A249830.P6031132194035321998

`comp[filter[A004444(n), A249832(#)]]`
-/

namespace A249830.P6031132194035321998
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004444 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => A249832 (f2 j).toNat = 1) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A249830.P6031132194035321998

/-! ## A249830.P13890725114494019673

`comp[filter[A004482(n), A249832(#)]]`
-/

namespace A249830.P13890725114494019673
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004482 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => A249832 (f2 j).toNat = 1) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A249830.P13890725114494019673

/-! ## A249830.P9335609635074378186

`comp[filter[A004483(n), A249832(#)]]`
-/

namespace A249830.P9335609635074378186
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004483 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => A249832 (f2 j).toNat = 1) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A249830.P9335609635074378186

/-!
# A249832: Characteristic function of numbers having a valid Luhn mod 10 check digit.

The programs for A249832, there is no canonical definition to state claims against.
-/

/-! ## A249832.P5687745688030409902

`A000007(A093017(n)%10)`
-/

namespace A249832.P5687745688030409902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (Int.tmod (A093017 n) 10).toNat

end

end A249832.P5687745688030409902

/-! ## A249832.P15745410191050651388

`char[A093018(n)]`
-/

namespace A249832.P15745410191050651388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093018 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A249832.P15745410191050651388

/-! ## A249832.P17591262608414452858

`1-char[A249830(1+n)]`
-/

namespace A249832.P17591262608414452858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249830 (1 + n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A249832.P17591262608414452858

/-! ## A249832.P1709429957302126694

`char[A093019(n)+10*n]`
-/

namespace A249832.P1709429957302126694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093019 n + (10 * n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A249832.P1709429957302126694

/-! ## A249832.P7269624291060901798

`C(10*n, A093020(n+1))`
-/

namespace A249832.P7269624291060901798
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (10 * n) (A093020 (n + 1)).toNat

end

end A249832.P7269624291060901798

/-! ## A249832.P6575410046367322659

`A055641(A093017(n))`
-/

namespace A249832.P6575410046367322659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 (A093017 n).toNat

end

end A249832.P6575410046367322659

/-! ## A249832.P7807374298629975467

`∑{digits}[A093017(n), A018843(#)]`
-/

namespace A249832.P7807374298629975467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093017 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A018843 x).sum

end

end A249832.P7807374298629975467

/-! ## A249832.P598158672503915643

`A093028(n+1)%gcd(5, A093029(n+1))`
-/

namespace A249832.P598158672503915643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A093028 (n + 1)) (Int.gcd 5 (A093029 (n + 1)) : ℤ)

end

end A249832.P598158672503915643

/-! ## A249832.P14796887564840015701

`char[A249854(n+1)]`
-/

namespace A249832.P14796887564840015701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249854 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A249832.P14796887564840015701

/-! ## A249832.P211165652392270628

`A117964(A086068(n+2))`
-/

namespace A249832.P211165652392270628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117964 (A086068 (n + 2)).toNat

end

end A249832.P211165652392270628

/-!
# A249833: E.g.f. satisfies: A(x) = 1 + Integral A(x) + A(x)^2*log(A(x)) dx.

The programs for A249833, there is no canonical definition to state claims against.
-/

/-! ## A249833.P10397373042090878880

`A370382(A212342(n))`
-/

namespace A249833.P10397373042090878880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370382 (A212342 n).toNat

end

end A249833.P10397373042090878880

/-! ## A249833.P11026014830437354643

`A126102(A198957(n))`
-/

namespace A249833.P11026014830437354643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126102 (A198957 n).toNat

end

end A249833.P11026014830437354643

/-!
# A249835: Coefficients related to admissible r-tuples (see Link).

The programs for A249835, there is no canonical definition to state claims against.
-/

/-! ## A249835.P11359208060032539771

`A162147(n)+A001222(A006963(n+1))`
-/

namespace A249835.P11359208060032539771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162147 n + A001222 (A006963 (n + 1)).toNat

end

end A249835.P11359208060032539771

/-! ## A249835.P12030997121809457526

`A057353(A006918(3*n)^A008284(n+1))`
-/

namespace A249835.P12030997121809457526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 (SequenceMachineLib.roundAway ((A006918 (3 * n) : ℚ) ^ (A008284 (n + 1) : ℤ))).toNat

end

end A249835.P12030997121809457526

/-!
# A249836: Numbers n for which tan(n) > n.

The programs for A249836, there is no canonical definition to state claims against.
-/

/-! ## A249836.P8622707220306894884

`record[A088306(1+n)]`
-/

namespace A249836.P8622707220306894884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088306 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249836.P8622707220306894884

/-! ## A249836.P7417490762190299683

`abs(record[A088306(A336320(n))])`
-/

namespace A249836.P7417490762190299683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088306 (A336320 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A249836.P7417490762190299683

/-!
# A249838: Number of length n+4 0..2 arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249838, there is no canonical definition to state claims against.
-/

/-! ## A249838.P10324840923870037665

`A249844(∑[n+2])`
-/

namespace A249838.P10324840923870037665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A249838.P10324840923870037665

/-! ## A249838.P13632272479246088189

`record[A249844(A000096(A133310(n)))]`
-/

namespace A249838.P13632272479246088189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A000096 (A133310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249838.P13632272479246088189

/-! ## A249838.P5060069496800365470

`record[A249844(A000096(A054531(n+1)))]`
-/

namespace A249838.P5060069496800365470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A000096 (A054531 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249838.P5060069496800365470

/-! ## A249838.P17760935400189699454

`record[A249844(A000096(A164306(n+1)))]`
-/

namespace A249838.P17760935400189699454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A000096 (A164306 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249838.P17760935400189699454

/-! ## A249838.P7647359669640261349

`record[A249844(A000096(A273824(n+1)))]`
-/

namespace A249838.P7647359669640261349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A000096 (A273824 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249838.P7647359669640261349

/-! ## A249838.P4311815279783080419

`record[A249844(A000096(A322826(n+1)))]`
-/

namespace A249838.P4311815279783080419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A000096 (A322826 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249838.P4311815279783080419

/-! ## A249838.P13677988247545767443

`record[A249844(A000096(A336472(n+1)))]`
-/

namespace A249838.P13677988247545767443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A000096 (A336472 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249838.P13677988247545767443

/-!
# A249839: Number of length n+4 0..3 arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249839, there is no canonical definition to state claims against.
-/

/-! ## A249839.P12103368722322952933

`A249844(∑[n+3]+1)`
-/

namespace A249839.P12103368722322952933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A249839.P12103368722322952933

/-!
# A249840: Number of length n+4 0..4 arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249840, there is no canonical definition to state claims against.
-/

/-! ## A249840.P10591359674142093969

`A249844(∑[n+4]+3)`
-/

namespace A249840.P10591359674142093969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A249840.P10591359674142093969

/-!
# A249841: Number of length n+4 0..5 arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249841, there is no canonical definition to state claims against.
-/

/-! ## A249841.P11432091669029775595

`A249844(A046691(n+3))`
-/

namespace A249841.P11432091669029775595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A046691 (n + 3)).toNat

end

end A249841.P11432091669029775595

/-!
# A249842: Number of length n+4 0..6 arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249842, there is no canonical definition to state claims against.
-/

/-! ## A249842.P9957097775639954070

`A249844(A052905(n+3))`
-/

namespace A249842.P9957097775639954070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A052905 (n + 3)).toNat

end

end A249842.P9957097775639954070

/-!
# A249843: Number of length n+4 0..7 arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249843, there is no canonical definition to state claims against.
-/

/-! ## A249843.P15845477973807658176

`A249844(A055999(n+4))`
-/

namespace A249843.P15845477973807658176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A055999 (n + 4)).toNat

end

end A249843.P15845477973807658176

/-!
# A249845: Number of length 1+4 0..n arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249845, the canonical program `A249845.P1112072900992763186` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249845 has offset 1).

The definition of A249845 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A249845.P17311602166502101183

`ogf((10+50x+50x^2+10x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A249845.P17311602166502101183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, 50, 50, 10] [1, -6, 15, -20, 15, -6, 1] n

end

end A249845.P17311602166502101183

namespace A249845

/-- `ogf((10+50x+50x^2+10x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P17311602166502101183.Spec : Prop :=
  ∀ n, P17311602166502101183.a n = A249845 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17311602166502101183.correct : P17311602166502101183.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249845, Nat.add_sub_cancel, A249845.P17311602166502101183.a, A249845.P1112072900992763186.f1, A249845.P1112072900992763186.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A249845

/-! ## A249845.P11161538862246734208

`(n+1)^5+5/2*(n+1)^4+10/3*(n+1)^3+5/2*(n+1)²+2/3*(n+1)`
-/

namespace A249845.P11161538862246734208
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 5 : ℚ) + (5 : ℚ) / 2 * ((n + 1) ^ 4 : ℚ) + (10 : ℚ) / 3 * ((n + 1) ^ 3 : ℚ) + (5 : ℚ) / 2 * ((n + 1) ^ 2 : ℚ) + (2 : ℚ) / 3 * (n + 1 : ℚ)

end

end A249845.P11161538862246734208

namespace A249845

/-- `(n+1)^5+5/2*(n+1)^4+10/3*(n+1)^3+5/2*(n+1)²+2/3*(n+1)` -/
def P11161538862246734208.Spec : Prop :=
  ∀ n, P11161538862246734208.a n = (A249845 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11161538862246734208.correct : P11161538862246734208.Spec := by
  intro n
  simp only [A249845, Nat.add_sub_cancel, A249845.P11161538862246734208.a, A249845.P1112072900992763186.f1, A249845.P1112072900992763186.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A249845

/-! ## A249845.P1112072900992763186

`Δ[C(1+(1+n)², 3)]`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249845

/-- `Δ[C(1+(1+n)², 3)]` -/
def P1112072900992763186.Spec : Prop :=
  ∀ n, P1112072900992763186.a n = A249845 (n + 1)

theorem P1112072900992763186.correct : P1112072900992763186.Spec := by
  intro n
  simp only [A249845, Nat.add_sub_cancel]

end A249845

/-! ## A249845.P18213561467911483615

`∑[10*C((n+1)²+1, 2)]`
-/

namespace A249845.P18213561467911483615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * Nat.choose ((n + 1) ^ 2 + 1) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249845.P18213561467911483615

namespace A249845

/-- `∑[10*C((n+1)²+1, 2)]` -/
def P18213561467911483615.Spec : Prop :=
  ∀ n, (P18213561467911483615.a n : ℤ) = A249845 (n + 1)

end A249845

/-! ## A249845.P7646360135762828270

`abs(Δ[C((n+2)*n+2, 3)])`
-/

namespace A249845.P7646360135762828270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n + 2) * n + 2) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ)|

end

end A249845.P7646360135762828270

namespace A249845

/-- `abs(Δ[C((n+2)*n+2, 3)])` -/
def P7646360135762828270.Spec : Prop :=
  ∀ n, P7646360135762828270.a n = A249845 (n + 1)

end A249845

/-! ## A249845.P6206142418946668032

`10*∑[∑[A005898(n)]]`
-/

namespace A249845.P6206142418946668032
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005898 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A249845.P6206142418946668032

namespace A249845

/-- `10*∑[∑[A005898(n)]]` -/
def P6206142418946668032.Spec : Prop :=
  ∀ n, P6206142418946668032.a n = A249845 (n + 1)

end A249845

/-! ## A249845.P6247103238118783701

`10*A079547(n+2)`
-/

namespace A249845.P6247103238118783701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A079547 (n + 2)

end

end A249845.P6247103238118783701

namespace A249845

/-- `10*A079547(n+2)` -/
def P6247103238118783701.Spec : Prop :=
  ∀ n, P6247103238118783701.a n = A249845 (n + 1)

end A249845

/-! ## A249845.P13301467127278635999

`5*∑[A071253(n+1)]`
-/

namespace A249845.P13301467127278635999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071253 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A249845.P13301467127278635999

namespace A249845

/-- `5*∑[A071253(n+1)]` -/
def P13301467127278635999.Spec : Prop :=
  ∀ n, P13301467127278635999.a n = A249845 (n + 1)

end A249845

/-! ## A249845.P5158730266410610271

`Δ[A000292(n)*A034262(n+1)]`
-/

namespace A249845.P5158730266410610271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n * A034262 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A249845.P5158730266410610271

namespace A249845

/-- `Δ[A000292(n)*A034262(n+1)]` -/
def P5158730266410610271.Spec : Prop :=
  ∀ n, P5158730266410610271.a n = A249845 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5158730266410610271.correct : P5158730266410610271.Spec := by
  intro n
  simp only [A249845, Nat.add_sub_cancel, A249845.P5158730266410610271.f1, A249845.P5158730266410610271.a, A249845.P1112072900992763186.f1, A249845.P1112072900992763186.a, A000292, A000292.P18322089543142633594.a, A034262, A034262.P1986901683698587680.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A249845

/-! ## A249845.P4335567425153101812

`10*∑[A000217((n+1)²)]`
-/

namespace A249845.P4335567425153101812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A249845.P4335567425153101812

namespace A249845

/-- `10*∑[A000217((n+1)²)]` -/
def P4335567425153101812.Spec : Prop :=
  ∀ n, P4335567425153101812.a n = A249845 (n + 1)

end A249845

/-!
# A249846: Number of length 2+4 0..n arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249846, the canonical program `A249846.P9533569125730278398` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249846 has offset 1).

The definition of A249846 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A249846.P9533569125730278398

`ogf((10+128x+324x^2+224x^3+34x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249846

/-- `ogf((10+128x+324x^2+224x^3+34x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P9533569125730278398.Spec : Prop :=
  ∀ n, P9533569125730278398.a n = A249846 (n + 1)

theorem P9533569125730278398.correct : P9533569125730278398.Spec := by
  intro n
  simp only [A249846, Nat.add_sub_cancel]

end A249846

/-! ## A249846.P16292846192425476922

`(n+1)^6+9/5*(n+1)^5+3*(n+1)^4+3*(n+1)^3+(n+1)²+1/5*(n+1)`
-/

namespace A249846.P16292846192425476922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 6 : ℚ) + (9 : ℚ) / 5 * ((n + 1) ^ 5 : ℚ) + (3 * (n + 1) ^ 4 : ℚ) + (3 * (n + 1) ^ 3 : ℚ) + ((n + 1) ^ 2 : ℚ) + (1 : ℚ) / 5 * (n + 1 : ℚ)

end

end A249846.P16292846192425476922

namespace A249846

/-- `(n+1)^6+9/5*(n+1)^5+3*(n+1)^4+3*(n+1)^3+(n+1)²+1/5*(n+1)` -/
def P16292846192425476922.Spec : Prop :=
  ∀ n, P16292846192425476922.a n = (A249846 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16292846192425476922.correct : P16292846192425476922.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249846, Nat.add_sub_cancel, A249846.P16292846192425476922.a, A249846.P9533569125730278398.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A249846

/-! ## A249846.P7206332426473129619

`A249844(∑[n+1]+2)`
-/

namespace A249846.P7206332426473129619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A249846.P7206332426473129619

namespace A249846

/-- `A249844(∑[n+1]+2)` -/
def P7206332426473129619.Spec : Prop :=
  ∀ n, P7206332426473129619.a n = A249846 (n + 1)

end A249846

/-! ## A249846.P15234273647218399597

`record[A249844(A133263(A078898(n)))]`
-/

namespace A249846.P15234273647218399597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A133263 (A078898 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249846.P15234273647218399597

namespace A249846

/-- `record[A249844(A133263(A078898(n)))]` -/
def P15234273647218399597.Spec : Prop :=
  ∀ n, P15234273647218399597.a n = A249846 (n + 1)

end A249846

/-!
# A249847: Number of length 3+4 0..n arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249847, there is no canonical definition to state claims against.
-/

/-! ## A249847.P8135732131875914281

`A249844(∑[n+2]+4)`
-/

namespace A249847.P8135732131875914281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A249847.P8135732131875914281

/-!
# A249848: Number of length 4+4 0..n arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249848, there is no canonical definition to state claims against.
-/

/-! ## A249848.P7507358750694745816

`A249844(A052905(n)+9)`
-/

namespace A249848.P7507358750694745816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A052905 n + 9).toNat

end

end A249848.P7507358750694745816

/-!
# A249849: Number of length 5+4 0..n arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249849, there is no canonical definition to state claims against.
-/

/-! ## A249849.P14975747569447842383

`A249844(A167499(n+3))`
-/

namespace A249849.P14975747569447842383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A167499 (n + 3)).toNat

end

end A249849.P14975747569447842383

/-!
# A249850: Number of length 6+4 0..n arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249850, there is no canonical definition to state claims against.
-/

/-! ## A249850.P8396561585157811902

`A249844(A056115(n)+21)`
-/

namespace A249850.P8396561585157811902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A056115 n + 21).toNat

end

end A249850.P8396561585157811902

/-!
# A249851: Number of length 7+4 0..n arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

The programs for A249851, there is no canonical definition to state claims against.
-/

/-! ## A249851.P12228825384142745318

`A249844(A167499(n+5)+2)`
-/

namespace A249851.P12228825384142745318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249844 (A167499 (n + 5) + 2).toNat

end

end A249851.P12228825384142745318

/-!
# A249852: a(n) is the total number of pentagons on the left or the right of the vertical symmetry axis of a pentagon expansion (vertex to vertex) after n iterations.

The programs for A249852, the canonical program `A249852.P1646210956448613039` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249852 has offset 0).

The definition of A249852 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A249852.P14274873878667703330

`ogf((2x+x^2+x^3+x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))`
-/

namespace A249852.P14274873878667703330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 1, 1, 1] [1, -3, 4, -4, 3, -1] n

end

end A249852.P14274873878667703330

namespace A249852

/-- `ogf((2x+x^2+x^3+x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))` -/
def P14274873878667703330.Spec : Prop :=
  ∀ n, P14274873878667703330.a n = A249852 n

/-- Found by the tactic `generating_function`. -/
theorem P14274873878667703330.correct : P14274873878667703330.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249852, Nat.add_sub_cancel, A249852.P14274873878667703330.a, A249852.P1646210956448613039.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A249852

/-! ## A249852.P1646210956448613039

`3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=7, a(3)=14, a(4)=23`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249852

/-- `3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` -/
def P1646210956448613039.Spec : Prop :=
  ∀ n, P1646210956448613039.a n = A249852 n

theorem P1646210956448613039.correct : P1646210956448613039.Spec := by
  intro n
  simp only [A249852]

end A249852

/-! ## A249852.P10522927792814470756

`ceil((∑[5*n]-n)/2)`
-/

namespace A249852.P10522927792814470756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ) : ℚ) / 2⌉

end

end A249852.P10522927792814470756

namespace A249852

/-- `ceil((∑[5*n]-n)/2)` -/
def P10522927792814470756.Spec : Prop :=
  ∀ n, P10522927792814470756.a n = A249852 n

end A249852

/-! ## A249852.P3319192269221612047

`∑[∑[∑[n]%2]]+n²`
-/

namespace A249852.P3319192269221612047
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2

end

end A249852.P3319192269221612047

namespace A249852

/-- `∑[∑[∑[n]%2]]+n²` -/
def P3319192269221612047.Spec : Prop :=
  ∀ n, (P3319192269221612047.a n : ℤ) = A249852 n

end A249852

/-! ## A249852.P3338181297862996287

`∑[∑[and(1, ∑[n])]]+n²`
-/

namespace A249852.P3338181297862996287
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2

end

end A249852.P3338181297862996287

namespace A249852

/-- `∑[∑[and(1, ∑[n])]]+n²` -/
def P3338181297862996287.Spec : Prop :=
  ∀ n, (P3338181297862996287.a n : ℤ) = A249852 n

end A249852

/-! ## A249852.P11947049274613463110

`floor(C(n+2, 2)/2)+n²`
-/

namespace A249852.P11947049274613463110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 2) 2 : ℚ) / 2⌋ + (n ^ 2 : ℤ)

end

end A249852.P11947049274613463110

namespace A249852

/-- `floor(C(n+2, 2)/2)+n²` -/
def P11947049274613463110.Spec : Prop :=
  ∀ n, P11947049274613463110.a n = A249852 n

end A249852

/-! ## A249852.P15752179027692492724

`∑[2*n]+ceil(C(n, 2)/2)`
-/

namespace A249852.P15752179027692492724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ⌈(Nat.choose n 2 : ℚ) / 2⌉

end

end A249852.P15752179027692492724

namespace A249852

/-- `∑[2*n]+ceil(C(n, 2)/2)` -/
def P15752179027692492724.Spec : Prop :=
  ∀ n, P15752179027692492724.a n = A249852 n

end A249852

/-! ## A249852.P1438153674160260362

`∑[∑[5-a(n-2)]]` with `a(0)=0, a(1)=2, a(2)=3, a(3)=2`
-/

namespace A249852.P1438153674160260362
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3, 2] fun n f2 =>
  5 - f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249852.P1438153674160260362

namespace A249852

/-- `∑[∑[5-a(n-2)]]` -/
def P1438153674160260362.Spec : Prop :=
  ∀ n, P1438153674160260362.a n = A249852 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1438153674160260362.correct : P1438153674160260362.Spec := by
  sequence_tactic Tactics.keepers_merged [A249852] [A249852.P1438153674160260362.f2, A249852.P1438153674160260362.f1, A249852.P1438153674160260362.a, A249852.P1646210956448613039.a] []

end A249852

/-! ## A249852.P5563117458452038857

`∑[ogf((2x+x^2+x^3+x^4)/(1-2x+2x^2-2x^3+x^4))]`
-/

namespace A249852.P5563117458452038857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 1, 1, 1] [1, -2, 2, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249852.P5563117458452038857

namespace A249852

/-- `∑[ogf((2x+x^2+x^3+x^4)/(1-2x+2x^2-2x^3+x^4))]` -/
def P5563117458452038857.Spec : Prop :=
  ∀ n, P5563117458452038857.a n = A249852 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5563117458452038857.correct : P5563117458452038857.Spec := by
  sequence_tactic Tactics.keepers_merged [A249852] [A249852.P5563117458452038857.f1, A249852.P5563117458452038857.a, A249852.P1646210956448613039.a] []

end A249852

/-! ## A249852.P13285307485470597493

`A387355(n)+∑[n]`
-/

namespace A249852.P13285307485470597493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387355 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A249852.P13285307485470597493

namespace A249852

/-- `A387355(n)+∑[n]` -/
def P13285307485470597493.Spec : Prop :=
  ∀ n, P13285307485470597493.a n = A249852 n

end A249852

/-! ## A249852.P11233629483331363584

`floor((A147875(n)+1)/2)`
-/

namespace A249852.P11233629483331363584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A147875 n + 1 : ℚ) / 2⌋

end

end A249852.P11233629483331363584

namespace A249852

/-- `floor((A147875(n)+1)/2)` -/
def P11233629483331363584.Spec : Prop :=
  ∀ n, P11233629483331363584.a n = A249852 n

end A249852

/-! ## A249852.P18114514849963182206

`floor((A116668(n)+n)/2)`
-/

namespace A249852.P18114514849963182206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A116668 n + (n : ℤ) : ℚ) / 2⌋

end

end A249852.P18114514849963182206

namespace A249852

/-- `floor((A116668(n)+n)/2)` -/
def P18114514849963182206.Spec : Prop :=
  ∀ n, P18114514849963182206.a n = A249852 n

end A249852

/-! ## A249852.P11327448634372526155

`floor((A005891(n)-n)/2)`
-/

namespace A249852.P11327448634372526155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005891 n - (n : ℤ) : ℚ) / 2⌋

end

end A249852.P11327448634372526155

namespace A249852

/-- `floor((A005891(n)-n)/2)` -/
def P11327448634372526155.Spec : Prop :=
  ∀ n, P11327448634372526155.a n = A249852 n

end A249852

/-! ## A249852.P13149088634372490693

`A054925(n)+∑[2*n]`
-/

namespace A249852.P13149088634372490693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054925 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A249852.P13149088634372490693

namespace A249852

/-- `A054925(n)+∑[2*n]` -/
def P13149088634372490693.Spec : Prop :=
  ∀ n, P13149088634372490693.a n = A249852 n

end A249852

/-! ## A249852.P13490055247257171350

`A039823(n+1)+n²-1`
-/

namespace A249852.P13490055247257171350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039823 (n + 1) + ((n ^ 2 : ℤ) - 1)

end

end A249852.P13490055247257171350

namespace A249852

/-- `A039823(n+1)+n²-1` -/
def P13490055247257171350.Spec : Prop :=
  ∀ n, P13490055247257171350.a n = A249852 n

end A249852

/-! ## A249852.P7560897488238807651

`A039825(n+1)+n²-2`
-/

namespace A249852.P7560897488238807651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039825 (n + 1) + ((n ^ 2 : ℤ) - 2)

end

end A249852.P7560897488238807651

namespace A249852

/-- `A039825(n+1)+n²-2` -/
def P7560897488238807651.Spec : Prop :=
  ∀ n, P7560897488238807651.a n = A249852 n

end A249852

/-! ## A249852.P5457940037590060112

`∑[A047262(n+1)+n]-n`
-/

namespace A249852.P5457940037590060112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047262 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A249852.P5457940037590060112

namespace A249852

/-- `∑[A047262(n+1)+n]-n` -/
def P5457940037590060112.Spec : Prop :=
  ∀ n, P5457940037590060112.a n = A249852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5457940037590060112.correct : P5457940037590060112.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249852] [A249852.P5457940037590060112.f1, A249852.P5457940037590060112.a, A249852.P1646210956448613039.a] [A047262, A047262.P17301446676815896594.a]

end A249852

/-! ## A249852.P8686419383803436316

`floor(((n+1)²+∑[A086570(n)]+n-1)/4)`
-/

namespace A249852.P8686419383803436316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086570 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((((n + 1) ^ 2 : ℤ) + ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) - 1 : ℤ) : ℚ) / 4⌋

end

end A249852.P8686419383803436316

namespace A249852

/-- `floor(((n+1)²+∑[A086570(n)]+n-1)/4)` -/
def P8686419383803436316.Spec : Prop :=
  ∀ n, P8686419383803436316.a n = A249852 n

end A249852

/-! ## A249852.P3378286885456951190

`A082643(n)+A006578(n)`
-/

namespace A249852.P3378286885456951190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082643 n + A006578 n

end

end A249852.P3378286885456951190

namespace A249852

/-- `A082643(n)+A006578(n)` -/
def P3378286885456951190.Spec : Prop :=
  ∀ n, P3378286885456951190.a n = A249852 n

end A249852

/-! ## A249852.P10302780952685910510

`A281026(n)+A104563(n)`
-/

namespace A249852.P10302780952685910510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281026 n + A104563 n

end

end A249852.P10302780952685910510

namespace A249852

/-- `A281026(n)+A104563(n)` -/
def P10302780952685910510.Spec : Prop :=
  ∀ n, P10302780952685910510.a n = A249852 n

end A249852

/-!
# A249856: Let z = A084937: a(n) = number of odd numbers <= z(n) that are != z(k) for k=1..n-1 and not coprime to z(n-1) and z(n-2).

The programs for A249856, there is no canonical definition to state claims against.
-/

/-! ## A249856.P1739664118732380229

`(A249777(n+1)-A249858(n+1))/2`
-/

namespace A249856.P1739664118732380229
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249777 (n + 1) - A249858 (n + 1) : ℚ) / 2

end

end A249856.P1739664118732380229

/-! ## A249856.P1656328236710636451

`A001281(A249777(n+1)-A249858(n+1))`
-/

namespace A249856.P1656328236710636451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A249777 (n + 1) - A249858 (n + 1)).toNat

end

end A249856.P1656328236710636451

/-! ## A249856.P571805288679635338

`A004525(A249777(n+1)-A249858(n+1))`
-/

namespace A249856.P571805288679635338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A249777 (n + 1) - A249858 (n + 1)).toNat

end

end A249856.P571805288679635338

/-! ## A249856.P8978551509273224636

`A004526(A249777(n+1)-A249858(n+1))`
-/

namespace A249856.P8978551509273224636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A249777 (n + 1) - A249858 (n + 1)).toNat

end

end A249856.P8978551509273224636

/-! ## A249856.P11175505393961353892

`A014682(A249777(n+1)-A249858(n+1))`
-/

namespace A249856.P11175505393961353892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A249777 (n + 1) - A249858 (n + 1)).toNat

end

end A249856.P11175505393961353892

/-! ## A249856.P7834906439522920650

`A100196(A249777(n+1)-A249858(n+1))`
-/

namespace A249856.P7834906439522920650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A249777 (n + 1) - A249858 (n + 1)).toNat

end

end A249856.P7834906439522920650

/-! ## A249856.P14471287186573796708

`A110654(A249777(n+1)-A249858(n+1))`
-/

namespace A249856.P14471287186573796708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A249777 (n + 1) - A249858 (n + 1)).toNat

end

end A249856.P14471287186573796708

/-! ## A249856.P4172777622228064532

`A115118(A249777(n+1)-A249858(n+1))`
-/

namespace A249856.P4172777622228064532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115118 (A249777 (n + 1) - A249858 (n + 1)).toNat

end

end A249856.P4172777622228064532

/-! ## A249856.P11939927126122285623

`A328772(A249777(n+1)-A249858(n+1))`
-/

namespace A249856.P11939927126122285623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328772 (A249777 (n + 1) - A249858 (n + 1)).toNat

end

end A249856.P11939927126122285623

/-! ## A249856.P12685422310878237388

`A001221((A249777(n+1)-A249858(n+1))!)`
-/

namespace A249856.P12685422310878237388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Nat.factorial (A249777 (n + 1) - A249858 (n + 1)).toNat)

end

end A249856.P12685422310878237388

/-!
# A249857: Let z = A084937: a(n) = number of even numbers <= z(n) that are != z(k) for k=1..n-1 and not coprime to z(n-1) and z(n-2).

The programs for A249857, there is no canonical definition to state claims against.
-/

/-! ## A249857.P4478450819745405910

`A249858(n+1)+A249856(n+1)`
-/

namespace A249857.P4478450819745405910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249858 (n + 1) + A249856 (n + 1)

end

end A249857.P4478450819745405910

/-! ## A249857.P14750021547860864428

`A249777(n+1)-A249856(n+1)`
-/

namespace A249857.P14750021547860864428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249777 (n + 1) - A249856 (n + 1)

end

end A249857.P14750021547860864428

/-! ## A249857.P10208643466400841986

`(A249858(n+1)+A249777(n+1))/2`
-/

namespace A249857.P10208643466400841986
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249858 (n + 1) + A249777 (n + 1) : ℚ) / 2

end

end A249857.P10208643466400841986

/-! ## A249857.P8316083890520197318

`A001281(A249858(n+1)+A249777(n+1))`
-/

namespace A249857.P8316083890520197318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A249858 (n + 1) + A249777 (n + 1)).toNat

end

end A249857.P8316083890520197318

/-! ## A249857.P710371086411392760

`A004525(A249858(n+1)+A249777(n+1))`
-/

namespace A249857.P710371086411392760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A249858 (n + 1) + A249777 (n + 1)).toNat

end

end A249857.P710371086411392760

/-! ## A249857.P5520647706822663873

`A004526(A249858(n+1)+A249777(n+1))`
-/

namespace A249857.P5520647706822663873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A249858 (n + 1) + A249777 (n + 1)).toNat

end

end A249857.P5520647706822663873

/-! ## A249857.P6202908154981484557

`A014682(A249858(n+1)+A249777(n+1))`
-/

namespace A249857.P6202908154981484557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A249858 (n + 1) + A249777 (n + 1)).toNat

end

end A249857.P6202908154981484557

/-! ## A249857.P11930211420283665381

`A110654(A249858(n+1)+A249777(n+1))`
-/

namespace A249857.P11930211420283665381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A249858 (n + 1) + A249777 (n + 1)).toNat

end

end A249857.P11930211420283665381

/-! ## A249857.P13818516401642550866

`A000194(A249777(n+1)*A249858(n+1))`
-/

namespace A249857.P13818516401642550866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A249777 (n + 1) * A249858 (n + 1)).toNat

end

end A249857.P13818516401642550866

/-! ## A249857.P15801323760934981697

`A249858(n+1)+A100196(A249777(n+1)-A249858(n+1))`
-/

namespace A249857.P15801323760934981697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249858 (n + 1) + A100196 (A249777 (n + 1) - A249858 (n + 1)).toNat

end

end A249857.P15801323760934981697

/-!
# A249858: a(n) = A249857(n) - A249856(n).

The programs for A249858, there is no canonical definition to state claims against.
-/

/-! ## A249858.P12288802971565346370

`A249857(n+1)-A249856(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A249858.P12288802971565346370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249857 (n + 1) - A249856 (n + 1)

end

end A249858.P12288802971565346370

/-! ## A249858.P3893168601835876152

`A249777(n+1)-2*A249856(n+1)`
-/

namespace A249858.P3893168601835876152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249777 (n + 1) - 2 * A249856 (n + 1)

end

end A249858.P3893168601835876152

/-! ## A249858.P8721404366572128497

`A005843(A249777(n+1)-A249856(n+1))-A249777(n+1)`
-/

namespace A249858.P8721404366572128497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A249777 (n + 1) - A249856 (n + 1)).toNat - A249777 (n + 1)

end

end A249858.P8721404366572128497

/-! ## A249858.P3305247095101612073

`A249777(n+1)-A249856(n+1)-A249856(A028310(n+1))`
-/

namespace A249858.P3305247095101612073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249777 (n + 1) - A249856 (n + 1) - A249856 (A028310 (n + 1)).toNat

end

end A249858.P3305247095101612073

/-! ## A249858.P16871340865077496270

`2*A249857(n+1)-A249777(n+1)`
-/

namespace A249858.P16871340865077496270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A249857 (n + 1) - A249777 (n + 1)

end

end A249858.P16871340865077496270

/-! ## A249858.P17605028205205271769

`A005843(A249857(n+1))-A249777(n+1)`
-/

namespace A249858.P17605028205205271769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A249857 (n + 1)).toNat - A249777 (n + 1)

end

end A249858.P17605028205205271769

/-!
# A249859: Least common multiple of n + 2 and n - 2.

The programs for A249859, the canonical program `A249859.P1893648837549109379` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249859 has offset 1).

The definition of A249859 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A249859.P1893648837549109379

`lcm(n-1, n+3)`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249859

/-- `lcm(n-1, n+3)` -/
def P1893648837549109379.Spec : Prop :=
  ∀ n, (P1893648837549109379.a n : ℤ) = A249859 (n + 1)

theorem P1893648837549109379.correct : P1893648837549109379.Spec := by
  intro n
  simp only [A249859, Nat.add_sub_cancel]

end A249859

/-! ## A249859.P14508985991119695623

`ogf((3+5x^2+6x^3+12x^4+8x^5+30x^6+12x^7+23x^8-3x^10-2x^11-6x^12)/(1-3x^4+3x^8-x^12))`
-/

namespace A249859.P14508985991119695623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, 5, 6, 12, 8, 30, 12, 23, 0, -3, -2, -6] [1, 0, 0, 0, -3, 0, 0, 0, 3, 0, 0, 0, -1] n

end

end A249859.P14508985991119695623

namespace A249859

/-- `ogf((3+5x^2+6x^3+12x^4+8x^5+30x^6+12x^7+23x^8-3x^10-2x^11-6x^12)/(1-3x^4+3x^8-x^12))` -/
def P14508985991119695623.Spec : Prop :=
  ∀ n, P14508985991119695623.a n = A249859 (n + 1)

end A249859

/-! ## A249859.P14515757135107209600

`abs((n-1)*(n+3)/gcd(4, 1-n))`
-/

namespace A249859.P14515757135107209600
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |((n : ℤ) - 1 : ℚ) * ((n + 3 : ℚ) / (Int.gcd 4 (1 - (n : ℤ)) : ℚ))|

end

end A249859.P14515757135107209600

namespace A249859

/-- `abs((n-1)*(n+3)/gcd(4, 1-n))` -/
def P14515757135107209600.Spec : Prop :=
  ∀ n, P14515757135107209600.a n = (A249859 (n + 1) : ℚ)

end A249859

/-! ## A249859.P1606784234776512369

`sqrt(lcm((1-n)², (2*n-(n-3))²))`
-/

namespace A249859.P1606784234776512369
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Int.lcm ((1 - (n : ℤ)) ^ 2) (((2 * n : ℤ) - ((n : ℤ) - 3)) ^ 2) : ℝ)

end

end A249859.P1606784234776512369

namespace A249859

/-- `sqrt(lcm((1-n)², (2*n-(n-3))²))` -/
def P1606784234776512369.Spec : Prop :=
  ∀ n, P1606784234776512369.a n = (A249859 (n + 1) : ℝ)

end A249859

/-! ## A249859.P2442094123334342272

`abs((n-1)*A060819(n+3))`
-/

namespace A249859.P2442094123334342272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((n : ℤ) - 1) * A060819 (n + 3)|

end

end A249859.P2442094123334342272

namespace A249859

/-- `abs((n-1)*A060819(n+3))` -/
def P2442094123334342272.Spec : Prop :=
  ∀ n, P2442094123334342272.a n = A249859 (n + 1)

end A249859

/-! ## A249859.P10740135066750390958

`abs(A023443(n))*A060819(n+3)`
-/

namespace A249859.P10740135066750390958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A023443 n| * A060819 (n + 3)

end

end A249859.P10740135066750390958

namespace A249859

/-- `abs(A023443(n))*A060819(n+3)` -/
def P10740135066750390958.Spec : Prop :=
  ∀ n, P10740135066750390958.a n = A249859 (n + 1)

end A249859

/-! ## A249859.P67559563085813581

`A277384(2*(n+1))/2`
-/

namespace A249859.P67559563085813581
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277384 (2 * (n + 1)) : ℚ) / 2

end

end A249859.P67559563085813581

namespace A249859

/-- `A277384(2*(n+1))/2` -/
def P67559563085813581.Spec : Prop :=
  ∀ n, P67559563085813581.a n = (A249859 (n + 1) : ℚ)

end A249859

/-! ## A249859.P9411619041334898011

`A014682(lcm(2*(1-n), A020739(n)))`
-/

namespace A249859.P9411619041334898011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (Int.lcm (2 * (1 - (n : ℤ))) (A020739 n))

end

end A249859.P9411619041334898011

namespace A249859

/-- `A014682(lcm(2*(1-n), A020739(n)))` -/
def P9411619041334898011.Spec : Prop :=
  ∀ n, P9411619041334898011.a n = A249859 (n + 1)

end A249859

/-! ## A249859.P13789125744705222103

`gcd(2, n+1)*A231190(2*(n+1)²)`
-/

namespace A249859.P13789125744705222103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (n + 1) : ℤ) * A231190 (2 * (n + 1) ^ 2)

end

end A249859.P13789125744705222103

namespace A249859

/-- `gcd(2, n+1)*A231190(2*(n+1)²)` -/
def P13789125744705222103.Spec : Prop :=
  ∀ n, P13789125744705222103.a n = A249859 (n + 1)

end A249859

/-!
# A249860: a(n) = Least common multiple of n + 3 and n - 3.

The programs for A249860, the canonical program `A249860.P13048001709271316650` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249860 has offset 1).

The definition of A249860 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A249860.P13048001709271316650

`lcm(n+4, n-2)`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249860

/-- `lcm(n+4, n-2)` -/
def P13048001709271316650.Spec : Prop :=
  ∀ n, (P13048001709271316650.a n : ℤ) = A249860 (n + 1)

theorem P13048001709271316650.correct : P13048001709271316650.Spec := by
  intro n
  simp only [A249860, Nat.add_sub_cancel]

end A249860

/-! ## A249860.P4457387430587764709

`abs(2-n)*A060789(n+4)`
-/

namespace A249860.P4457387430587764709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (n : ℤ)| * A060789 (n + 4)

end

end A249860.P4457387430587764709

namespace A249860

/-- `abs(2-n)*A060789(n+4)` -/
def P4457387430587764709.Spec : Prop :=
  ∀ n, P4457387430587764709.a n = A249860 (n + 1)

end A249860

/-! ## A249860.P13358377448488435679

`abs(A022958(n)*A060789(A020705(n)))`
-/

namespace A249860.P13358377448488435679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A022958 n * A060789 (A020705 n).toNat|

end

end A249860.P13358377448488435679

namespace A249860

/-- `abs(A022958(n)*A060789(A020705(n)))` -/
def P13358377448488435679.Spec : Prop :=
  ∀ n, P13358377448488435679.a n = A249860 (n + 1)

end A249860

/-!
# A249861: a(n) are values of k that yield "record-breaking" integer sequence lengths for the recursion: b(i) = 3*(b(i-1) + b(i-2))/2, with b(0) = 1 and b(1) = k.

The programs for A249861, there is no canonical definition to state claims against.
-/

/-! ## A249861.P2760755266433670053

`∑[A053644(A077207(n+1))]`
-/

namespace A249861.P2760755266433670053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053644 (A077207 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249861.P2760755266433670053

/-! ## A249861.P2564765202070296380

`∑[record[A006519(A003259(n+1))]]`
-/

namespace A249861.P2564765202070296380
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A003259 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249861.P2564765202070296380

/-! ## A249861.P14508823707082340763

`∑[record[A060632(A048208(n+1))]]`
-/

namespace A249861.P14508823707082340763
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 (A048208 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249861.P14508823707082340763

/-! ## A249861.P1066197395905514388

`∑[record[A006519(A190434(n+1))]]`
-/

namespace A249861.P1066197395905514388
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A190434 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A249861.P1066197395905514388

/-!
# A249862: A special solution of X(n)^2 - 280*Y(n)^2 = 3^(2*n), n >= 0; here the X member.

The programs for A249862, the canonical program `A249862.P5440171634213479569` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249862 has offset 0).

The definition of A249862 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A249862.P13992612843774586572

`ogf((1-17x)/(1-34x+9x^2))`
-/

namespace A249862.P13992612843774586572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -17] [1, -34, 9] n

end

end A249862.P13992612843774586572

namespace A249862

/-- `ogf((1-17x)/(1-34x+9x^2))` -/
def P13992612843774586572.Spec : Prop :=
  ∀ n, P13992612843774586572.a n = A249862 n

/-- Found by the tactic `generating_function`. -/
theorem P13992612843774586572.correct : P13992612843774586572.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249862, Nat.add_sub_cancel, A249862.P13992612843774586572.a, A249862.P5440171634213479569.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A249862

/-! ## A249862.P5440171634213479569

`34*a(n-1)-9*a(n-2)` with `a(0)=1, a(1)=17`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249862

/-- `34*a(n-1)-9*a(n-2)` -/
def P5440171634213479569.Spec : Prop :=
  ∀ n, P5440171634213479569.a n = A249862 n

theorem P5440171634213479569.correct : P5440171634213479569.Spec := by
  intro n
  simp only [A249862]

end A249862

/-! ## A249862.P12209784647143966505

`A249457(n)/5-A000244(n)`
-/

namespace A249862.P12209784647143966505
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249457 n : ℚ) / 5 - (A000244 n : ℚ)

end

end A249862.P12209784647143966505

namespace A249862

/-- `A249457(n)/5-A000244(n)` -/
def P12209784647143966505.Spec : Prop :=
  ∀ n, P12209784647143966505.a n = (A249862 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12209784647143966505.correct : P12209784647143966505.Spec := by
  intro n
  simp only [A249862, Nat.add_sub_cancel, A249862.P12209784647143966505.a, A249862.P5440171634213479569.a, A000244, A000244.P17162167222172810417.a, A249457, A249457.P4380148840988544029.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249862

/-! ## A249862.P3865994757257430403

`sqrt(A249457(2*n)/10)`
-/

namespace A249862.P3865994757257430403
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A249457 (2 * n) : ℚ) / 10 : ℝ)

end

end A249862.P3865994757257430403

namespace A249862

/-- `sqrt(A249457(2*n)/10)` -/
def P3865994757257430403.Spec : Prop :=
  ∀ n, P3865994757257430403.a n = (A249862 n : ℝ)

end A249862

/-!
# A249863: Chebyshev S polynomial (A049310) evaluated at x = 26/7 and multiplied by powers of 7 (A000420).

The programs for A249863, the canonical program `A249863.P16675470331352812464` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249863 has offset 0).

The definition of A249863 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A249863.P416203843542371137

`ogf(1/(1-26x+49x^2))`
-/

namespace A249863.P416203843542371137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -26, 49] n

end

end A249863.P416203843542371137

namespace A249863

/-- `ogf(1/(1-26x+49x^2))` -/
def P416203843542371137.Spec : Prop :=
  ∀ n, P416203843542371137.a n = A249863 n

/-- Found by the tactic `generating_function`. -/
theorem P416203843542371137.correct : P416203843542371137.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249863, Nat.add_sub_cancel, A249863.P416203843542371137.a, A249863.P16675470331352812464.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A249863

/-! ## A249863.P16675470331352812464

`26*a(n-1)-49*a(n-2)` with `a(0)=1, a(1)=26`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249863

/-- `26*a(n-1)-49*a(n-2)` -/
def P16675470331352812464.Spec : Prop :=
  ∀ n, P16675470331352812464.a n = A249863 n

theorem P16675470331352812464.correct : P16675470331352812464.Spec := by
  intro n
  simp only [A249863]

end A249863

/-! ## A249863.P15856165875799859630

`A249864(n)+13*a(n-1)` with `a(0)=1`
-/

namespace A249863.P15856165875799859630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A249864 n + 13 * a (n - 1)

end

end A249863.P15856165875799859630

namespace A249863

/-- `A249864(n)+13*a(n-1)` -/
def P15856165875799859630.Spec : Prop :=
  ∀ n, P15856165875799859630.a n = A249863 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15856165875799859630.correct : P15856165875799859630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A249863] [A249863.P15856165875799859630.a, A249863.P16675470331352812464.a] [A249864, A249864.P2043006508386548561.a]

end A249863

/-!
# A249864: A special solution of X(n)^2 - 120*Y(n)^2 = 7^(2*n), n >= 0. The present sequence gives the X values.

The programs for A249864, the canonical program `A249864.P2043006508386548561` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249864 has offset 0).

The definition of A249864 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A249864.P3519468205212574056

`ogf((1-13x)/(1-26x+49x^2))`
-/

namespace A249864.P3519468205212574056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -13] [1, -26, 49] n

end

end A249864.P3519468205212574056

namespace A249864

/-- `ogf((1-13x)/(1-26x+49x^2))` -/
def P3519468205212574056.Spec : Prop :=
  ∀ n, P3519468205212574056.a n = A249864 n

/-- Found by the tactic `generating_function`. -/
theorem P3519468205212574056.correct : P3519468205212574056.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A249864, Nat.add_sub_cancel, A249864.P3519468205212574056.a, A249864.P2043006508386548561.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A249864

/-! ## A249864.P2043006508386548561

`26*a(n-1)-49*a(n-2)` with `a(0)=1, a(1)=13`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249864

/-- `26*a(n-1)-49*a(n-2)` -/
def P2043006508386548561.Spec : Prop :=
  ∀ n, P2043006508386548561.a n = A249864 n

theorem P2043006508386548561.correct : P2043006508386548561.Spec := by
  intro n
  simp only [A249864]

end A249864

/-! ## A249864.P17919147685750388459

`A249458(n)/5-A000420(n)`
-/

namespace A249864.P17919147685750388459
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249458 n : ℚ) / 5 - (A000420 n : ℚ)

end

end A249864.P17919147685750388459

namespace A249864

/-- `A249458(n)/5-A000420(n)` -/
def P17919147685750388459.Spec : Prop :=
  ∀ n, P17919147685750388459.a n = (A249864 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17919147685750388459.correct : P17919147685750388459.Spec := by
  intro n
  simp only [A249864, Nat.add_sub_cancel, A249864.P17919147685750388459.a, A249864.P2043006508386548561.a, A000420, A000420.P3695589171832359676.a, A249458, A249458.P10090392725250684682.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249864

/-! ## A249864.P3829696695773377749

`(A249458(n)-A193577(n))/5`
-/

namespace A249864.P3829696695773377749
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249458 n - A193577 n : ℚ) / 5

end

end A249864.P3829696695773377749

namespace A249864

/-- `(A249458(n)-A193577(n))/5` -/
def P3829696695773377749.Spec : Prop :=
  ∀ n, P3829696695773377749.a n = (A249864 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3829696695773377749.correct : P3829696695773377749.Spec := by
  intro n
  simp only [A249864, Nat.add_sub_cancel, A249864.P3829696695773377749.a, A249864.P2043006508386548561.a, A193577, A193577.P11660969655800786122.a, A249458, A249458.P10090392725250684682.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A249864

/-!
# A249865: Characteristic array for odd divisors of n, n >= 1 (with rows ending in a 1).

The programs for A249865, there is no canonical definition to state claims against.
-/

/-! ## A249865.P2001500961333574280

`A341603(A103609(n+1)%A321352(n+5))`
-/

namespace A249865.P2001500961333574280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341603 (Int.tmod (A103609 (n + 1)) (A321352 (n + 5))).toNat

end

end A249865.P2001500961333574280

/-! ## A249865.P17608995720786962650

`A035263(∑[A269860(n+1)²*A000002(n+1)])`
-/

namespace A249865.P17608995720786962650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269860 (n + 1) ^ 2 * A000002 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035263 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A249865.P17608995720786962650

/-! ## A249865.P14346531103478871485

`and(A163100(n+1), A374748(A326463(n)))`
-/

namespace A249865.P14346531103478871485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A163100 (n + 1)) (A374748 (A326463 n).toNat)

end

end A249865.P14346531103478871485

/-! ## A249865.P4688275098357218702

`A054431(n*A328572(3*(n+1))+1)`
-/

namespace A249865.P4688275098357218702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054431 ((n : ℤ) * A328572 (3 * (n + 1)) + 1).toNat

end

end A249865.P4688275098357218702

/-! ## A249865.P3407370828433140933

`A110353(A272919(n+1))%2`
-/

namespace A249865.P3407370828433140933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A110353 (A272919 (n + 1)).toNat) 2

end

end A249865.P3407370828433140933

/-!
# A249866: Characteristic triangle for primitive Pythagorean triples.

The programs for A249866, the canonical program `A249866.P2760361692551330954` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249866 has offset 2).

The definition of A249866 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A249866.P14043099649463230982

`lcm(A323378(1+n), A369736(n))`
-/

namespace A249866.P14043099649463230982
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A323378 (1 + n)) (A369736 n)

end

end A249866.P14043099649463230982

namespace A249866

/-- `lcm(A323378(1+n), A369736(n))` -/
def P14043099649463230982.Spec : Prop :=
  ∀ n, (P14043099649463230982.a n : ℤ) = A249866 (n + 2)

end A249866

/-! ## A249866.P2760361692551330954

`and(A054431(n+1), A073216(n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A249866

/-- `and(A054431(n+1), A073216(n))` -/
def P2760361692551330954.Spec : Prop :=
  ∀ n, P2760361692551330954.a n = A249866 (n + 2)

theorem P2760361692551330954.correct : P2760361692551330954.Spec := by
  intro n
  simp only [A249866, Nat.add_sub_cancel]

end A249866

/-! ## A249866.P17621519884728013173

`and(A054431(n+1), A082233(n))`
-/

namespace A249866.P17621519884728013173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A082233 n)

end

end A249866.P17621519884728013173

namespace A249866

/-- `and(A054431(n+1), A082233(n))` -/
def P17621519884728013173.Spec : Prop :=
  ∀ n, P17621519884728013173.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P11291363727427784914

`and(A054431(n+1), A101447(n))`
-/

namespace A249866.P11291363727427784914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A101447 n)

end

end A249866.P11291363727427784914

namespace A249866

/-- `and(A054431(n+1), A101447(n))` -/
def P11291363727427784914.Spec : Prop :=
  ∀ n, P11291363727427784914.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P11981493011892079964

`and(A054431(n+1), A101492(n))`
-/

namespace A249866.P11981493011892079964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A101492 n)

end

end A249866.P11981493011892079964

namespace A249866

/-- `and(A054431(n+1), A101492(n))` -/
def P11981493011892079964.Spec : Prop :=
  ∀ n, P11981493011892079964.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P924424614342397140

`and(A054431(n+1), A101493(n))`
-/

namespace A249866.P924424614342397140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A101493 n)

end

end A249866.P924424614342397140

namespace A249866

/-- `and(A054431(n+1), A101493(n))` -/
def P924424614342397140.Spec : Prop :=
  ∀ n, P924424614342397140.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P15216303944598744262

`and(A054431(n+1), A101603(n))`
-/

namespace A249866.P15216303944598744262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A101603 n)

end

end A249866.P15216303944598744262

namespace A249866

/-- `and(A054431(n+1), A101603(n))` -/
def P15216303944598744262.Spec : Prop :=
  ∀ n, P15216303944598744262.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P9779767061026163542

`and(A054431(n+1), A103217(n))`
-/

namespace A249866.P9779767061026163542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A103217 n)

end

end A249866.P9779767061026163542

namespace A249866

/-- `and(A054431(n+1), A103217(n))` -/
def P9779767061026163542.Spec : Prop :=
  ∀ n, P9779767061026163542.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P8497090841030475548

`and(A054431(n+1), A103218(n))`
-/

namespace A249866.P8497090841030475548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A103218 n)

end

end A249866.P8497090841030475548

namespace A249866

/-- `and(A054431(n+1), A103218(n))` -/
def P8497090841030475548.Spec : Prop :=
  ∀ n, P8497090841030475548.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P11342246877735393059

`and(A054431(n+1), A103219(n))`
-/

namespace A249866.P11342246877735393059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A103219 n)

end

end A249866.P11342246877735393059

namespace A249866

/-- `and(A054431(n+1), A103219(n))` -/
def P11342246877735393059.Spec : Prop :=
  ∀ n, P11342246877735393059.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P5838712696047779783

`and(A054431(n+1), A104571(n))`
-/

namespace A249866.P5838712696047779783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A104571 n)

end

end A249866.P5838712696047779783

namespace A249866

/-- `and(A054431(n+1), A104571(n))` -/
def P5838712696047779783.Spec : Prop :=
  ∀ n, P5838712696047779783.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P2642490102791712256

`and(A054431(n+1), A112743(n))`
-/

namespace A249866.P2642490102791712256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A112743 n)

end

end A249866.P2642490102791712256

namespace A249866

/-- `and(A054431(n+1), A112743(n))` -/
def P2642490102791712256.Spec : Prop :=
  ∀ n, P2642490102791712256.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P15119857559568691818

`and(A054431(n+1), A131087(n))`
-/

namespace A249866.P15119857559568691818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A131087 n)

end

end A249866.P15119857559568691818

namespace A249866

/-- `and(A054431(n+1), A131087(n))` -/
def P15119857559568691818.Spec : Prop :=
  ∀ n, P15119857559568691818.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P3938040900267895437

`A054431(n+1)*A128174(n+1)`
-/

namespace A249866.P3938040900267895437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054431 (n + 1) * A128174 (n + 1)

end

end A249866.P3938040900267895437

namespace A249866

/-- `A054431(n+1)*A128174(n+1)` -/
def P3938040900267895437.Spec : Prop :=
  ∀ n, P3938040900267895437.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P4043605406772699799

`and(A054431(n+1), A057105(n+1))`
-/

namespace A249866.P4043605406772699799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A057105 (n + 1))

end

end A249866.P4043605406772699799

namespace A249866

/-- `and(A054431(n+1), A057105(n+1))` -/
def P4043605406772699799.Spec : Prop :=
  ∀ n, P4043605406772699799.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P10013583926956523396

`and(A054431(n+1), A078298(n))`
-/

namespace A249866.P10013583926956523396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054431 (n + 1)) (A078298 n)

end

end A249866.P10013583926956523396

namespace A249866

/-- `and(A054431(n+1), A078298(n))` -/
def P10013583926956523396.Spec : Prop :=
  ∀ n, P10013583926956523396.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P4304205186832318038

`A222946(2+n)%2`
-/

namespace A249866.P4304205186832318038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A222946 (2 + n)) 2

end

end A249866.P4304205186832318038

namespace A249866

/-- `A222946(2+n)%2` -/
def P4304205186832318038.Spec : Prop :=
  ∀ n, P4304205186832318038.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P3055330074139098944

`and(1, A222946(n+2))`
-/

namespace A249866.P3055330074139098944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A222946 (n + 2))

end

end A249866.P3055330074139098944

namespace A249866

/-- `and(1, A222946(n+2))` -/
def P3055330074139098944.Spec : Prop :=
  ∀ n, P3055330074139098944.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P16011618904372344356

`A354354(A222946(n+2))`
-/

namespace A249866.P16011618904372344356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354354 (A222946 (n + 2)).toNat

end

end A249866.P16011618904372344356

namespace A249866

/-- `A354354(A222946(n+2))` -/
def P16011618904372344356.Spec : Prop :=
  ∀ n, P16011618904372344356.a n = A249866 (n + 2)

end A249866

/-! ## A249866.P1762767169108714223

`A052409(A222946(n+2)+1)`
-/

namespace A249866.P1762767169108714223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (A222946 (n + 2) + 1).toNat

end

end A249866.P1762767169108714223

namespace A249866

/-- `A052409(A222946(n+2)+1)` -/
def P1762767169108714223.Spec : Prop :=
  ∀ n, P1762767169108714223.a n = A249866 (n + 2)

end A249866

/-!
# A249867: Number of days between prime dates in a non-leap year; starting with Feb 2 and ending with Feb 2 in the following year.

The programs for A249867, there is no canonical definition to state claims against.
-/

/-! ## A249867.P12606419397515556192

`gcd(A076984(A093788(n+1)), A338286(n))`
-/

namespace A249867.P12606419397515556192
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A076984 (A093788 (n + 1)).toNat) (A338286 n)

end

end A249867.P12606419397515556192

/-!
# A249868: Number of days between prime dates in a leap year; starting with Feb 2 and ending with Feb 2 in the following year.

The programs for A249868, there is no canonical definition to state claims against.
-/

/-! ## A249868.P2600194731022068465

`A249867(A349315(n)+9)`
-/

namespace A249868.P2600194731022068465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249867 (A349315 n + 9).toNat

end

end A249868.P2600194731022068465

/-! ## A249868.P2608339885554929513

`A001223(A263131(n)^A040790(n))`
-/

namespace A249868.P2608339885554929513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (SequenceMachineLib.roundAway ((A263131 n : ℚ) ^ (A040790 n : ℤ))).toNat

end

end A249868.P2608339885554929513

/-! ## A249868.P2440535746830969157

`A075526(A263131(n)^A040790(n))`
-/

namespace A249868.P2440535746830969157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 (SequenceMachineLib.roundAway ((A263131 n : ℚ) ^ (A040790 n : ℤ))).toNat

end

end A249868.P2440535746830969157

/-!
# A249869: Triangle giving the area of primitive Pythagorean triangles, with zero entries for non-primitive triangles.

The programs for A249869, there is no canonical definition to state claims against.
-/

/-! ## A249869.P15936324865989836945

`6*A258150(n+2)`
-/

namespace A249869.P15936324865989836945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A258150 (n + 2)

end

end A249869.P15936324865989836945

/-! ## A249869.P1544655042569214872

`(col(n)+1)*A278712(n+2)`
-/

namespace A249869.P1544655042569214872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * A278712 (n + 2)

end

end A249869.P1544655042569214872

/-! ## A249869.P9639681896866585499

`A008588(A258150(2+n))`
-/

namespace A249869.P9639681896866585499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 (A258150 (2 + n)).toNat

end

end A249869.P9639681896866585499

/-! ## A249869.P13997384687927017860

`A134199(n)*A278712(n+2)`
-/

namespace A249869.P13997384687927017860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134199 n * A278712 (n + 2)

end

end A249869.P13997384687927017860

/-! ## A249869.P34067810537373388

`A002260(n+1)*A278712(n+2)`
-/

namespace A249869.P34067810537373388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A278712 (n + 2)

end

end A249869.P34067810537373388

/-! ## A249869.P4116880283118029007

`(A002262(n)+1)*A278712(n+2)`
-/

namespace A249869.P4116880283118029007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A278712 (n + 2)

end

end A249869.P4116880283118029007

/-! ## A249869.P3901436244047591816

`A112544(n+1)*A278712(n+2)`
-/

namespace A249869.P3901436244047591816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112544 (n + 1) * A278712 (n + 2)

end

end A249869.P3901436244047591816

/-! ## A249869.P2112355248489897473

`A123275(n+1)*A278712(n+2)`
-/

namespace A249869.P2112355248489897473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123275 (n + 1) * A278712 (n + 2)

end

end A249869.P2112355248489897473

/-! ## A249869.P1331941519964255010

`A128179(n+1)*A278712(n+2)`
-/

namespace A249869.P1331941519964255010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128179 (n + 1) * A278712 (n + 2)

end

end A249869.P1331941519964255010

/-! ## A249869.P14589087666369675839

`A128221(n+1)*A278712(n+2)`
-/

namespace A249869.P14589087666369675839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128221 (n + 1) * A278712 (n + 2)

end

end A249869.P14589087666369675839

/-!
# A249871: Irrational parts of the Q(sqrt(3)) integers giving the square of the radii for lattice point circles for the Archimedean tiling (3,4,6,4).

The programs for A249871, there is no canonical definition to state claims against.
-/

/-! ## A249871.P48665560181872101

`A087624(lcm(A318795(n+1), A369992(n)))`
-/

namespace A249871.P48665560181872101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087624 (Int.lcm (A318795 (n + 1)) (A369992 n))

end

end A249871.P48665560181872101

/-! ## A249871.P4618934832909691506

`A328615(A001511(n+1)*A332281(3*n+1))`
-/

namespace A249871.P4618934832909691506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328615 (A001511 (n + 1) * A332281 (3 * n + 1)).toNat

end

end A249871.P4618934832909691506

/-!
# A249872: Number of iterations to reach a final state for an n X n lattice of sandpiles on a torus according to rules specified in the comment section.

The programs for A249872, there is no canonical definition to state claims against.
-/

/-! ## A249872.P18392102274247982999

`A293452(∑[1+n])`
-/

namespace A249872.P18392102274247982999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293452 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A249872.P18392102274247982999

/-! ## A249872.P2408268618992132011

`record[A293452(A260220(n))]`
-/

namespace A249872.P2408268618992132011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293452 (A260220 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249872.P2408268618992132011

/-! ## A249872.P15843911775382103067

`record[A293452(A038722(n+1))]`
-/

namespace A249872.P15843911775382103067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293452 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249872.P15843911775382103067

/-! ## A249872.P12799086991367183103

`record[A293452(A066182(n+1))]`
-/

namespace A249872.P12799086991367183103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293452 (A066182 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249872.P12799086991367183103

/-! ## A249872.P5425278789632412401

`record[A293452(n+1)/A009001(A292564(n))]`
-/

namespace A249872.P5425278789632412401
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293452 (n + 1) : ℚ) / (A009001 (A292564 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249872.P5425278789632412401

/-!
# A249873: In decimal representation: replace each even positioned digit with the digit sum of its double.

The programs for A249873, there is no canonical definition to state claims against.
-/

/-! ## A249873.P12049114441950343509

`A169910(A169932(n))+A010879(n)`
-/

namespace A249873.P12049114441950343509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169910 (A169932 n).toNat + A010879 n

end

end A249873.P12049114441950343509

/-! ## A249873.P16394558387139473747

`A169932(A169910(n))+A010879(n)`
-/

namespace A249873.P16394558387139473747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169932 (A169910 n).toNat + A010879 n

end

end A249873.P16394558387139473747

/-! ## A249873.P3390177413619587042

`A118761(n+1)%(A118760(2*n+1)+1)`
-/

namespace A249873.P3390177413619587042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A118761 (n + 1)) (A118760 (2 * n + 1) + 1)

end

end A249873.P3390177413619587042

/-!
# A249875: Numbers that are exactly halfway between the nearest square and the nearest power of 2.

The programs for A249875, there is no canonical definition to state claims against.
-/

/-! ## A249875.P10433856642705050118

`A101880(n)+record[p?[A260876(2*(n+1))]]`
-/

namespace A249875.P10433856642705050118
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260876 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101880 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249875.P10433856642705050118

/-!
# A249876: Pseudo-lucky numbers.

The programs for A249876, there is no canonical definition to state claims against.
-/

/-! ## A249876.P7587736804410441816

`A382019(A099204(n+1))`
-/

namespace A249876.P7587736804410441816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382019 (A099204 (n + 1)).toNat

end

end A249876.P7587736804410441816

/-! ## A249876.P592840460438714815

`eq[n%2, A020985(A323093(n))]`
-/

namespace A249876.P592840460438714815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 (A323093 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A249876.P592840460438714815

/-! ## A249876.P9777642574660363625

`eq[A000035(n), A020985(A323093(n))]`
-/

namespace A249876.P9777642574660363625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 (A323093 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A249876.P9777642574660363625

/-! ## A249876.P16312777976020192088

`eq[A000034(n+1), A020985(A323093(n))]`
-/

namespace A249876.P16312777976020192088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 (A323093 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A249876.P16312777976020192088

/-!
# A249877: Number of length n+6 0..2 arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249877, there is no canonical definition to state claims against.
-/

/-! ## A249877.P8649610870171970493

`A249883(∑[n+2])`
-/

namespace A249877.P8649610870171970493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A249877.P8649610870171970493

/-! ## A249877.P5927940562940054514

`record[A249883(A000096(A133310(n)))]`
-/

namespace A249877.P5927940562940054514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A000096 (A133310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249877.P5927940562940054514

/-! ## A249877.P15425066993936264038

`record[A249883(A000096(A304745(n)))]`
-/

namespace A249877.P15425066993936264038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A000096 (A304745 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249877.P15425066993936264038

/-! ## A249877.P2610461638909680033

`record[A249883(A000096(A002260(n+1)))]`
-/

namespace A249877.P2610461638909680033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A000096 (A002260 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249877.P2610461638909680033

/-! ## A249877.P7830687237760264787

`record[A249883(A000096(A003963(n+1)))]`
-/

namespace A249877.P7830687237760264787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A000096 (A003963 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249877.P7830687237760264787

/-!
# A249878: Number of length n+6 0..3 arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249878, there is no canonical definition to state claims against.
-/

/-! ## A249878.P9584359847449927387

`A249883(∑[n+3]+1)`
-/

namespace A249878.P9584359847449927387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A249878.P9584359847449927387

/-!
# A249879: Number of length n+6 0..4 arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249879, there is no canonical definition to state claims against.
-/

/-! ## A249879.P4140431064695776542

`A249883(A141214(n+1))`
-/

namespace A249879.P4140431064695776542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A141214 (n + 1)).toNat

end

end A249879.P4140431064695776542

/-!
# A249880: Number of length n+6 0..5 arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249880, there is no canonical definition to state claims against.
-/

/-! ## A249880.P4219070601053304940

`A249883(A046691(n+3))`
-/

namespace A249880.P4219070601053304940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A046691 (n + 3)).toNat

end

end A249880.P4219070601053304940

/-!
# A249881: Number of length n+6 0..6 arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249881, there is no canonical definition to state claims against.
-/

/-! ## A249881.P12833498973606541932

`A249883(A052905(n+3))`
-/

namespace A249881.P12833498973606541932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A052905 (n + 3)).toNat

end

end A249881.P12833498973606541932

/-!
# A249882: Number of length n+6 0..7 arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249882, there is no canonical definition to state claims against.
-/

/-! ## A249882.P3942214374418990883

`A249883(A055999(n+4))`
-/

namespace A249882.P3942214374418990883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A055999 (n + 4)).toNat

end

end A249882.P3942214374418990883

/-!
# A249884: Number of length 1+6 0..n arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249884, there is no canonical definition to state claims against.
-/

/-! ## A249884.P3907666916915826888

`A249883(∑[n]+1)`
-/

namespace A249884.P3907666916915826888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A249884.P3907666916915826888

/-! ## A249884.P3839297510766696531

`record[A249883(A249742(n+1))]`
-/

namespace A249884.P3839297510766696531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A249742 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249884.P3839297510766696531

/-! ## A249884.P15172181672113974951

`record[A010054(n)*A249883(n+1)]`
-/

namespace A249884.P15172181672113974951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A249883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249884.P15172181672113974951

/-! ## A249884.P12938174434326986431

`record[A249883(n+1)/A008518(n)]`
-/

namespace A249884.P12938174434326986431
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249883 (n + 1) : ℚ) / (A008518 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249884.P12938174434326986431

/-!
# A249885: Number of length 2+6 0..n arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249885, there is no canonical definition to state claims against.
-/

/-! ## A249885.P15314767519268999966

`A249883(∑[n+1]+2)`
-/

namespace A249885.P15314767519268999966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A249885.P15314767519268999966

/-! ## A249885.P8454151736198405587

`record[root(A249883(n+3), A038231(n))]`
-/

namespace A249885.P8454151736198405587
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A249883 (n + 3) : ℝ) ^ (1 / (A038231 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249885.P8454151736198405587

/-! ## A249885.P12928303923243918079

`record[root(A249883(n+3), A038303(n))]`
-/

namespace A249885.P12928303923243918079
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A249883 (n + 3) : ℝ) ^ (1 / (A038303 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249885.P12928303923243918079

/-! ## A249885.P8973789113435103147

`record[A010054(n+1)*A249883(n+3)]`
-/

namespace A249885.P8973789113435103147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 1) * A249883 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249885.P8973789113435103147

/-! ## A249885.P8755081465405463926

`record[A249883(A249742(2*(n+1)))]`
-/

namespace A249885.P8755081465405463926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A249742 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A249885.P8755081465405463926

/-!
# A249886: Number of length 3+6 0..n arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249886, there is no canonical definition to state claims against.
-/

/-! ## A249886.P9387571242977605584

`A249883(∑[n+2]+4)`
-/

namespace A249886.P9387571242977605584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A249886.P9387571242977605584

/-!
# A249887: Number of length 4+6 0..n arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249887, there is no canonical definition to state claims against.
-/

/-! ## A249887.P16379997368914458397

`A249883(A141214(n)+7)`
-/

namespace A249887.P16379997368914458397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A141214 n + 7).toNat

end

end A249887.P16379997368914458397

/-!
# A249888: Number of length 5+6 0..n arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249888, there is no canonical definition to state claims against.
-/

/-! ## A249888.P14572389124454275073

`A249883(A167499(n+3))`
-/

namespace A249888.P14572389124454275073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A167499 (n + 3)).toNat

end

end A249888.P14572389124454275073

/-!
# A249889: Number of length 6+6 0..n arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249889, there is no canonical definition to state claims against.
-/

/-! ## A249889.P8546399511795817153

`A249883(eq[6, A256910(n)])`
-/

namespace A249889.P8546399511795817153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256910 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A249889.P8546399511795817153

/-!
# A249890: Number of length 7+6 0..n arrays with no seven consecutive terms having the maximum of any three terms equal to the minimum of the remaining four terms.

The programs for A249890, there is no canonical definition to state claims against.
-/

/-! ## A249890.P15150939236921714978

`A249883(A167487(n+5))`
-/

namespace A249890.P15150939236921714978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249883 (A167487 (n + 5)).toNat

end

end A249890.P15150939236921714978

/-!
# A249891: G.f.: Sum_{n>=0} x^n / (1+x)^(2*n+1) * [Sum_{k=0..n} C(n,k)^2 * x^k] * [Sum_{k=0..n} C(n,k)^2 * (-x)^k].

The programs for A249891, the canonical program `A249891.P15149036383042741849` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249891 has offset 0).

The definition of A249891 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A249891.P15149036383042741849

`∑{#}[n, (-1)^#*C(2*#, #)*C(n+#, n-#)²]`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A249891

/-- `∑{#}[n, (-1)^#*C(2*#, #)*C(n+#, n-#)²]` -/
def P15149036383042741849.Spec : Prop :=
  ∀ n, P15149036383042741849.a n = A249891 n

theorem P15149036383042741849.correct : P15149036383042741849.Spec := by
  intro n
  simp only [A249891]

end A249891

/-!
# A249892: G.f.: Sum_{n>=0} x^n / (1 - n*x - n^2*x^2).

The programs for A249892, the canonical program `A249892.P12477263821275755687` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A249892 has offset 0).

The definition of A249892 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A249892.P12477263821275755687

`∑{#}[n, A000045(n-#+1)*#^(n-#)]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A249892

/-- `∑{#}[n, A000045(n-#+1)*#^(n-#)]` -/
def P12477263821275755687.Spec : Prop :=
  ∀ n, P12477263821275755687.a n = (A249892 n : ℚ)

end A249892

/-! ## A249892.P4356290517409734168

`A107589(n)+A025459(A134381(n))`
-/

namespace A249892.P4356290517409734168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107589 n + A025459 (A134381 n).toNat

end

end A249892.P4356290517409734168

namespace A249892

/-- `A107589(n)+A025459(A134381(n))` -/
def P4356290517409734168.Spec : Prop :=
  ∀ n, P4356290517409734168.a n = A249892 n

end A249892

/-! ## A249892.P12830767519039655553

`or(A048733(A048742(n)), A107589(n))`
-/

namespace A249892.P12830767519039655553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A048733 (A048742 n).toNat) (A107589 n)

end

end A249892.P12830767519039655553

namespace A249892

/-- `or(A048733(A048742(n)), A107589(n))` -/
def P12830767519039655553.Spec : Prop :=
  ∀ n, P12830767519039655553.a n = A249892 n

end A249892

/-! ## A249892.P13955110490542494430

`or(A107589(n), A107628(A107595(n)))`
-/

namespace A249892.P13955110490542494430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A107589 n) (A107628 (A107595 n).toNat)

end

end A249892.P13955110490542494430

namespace A249892

/-- `or(A107589(n), A107628(A107595(n)))` -/
def P13955110490542494430.Spec : Prop :=
  ∀ n, P13955110490542494430.a n = A249892 n

end A249892

