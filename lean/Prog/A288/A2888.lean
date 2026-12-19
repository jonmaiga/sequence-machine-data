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
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A288800: Inverse permutation to A288171.

The programs for A288800, there is no canonical definition to state claims against.
-/

/-! ## A288800.P8269367595811870833

`fo[A288171(n+1)-1]+1`
-/

namespace A288800.P8269367595811870833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288171 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A288800.P8269367595811870833

/-!
# A288801: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 507", based on the 5-celled von Neumann neighborhood.

The programs for A288801, there is no canonical definition to state claims against.
-/

/-! ## A288801.P12237586422431422209

`A288768(char[1]+n)`
-/

namespace A288801.P12237586422431422209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288768 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A288801.P12237586422431422209

/-! ## A288801.P11113699526271188168

`or(char[1], A288768(n))`
-/

namespace A288801.P11113699526271188168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A288768 n)

end

end A288801.P11113699526271188168

/-! ## A288801.P7339816264479265782

`xor(char[A288769(n)], A288768(n))`
-/

namespace A288801.P7339816264479265782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288769 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A288768 n)

end

end A288801.P7339816264479265782

/-! ## A288801.P7115153082224203916

`A288768(n)+C(A130706(n), 2)`
-/

namespace A288801.P7115153082224203916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288768 n + (Nat.choose (A130706 n).toNat 2 : ℤ)

end

end A288801.P7115153082224203916

/-! ## A288801.P4746676634494616376

`A288768(n)+C(n, A288805(n))`
-/

namespace A288801.P4746676634494616376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288768 n + (Nat.choose n (A288805 n).toNat : ℤ)

end

end A288801.P4746676634494616376

/-! ## A288801.P7172720512025935996

`A288768(n)+C(n, A288902(n))`
-/

namespace A288801.P7172720512025935996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288768 n + (Nat.choose n (A288902 n).toNat : ℤ)

end

end A288801.P7172720512025935996

/-! ## A288801.P4777634067692388974

`A288768(n)+C(n, A288981(n))`
-/

namespace A288801.P4777634067692388974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288768 n + (Nat.choose n (A288981 n).toNat : ℤ)

end

end A288801.P4777634067692388974

/-! ## A288801.P9921050554635201689

`xor(char[A215341(n)!], A288768(n))`
-/

namespace A288801.P9921050554635201689
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A215341 n).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A288768 n)

end

end A288801.P9921050554635201689

/-! ## A288801.P1108100862953284392

`A288768(n)+A000007((1-n)²)`
-/

namespace A288801.P1108100862953284392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288768 n + A000007 ((1 - (n : ℤ)) ^ 2).toNat

end

end A288801.P1108100862953284392

/-! ## A288801.P4933664070161642524

`A286811(n)-char[A005408(n+1)]`
-/

namespace A288801.P4933664070161642524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286811 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288801.P4933664070161642524

/-! ## A288801.P4537848997609568808

`A286811(n)-char[A099375(n)+2]`
-/

namespace A288801.P4537848997609568808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 n + 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286811 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288801.P4537848997609568808

/-! ## A288801.P15989477319238165386

`A288768(n)+A288803(n)-A288770(n)`
-/

namespace A288801.P15989477319238165386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288768 n + (A288803 n - A288770 n)

end

end A288801.P15989477319238165386

/-! ## A288801.P1595230437830980948

`A286811(n)+A159075(A159075(n)+A055396(n+1))`
-/

namespace A288801.P1595230437830980948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286811 n + A159075 (A159075 n + A055396 (n + 1)).toNat

end

end A288801.P1595230437830980948

/-!
# A288802: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 507", based on the 5-celled von Neumann neighborhood.

The programs for A288802, there is no canonical definition to state claims against.
-/

/-! ## A288802.P5759596809267050782

`or(A285476(n), A288769(n))`
-/

namespace A288802.P5759596809267050782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A285476 n) (A288769 n)

end

end A288802.P5759596809267050782

/-! ## A288802.P12256560972064203972

`A288769(n)+char[1]*A288768(n)`
-/

namespace A288802.P12256560972064203972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288769 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A288768 n

end

end A288802.P12256560972064203972

/-! ## A288802.P400981366984595151

`lcm(A288769(n), A288801(A048298(n)))`
-/

namespace A288802.P400981366984595151
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A288769 n) (A288801 (A048298 n).toNat)

end

end A288802.P400981366984595151

/-! ## A288802.P1881757253132876641

`A014963(A005935(n+1))*A288769(n)`
-/

namespace A288802.P1881757253132876641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A005935 (n + 1)).toNat * A288769 n

end

end A288802.P1881757253132876641

/-! ## A288802.P234437906850690056

`A007088(A288804(n))`
-/

namespace A288802.P234437906850690056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288804 n).toNat

end

end A288802.P234437906850690056

/-!
# A288803: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 507", based on the 5-celled von Neumann neighborhood.

The programs for A288803, there is no canonical definition to state claims against.
-/

/-! ## A288803.P14688915961857562841

`A288770(char[1]+n)`
-/

namespace A288803.P14688915961857562841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288770 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A288803.P14688915961857562841

/-! ## A288803.P16140526793502189995

`or(char[1], A288770(n))`
-/

namespace A288803.P16140526793502189995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A288770 n)

end

end A288803.P16140526793502189995

/-! ## A288803.P8136347588678487347

`A288770(n)+A063524(n)`
-/

namespace A288803.P8136347588678487347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288770 n + A063524 n

end

end A288803.P8136347588678487347

/-! ## A288803.P13149111425839005799

`A288770(n)-A159075(n)`
-/

namespace A288803.P13149111425839005799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288770 n - A159075 n

end

end A288803.P13149111425839005799

/-! ## A288803.P5023219992385762217

`A288770(n)+A078827(C(2, n))`
-/

namespace A288803.P5023219992385762217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288770 n + A078827 (Nat.choose 2 n)

end

end A288803.P5023219992385762217

/-! ## A288803.P6811235117225222238

`or(A287188(n)-1, A287197(n))`
-/

namespace A288803.P6811235117225222238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A287188 n - 1) (A287197 n)

end

end A288803.P6811235117225222238

/-! ## A288803.P14256234111325991508

`A254667(n)+A288770(n)-n`
-/

namespace A288803.P14256234111325991508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 n + (A288770 n - (n : ℤ))

end

end A288803.P14256234111325991508

/-! ## A288803.P11082353189966816421

`char[1]+A287188(n)-A000035(n)`
-/

namespace A288803.P11082353189966816421
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (A287188 n - A000035 n)

end

end A288803.P11082353189966816421

/-! ## A288803.P13018320284149759534

`A288770(n)+A000007(A028242(n))`
-/

namespace A288803.P13018320284149759534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288770 n + A000007 (A028242 n).toNat

end

end A288803.P13018320284149759534

/-! ## A288803.P11246363281022450396

`A288770(n)+A065335(A000040(n+1))`
-/

namespace A288803.P11246363281022450396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288770 n + A065335 (A000040 (n + 1)).toNat

end

end A288803.P11246363281022450396

/-! ## A288803.P2392403860880265595

`A288770(n)+A288771(n)%A288804(n)`
-/

namespace A288803.P2392403860880265595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288770 n + Int.tmod (A288771 n) (A288804 n)

end

end A288803.P2392403860880265595

/-! ## A288803.P16490613681013873151

`A288770(n)+A288801(n)-A288768(n)`
-/

namespace A288803.P16490613681013873151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288770 n + (A288801 n - A288768 n)

end

end A288803.P16490613681013873151

/-!
# A288804: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 507", based on the 5-celled von Neumann neighborhood.

The programs for A288804, there is no canonical definition to state claims against.
-/

/-! ## A288804.P18078364976674349924

`A288771(n)+2*char[1]`
-/

namespace A288804.P18078364976674349924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288771 n + ((2 * (if ∃ j, f1 j = n then 1 else 0) : ℕ) : ℤ)

end

end A288804.P18078364976674349924

/-! ## A288804.P16963115751630837339

`lcm(A260196(n), A288771(n))`
-/

namespace A288804.P16963115751630837339
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A260196 n) (A288771 n)

end

end A288804.P16963115751630837339

/-! ## A288804.P17369616256028959178

`or(A130706(n), A288771(n))`
-/

namespace A288804.P17369616256028959178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A130706 n) (A288771 n)

end

end A288804.P17369616256028959178

/-! ## A288804.P8744963338488036445

`or(A287199(n), A288771(n))`
-/

namespace A288804.P8744963338488036445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A287199 n) (A288771 n)

end

end A288804.P8744963338488036445

/-! ## A288804.P13611056880454548703

`or(Δ[A062383(n)], A288771(n))`
-/

namespace A288804.P13611056880454548703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062383 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (f1 (n + 1) - f1 n) (A288771 n)

end

end A288804.P13611056880454548703

/-! ## A288804.P6575088696919748613

`or(A193356(n+2), A288771(n))`
-/

namespace A288804.P6575088696919748613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A193356 (n + 2)) (A288771 n)

end

end A288804.P6575088696919748613

/-! ## A288804.P12616441615543827618

`or(A288770(n)%3, A288771(n))`
-/

namespace A288804.P12616441615543827618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (A288770 n) 3) (A288771 n)

end

end A288804.P12616441615543827618

/-! ## A288804.P8049755144231788383

`A288771(n)*A288803(n*char[1])`
-/

namespace A288804.P8049755144231788383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288771 n * A288803 (n * (if ∃ j, f1 j = n then 1 else 0))

end

end A288804.P8049755144231788383

/-! ## A288804.P16376042519896487454

`A001792(and(n, A001792(n)))*A288771(n)`
-/

namespace A288804.P16376042519896487454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 (Int.land (n : ℤ) (A001792 n)).toNat * A288771 n

end

end A288804.P16376042519896487454

/-! ## A288804.P12122686892366192963

`A128724(A000124(n))*A288771(n)`
-/

namespace A288804.P12122686892366192963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128724 (A000124 n).toNat * A288771 n

end

end A288804.P12122686892366192963

/-! ## A288804.P16669825066922001018

`A014963(∑[n+1])*A288771(n)`
-/

namespace A288804.P16669825066922001018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (∑ j ∈ Finset.range (n + 1), f1 j) * A288771 n

end

end A288804.P16669825066922001018

/-!
# A288805: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 510", based on the 5-celled von Neumann neighborhood.

The programs for A288805, there is no canonical definition to state claims against.
-/

/-! ## A288805.P15323660636196673733

`A000042(n+1)-A288809(n)%A000042(n+1)`
-/

namespace A288805.P15323660636196673733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) - Int.tmod (A288809 n) (A000042 (n + 1))

end

end A288805.P15323660636196673733

/-! ## A288805.P11125034613552875333

`A007088(A288807(n))`
-/

namespace A288805.P11125034613552875333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288807 n).toNat

end

end A288805.P11125034613552875333

/-! ## A288805.P18329028859851989191

`A112867(A370582(n))`
-/

namespace A288805.P18329028859851989191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112867 (A370582 n).toNat

end

end A288805.P18329028859851989191

/-!
# A288806: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 510", based on the 5-celled von Neumann neighborhood.

The programs for A288806, there is no canonical definition to state claims against.
-/

/-! ## A288806.P6626802103239594552

`lcm(A285435(n), A288805(n))`
-/

namespace A288806.P6626802103239594552
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A285435 n) (A288805 n)

end

end A288806.P6626802103239594552

/-! ## A288806.P4001038393250903640

`A289038(n)+A288050(n)-A288810(n)`
-/

namespace A288806.P4001038393250903640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289038 n + A288050 n - A288810 n

end

end A288806.P4001038393250903640

/-! ## A288806.P8698395899562518687

`A288895(n)+A288336(n)-A288810(n)`
-/

namespace A288806.P8698395899562518687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288895 n + A288336 n - A288810 n

end

end A288806.P8698395899562518687

/-! ## A288806.P2615772665982426625

`A289406(n)+A288012(n)-A288810(n)`
-/

namespace A288806.P2615772665982426625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289406 n + A288012 n - A288810 n

end

end A288806.P2615772665982426625

/-! ## A288806.P14709106324513903936

`A000042(n+1)+A057428(n)*A288810(n)`
-/

namespace A288806.P14709106324513903936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + A057428 n * A288810 n

end

end A288806.P14709106324513903936

/-! ## A288806.P6154113129360095164

`or(A000042(n+1)-A288810(n), A130706(n))`
-/

namespace A288806.P6154113129360095164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000042 (n + 1) - A288810 n) (A130706 n)

end

end A288806.P6154113129360095164

/-! ## A288806.P5387973552439168325

`A130706(2*n)+A000042(n+1)-A288810(n)`
-/

namespace A288806.P5387973552439168325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 (2 * n) + A000042 (n + 1) - A288810 n

end

end A288806.P5387973552439168325

/-!
# A288807: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 510", based on the 5-celled von Neumann neighborhood.

The programs for A288807, the canonical program `A288807.P2449499733387383223` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288807 has offset 0).

The definition of A288807 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 663 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288807.P2449499733387383223

`lcm(A174296(n), A285436(n))/A000034(n)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A288807

/-- `lcm(A174296(n), A285436(n))/A000034(n)` -/
def P2449499733387383223.Spec : Prop :=
  ∀ n, P2449499733387383223.a n = (A288807 n : ℚ)

end A288807

/-! ## A288807.P8739028870738832632

`floor(A001317(n)/A060546(n))`
-/

namespace A288807.P8739028870738832632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001317 n : ℚ) / (A060546 n : ℚ)⌋

end

end A288807.P8739028870738832632

namespace A288807

/-- `floor(A001317(n)/A060546(n))` -/
def P8739028870738832632.Spec : Prop :=
  ∀ n, P8739028870738832632.a n = A288807 n

end A288807

/-! ## A288807.P17691437703689453665

`floor(A001317(n)/Δ[A027383(n)])`
-/

namespace A288807.P17691437703689453665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001317 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)⌋

end

end A288807.P17691437703689453665

namespace A288807

/-- `floor(A001317(n)/Δ[A027383(n)])` -/
def P17691437703689453665.Spec : Prop :=
  ∀ n, P17691437703689453665.a n = A288807 n

end A288807

/-! ## A288807.P7809726102906979223

`floor(A001317(n)/∏[A000034(n)])`
-/

namespace A288807.P7809726102906979223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001317 n : ℚ) / ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)⌋

end

end A288807.P7809726102906979223

namespace A288807

/-- `floor(A001317(n)/∏[A000034(n)])` -/
def P7809726102906979223.Spec : Prop :=
  ∀ n, P7809726102906979223.a n = A288807 n

end A288807

/-! ## A288807.P3023673390186092171

`floor(A001317(n)/A016116(n+1))`
-/

namespace A288807.P3023673390186092171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001317 n : ℚ) / (A016116 (n + 1) : ℚ)⌋

end

end A288807.P3023673390186092171

namespace A288807

/-- `floor(A001317(n)/A016116(n+1))` -/
def P3023673390186092171.Spec : Prop :=
  ∀ n, P3023673390186092171.a n = A288807 n

end A288807

/-! ## A288807.P4168633355123374224

`floor(A001317(n)/A000079(A110654(n)))`
-/

namespace A288807.P4168633355123374224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001317 n : ℚ) / (A000079 (A110654 n).toNat : ℚ)⌋

end

end A288807.P4168633355123374224

namespace A288807

/-- `floor(A001317(n)/A000079(A110654(n)))` -/
def P4168633355123374224.Spec : Prop :=
  ∀ n, P4168633355123374224.a n = A288807 n

end A288807

/-! ## A288807.P1022930737383213333

`xor(xor(1, A095121(n)), A288811(n))`
-/

namespace A288807.P1022930737383213333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.xor 1 (A095121 n)) (A288811 n)

end

end A288807.P1022930737383213333

namespace A288807

/-- `xor(xor(1, A095121(n)), A288811(n))` -/
def P1022930737383213333.Spec : Prop :=
  ∀ n, P1022930737383213333.a n = A288807 n

end A288807

/-! ## A288807.P18072888283926836902

`A288808(n)+A288812(n)-A288811(n)`
-/

namespace A288807.P18072888283926836902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288808 n + (A288812 n - A288811 n)

end

end A288807.P18072888283926836902

namespace A288807

/-- `A288808(n)+A288812(n)-A288811(n)` -/
def P18072888283926836902.Spec : Prop :=
  ∀ n, P18072888283926836902.a n = A288807 n

end A288807

/-! ## A288807.P2999262181505762375

`A126646(n)-A288811(n)%A126646(n)`
-/

namespace A288807.P2999262181505762375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A288811 n) (A126646 n)

end

end A288807.P2999262181505762375

namespace A288807

/-- `A126646(n)-A288811(n)%A126646(n)` -/
def P2999262181505762375.Spec : Prop :=
  ∀ n, P2999262181505762375.a n = A288807 n

end A288807

/-!
# A288808: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 510", based on the 5-celled von Neumann neighborhood.

The programs for A288808, the canonical program `A288808.P2515137361207868188` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288808 has offset 0).

The definition of A288808 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 393 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288808.P2515137361207868188

`A060546(n)*A133179(n)`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A288808

/-- `A060546(n)*A133179(n)` -/
def P2515137361207868188.Spec : Prop :=
  ∀ n, P2515137361207868188.a n = A288808 n

theorem P2515137361207868188.correct : P2515137361207868188.Spec := by
  intro n
  simp only [A288808]

end A288808

/-! ## A288808.P17759622745953241676

`lcm(A060546(n), A288807(n))`
-/

namespace A288808.P17759622745953241676
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A060546 n) (A288807 n)

end

end A288808.P17759622745953241676

namespace A288808

/-- `lcm(A060546(n), A288807(n))` -/
def P17759622745953241676.Spec : Prop :=
  ∀ n, (P17759622745953241676.a n : ℤ) = A288808 n

end A288808

/-! ## A288808.P12689924141424747040

`lcm(A133179(n), A285437(n))`
-/

namespace A288808.P12689924141424747040
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A133179 n) (A285437 n)

end

end A288808.P12689924141424747040

namespace A288808

/-- `lcm(A133179(n), A285437(n))` -/
def P12689924141424747040.Spec : Prop :=
  ∀ n, (P12689924141424747040.a n : ℤ) = A288808 n

end A288808

/-! ## A288808.P1829102080774133682

`Δ[A027383(n)]*A133179(n)`
-/

namespace A288808.P1829102080774133682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A133179 n

end

end A288808.P1829102080774133682

namespace A288808

/-- `Δ[A027383(n)]*A133179(n)` -/
def P1829102080774133682.Spec : Prop :=
  ∀ n, P1829102080774133682.a n = A288808 n

end A288808

/-! ## A288808.P2207851204922011715

`∏[A000034(n)]*A133179(n)`
-/

namespace A288808.P2207851204922011715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * A133179 n

end

end A288808.P2207851204922011715

namespace A288808

/-- `∏[A000034(n)]*A133179(n)` -/
def P2207851204922011715.Spec : Prop :=
  ∀ n, P2207851204922011715.a n = A288808 n

end A288808

/-! ## A288808.P16653386365404371190

`A000079(A110654(n))*A133179(n)`
-/

namespace A288808.P16653386365404371190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A110654 n).toNat * A133179 n

end

end A288808.P16653386365404371190

namespace A288808

/-- `A000079(A110654(n))*A133179(n)` -/
def P16653386365404371190.Spec : Prop :=
  ∀ n, P16653386365404371190.a n = A288808 n

end A288808

/-!
# A288809: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 513", based on the 5-celled von Neumann neighborhood.

The programs for A288809, there is no canonical definition to state claims against.
-/

/-! ## A288809.P14353562760133267079

`floor(acot(n))-(A288805(n)-A000042(n+1))`
-/

namespace A288809.P14353562760133267079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ)⌋ - (A288805 n - A000042 (n + 1))

end

end A288809.P14353562760133267079

/-! ## A288809.P18173080004700100478

`A283372(n)+A282305(n)-A288805(n)`
-/

namespace A288809.P18173080004700100478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283372 n + A282305 n - A288805 n

end

end A288809.P18173080004700100478

/-! ## A288809.P1754225780106717990

`A290228(n)+A285771(n)-A288805(n)`
-/

namespace A288809.P1754225780106717990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290228 n + A285771 n - A288805 n

end

end A288809.P1754225780106717990

/-! ## A288809.P16498658082875011854

`A289038(n)+A288050(n)-A288805(n)`
-/

namespace A288809.P16498658082875011854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289038 n + A288050 n - A288805 n

end

end A288809.P16498658082875011854

/-! ## A288809.P8951104173149129015

`A288895(n)+A288336(n)-A288805(n)`
-/

namespace A288809.P8951104173149129015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288895 n + A288336 n - A288805 n

end

end A288809.P8951104173149129015

/-! ## A288809.P15861837259094904927

`A288903(n)+A288503(n)-A288805(n)`
-/

namespace A288809.P15861837259094904927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288903 n + A288503 n - A288805 n

end

end A288809.P15861837259094904927

/-! ## A288809.P2371908439325235537

`A289406(n)+A288012(n)-A288805(n)`
-/

namespace A288809.P2371908439325235537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289406 n + A288012 n - A288805 n

end

end A288809.P2371908439325235537

/-! ## A288809.P10966996162036204202

`A288806(n)+A288810(n)-A288805(n)`
-/

namespace A288809.P10966996162036204202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288806 n + (A288810 n - A288805 n)

end

end A288809.P10966996162036204202

/-! ## A288809.P14490121932596756450

`A282218(n)-(A288805(n)-A283136(n))`
-/

namespace A288809.P14490121932596756450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282218 n - (A288805 n - A283136 n)

end

end A288809.P14490121932596756450

/-! ## A288809.P11966182503323481807

`Δ[A057427(n)+A014824(n)]-A288805(n)`
-/

namespace A288809.P11966182503323481807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + A014824 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A288805 n

end

end A288809.P11966182503323481807

/-! ## A288809.P1006979399788434013

`A000042(n+1)+A000007(n)-A288805(n)`
-/

namespace A288809.P1006979399788434013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + (A000007 n - A288805 n)

end

end A288809.P1006979399788434013

/-! ## A288809.P1447964377937168011

`gcd(A288805(n)-A000042(n+1), A285476(n))`
-/

namespace A288809.P1447964377937168011
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A288805 n - A000042 (n + 1)) (A285476 n)

end

end A288809.P1447964377937168011

/-!
# A288810: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 513", based on the 5-celled von Neumann neighborhood.

The programs for A288810, there is no canonical definition to state claims against.
-/

/-! ## A288810.P2897508886082868736

`or(1, A000042(n+1)-A288806(n))`
-/

namespace A288810.P2897508886082868736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A000042 (n + 1) - A288806 n)

end

end A288810.P2897508886082868736

/-! ## A288810.P13762143211746417198

`A289038(n)+A288050(n)-A288806(n)`
-/

namespace A288810.P13762143211746417198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289038 n + A288050 n - A288806 n

end

end A288810.P13762143211746417198

/-! ## A288810.P16225537299735242006

`A288895(n)+A288336(n)-A288806(n)`
-/

namespace A288810.P16225537299735242006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288895 n + A288336 n - A288806 n

end

end A288810.P16225537299735242006

/-! ## A288810.P210195708473510312

`A289406(n)+A288012(n)-A288806(n)`
-/

namespace A288810.P210195708473510312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289406 n + A288012 n - A288806 n

end

end A288810.P210195708473510312

/-! ## A288810.P4752787870286052884

`A289407(n)+A288013(n)-A288806(n)`
-/

namespace A288810.P4752787870286052884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289407 n + A288013 n - A288806 n

end

end A288810.P4752787870286052884

/-! ## A288810.P9691306919087422245

`A288805(n)+A288809(n)-A288806(n)`
-/

namespace A288810.P9691306919087422245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288805 n + (A288809 n - A288806 n)

end

end A288810.P9691306919087422245

/-!
# A288811: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 513", based on the 5-celled von Neumann neighborhood.

The programs for A288811, the canonical program `A288811.P11306443262646702706` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288811 has offset 0).

The definition of A288811 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288811.P11306443262646702706

`A095121(n)+1-A288807(n)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A288811

/-- `A095121(n)+1-A288807(n)` -/
def P11306443262646702706.Spec : Prop :=
  ∀ n, P11306443262646702706.a n = A288811 n

theorem P11306443262646702706.correct : P11306443262646702706.Spec := by
  intro n
  simp only [A288811]

end A288811

/-! ## A288811.P8323866797602909462

`xor(record[A324715(n+1)], A288807(n))`
-/

namespace A288811.P8323866797602909462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324715 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288807 n)

end

end A288811.P8323866797602909462

namespace A288811

/-- `xor(record[A324715(n+1)], A288807(n))` -/
def P8323866797602909462.Spec : Prop :=
  ∀ n, P8323866797602909462.a n = A288811 n

end A288811

/-! ## A288811.P18002907349701850472

`xor(record[A324821(n+1)], A288807(n))`
-/

namespace A288811.P18002907349701850472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288807 n)

end

end A288811.P18002907349701850472

namespace A288811

/-- `xor(record[A324821(n+1)], A288807(n))` -/
def P18002907349701850472.Spec : Prop :=
  ∀ n, P18002907349701850472.a n = A288811 n

end A288811

/-! ## A288811.P7344842107702227430

`A052955(A004277(n))-A288807(n)`
-/

namespace A288811.P7344842107702227430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A004277 n).toNat - A288807 n

end

end A288811.P7344842107702227430

namespace A288811

/-- `A052955(A004277(n))-A288807(n)` -/
def P7344842107702227430.Spec : Prop :=
  ∀ n, P7344842107702227430.a n = A288811 n

end A288811

/-! ## A288811.P3260145031835460234

`A289040(n)+A288052(n)-A288807(n)`
-/

namespace A288811.P3260145031835460234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289040 n + A288052 n - A288807 n

end

end A288811.P3260145031835460234

namespace A288811

/-- `A289040(n)+A288052(n)-A288807(n)` -/
def P3260145031835460234.Spec : Prop :=
  ∀ n, P3260145031835460234.a n = A288811 n

end A288811

/-! ## A288811.P7459158716207289589

`A289041(n)+A288053(n)-A288807(n)`
-/

namespace A288811.P7459158716207289589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289041 n + A288053 n - A288807 n

end

end A288811.P7459158716207289589

namespace A288811

/-- `A289041(n)+A288053(n)-A288807(n)` -/
def P7459158716207289589.Spec : Prop :=
  ∀ n, P7459158716207289589.a n = A288811 n

end A288811

/-! ## A288811.P16970190180726953120

`A288338(n)+A288897(n)-A288807(n)`
-/

namespace A288811.P16970190180726953120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288338 n + (A288897 n - A288807 n)

end

end A288811.P16970190180726953120

namespace A288811

/-- `A288338(n)+A288897(n)-A288807(n)` -/
def P16970190180726953120.Spec : Prop :=
  ∀ n, P16970190180726953120.a n = A288811 n

end A288811

/-! ## A288811.P8238460609388907110

`A288905(n)+A288505(n)-A288807(n)`
-/

namespace A288811.P8238460609388907110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288905 n + A288505 n - A288807 n

end

end A288811.P8238460609388907110

namespace A288811

/-- `A288905(n)+A288505(n)-A288807(n)` -/
def P8238460609388907110.Spec : Prop :=
  ∀ n, P8238460609388907110.a n = A288811 n

end A288811

/-! ## A288811.P8911071170078687141

`A288808(n)+A288812(n)-A288807(n)`
-/

namespace A288811.P8911071170078687141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288808 n + (A288812 n - A288807 n)

end

end A288811.P8911071170078687141

namespace A288811

/-- `A288808(n)+A288812(n)-A288807(n)` -/
def P8911071170078687141.Spec : Prop :=
  ∀ n, P8911071170078687141.a n = A288811 n

/-- Found by the tactic `unfold_references`. -/
theorem P8911071170078687141.correct : P8911071170078687141.Spec := by
  intro n
  simp only [A288811, Nat.add_sub_cancel, A288811.P8911071170078687141.a, A288811.P11306443262646702706.a, A095121, A095121.P4101196610852856255.a, A288807, A288807.P2449499733387383223.a, A288808, A288808.P2515137361207868188.a, A288812, A288812.P14573539789979862981.a, A000034, A000034.P10773112074177680709.a, A060546, A060546.P1654444225821562750.a, A133179, A133179.P11437397994830581707.f1, A133179.P11437397994830581707.a, A174296, A174296.P16336704727504652649.a, A285436, A285436.P11623261315318011481.a, A016116, A016116.P661627231399665482.a, A277918, A277918.P6699242724950859550.a, A026644, A026644.P16501472109801589792.a, A062878, A062878.P6885173359431436958.f1, A062878.P6885173359431436958.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288811

/-! ## A288811.P15139559838863536936

`A126646(n)-A288807(n)%A000079(n)`
-/

namespace A288811.P15139559838863536936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A288807 n) (A000079 n)

end

end A288811.P15139559838863536936

namespace A288811

/-- `A126646(n)-A288807(n)%A000079(n)` -/
def P15139559838863536936.Spec : Prop :=
  ∀ n, P15139559838863536936.a n = A288811 n

end A288811

/-! ## A288811.P12764694290893513775

`xor(A126646(n)%A286508(n), A288807(n))`
-/

namespace A288811.P12764694290893513775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (A126646 n) (A286508 n)) (A288807 n)

end

end A288811.P12764694290893513775

namespace A288811

/-- `xor(A126646(n)%A286508(n), A288807(n))` -/
def P12764694290893513775.Spec : Prop :=
  ∀ n, P12764694290893513775.a n = A288811 n

end A288811

/-!
# A288812: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 513", based on the 5-celled von Neumann neighborhood.

The programs for A288812, the canonical program `A288812.P14573539789979862981` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288812 has offset 0).

The definition of A288812 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288812.P14573539789979862981

`A095121(n)+1-A288808(n)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A288812

/-- `A095121(n)+1-A288808(n)` -/
def P14573539789979862981.Spec : Prop :=
  ∀ n, P14573539789979862981.a n = A288812 n

theorem P14573539789979862981.correct : P14573539789979862981.Spec := by
  intro n
  simp only [A288812]

end A288812

/-! ## A288812.P16370747475974780671

`or(1, A126646(n)-A288808(n))`
-/

namespace A288812.P16370747475974780671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A126646 n - A288808 n)

end

end A288812.P16370747475974780671

namespace A288812

/-- `or(1, A126646(n)-A288808(n))` -/
def P16370747475974780671.Spec : Prop :=
  ∀ n, P16370747475974780671.a n = A288812 n

end A288812

/-! ## A288812.P9090207373915529200

`-or(-A288828(n), A288808(n))`
-/

namespace A288812.P9090207373915529200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor (-A288828 n) (A288808 n)

end

end A288812.P9090207373915529200

namespace A288812

/-- `-or(-A288828(n), A288808(n))` -/
def P9090207373915529200.Spec : Prop :=
  ∀ n, P9090207373915529200.a n = A288812 n

end A288812

/-! ## A288812.P8194691490767963648

`xor(record[A324821(n+1)], A288808(n))`
-/

namespace A288812.P8194691490767963648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288808 n)

end

end A288812.P8194691490767963648

namespace A288812

/-- `xor(record[A324821(n+1)], A288808(n))` -/
def P8194691490767963648.Spec : Prop :=
  ∀ n, P8194691490767963648.a n = A288812 n

end A288812

/-! ## A288812.P16366493712280641114

`A052955(A004277(n))-A288808(n)`
-/

namespace A288812.P16366493712280641114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A004277 n).toNat - A288808 n

end

end A288812.P16366493712280641114

namespace A288812

/-- `A052955(A004277(n))-A288808(n)` -/
def P16366493712280641114.Spec : Prop :=
  ∀ n, P16366493712280641114.a n = A288812 n

end A288812

/-! ## A288812.P6012048716853123646

`A289040(n)+A288052(n)-A288808(n)`
-/

namespace A288812.P6012048716853123646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289040 n + A288052 n - A288808 n

end

end A288812.P6012048716853123646

namespace A288812

/-- `A289040(n)+A288052(n)-A288808(n)` -/
def P6012048716853123646.Spec : Prop :=
  ∀ n, P6012048716853123646.a n = A288812 n

end A288812

/-! ## A288812.P9797743330278856341

`A288338(n)+A288897(n)-A288808(n)`
-/

namespace A288812.P9797743330278856341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288338 n + (A288897 n - A288808 n)

end

end A288812.P9797743330278856341

namespace A288812

/-- `A288338(n)+A288897(n)-A288808(n)` -/
def P9797743330278856341.Spec : Prop :=
  ∀ n, P9797743330278856341.a n = A288812 n

end A288812

/-! ## A288812.P1539071073338702466

`A288905(n)+A288505(n)-A288808(n)`
-/

namespace A288812.P1539071073338702466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288905 n + A288505 n - A288808 n

end

end A288812.P1539071073338702466

namespace A288812

/-- `A288905(n)+A288505(n)-A288808(n)` -/
def P1539071073338702466.Spec : Prop :=
  ∀ n, P1539071073338702466.a n = A288812 n

end A288812

/-! ## A288812.P7042620218109531937

`A288807(n)+A288811(n)-A288808(n)`
-/

namespace A288812.P7042620218109531937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288807 n + (A288811 n - A288808 n)

end

end A288812.P7042620218109531937

namespace A288812

/-- `A288807(n)+A288811(n)-A288808(n)` -/
def P7042620218109531937.Spec : Prop :=
  ∀ n, P7042620218109531937.a n = A288812 n

/-- Found by the tactic `unfold_references`. -/
theorem P7042620218109531937.correct : P7042620218109531937.Spec := by
  intro n
  simp only [A288812, Nat.add_sub_cancel, A288812.P7042620218109531937.a, A288812.P14573539789979862981.a, A095121, A095121.P4101196610852856255.a, A288807, A288807.P2449499733387383223.a, A288808, A288808.P2515137361207868188.a, A288811, A288811.P11306443262646702706.a, A000034, A000034.P10773112074177680709.a, A060546, A060546.P1654444225821562750.a, A133179, A133179.P11437397994830581707.f1, A133179.P11437397994830581707.a, A174296, A174296.P16336704727504652649.a, A285436, A285436.P11623261315318011481.a, A016116, A016116.P661627231399665482.a, A277918, A277918.P6699242724950859550.a, A026644, A026644.P16501472109801589792.a, A062878, A062878.P6885173359431436958.f1, A062878.P6885173359431436958.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288812

/-! ## A288812.P3546943557388157391

`A126646(n)-A288808(n)%A001317(n)`
-/

namespace A288812.P3546943557388157391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A288808 n) (A001317 n)

end

end A288812.P3546943557388157391

namespace A288812

/-- `A126646(n)-A288808(n)%A001317(n)` -/
def P3546943557388157391.Spec : Prop :=
  ∀ n, P3546943557388157391.a n = A288812 n

end A288812

/-! ## A288812.P10896976252718640570

`xor(A126646(n)%A048477(n), A288808(n))`
-/

namespace A288812.P10896976252718640570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (A126646 n) (A048477 n)) (A288808 n)

end

end A288812.P10896976252718640570

namespace A288812

/-- `xor(A126646(n)%A048477(n), A288808(n))` -/
def P10896976252718640570.Spec : Prop :=
  ∀ n, P10896976252718640570.a n = A288812 n

end A288812

/-!
# A288813: Irregular triangle read by rows: T(m, k) is the list of squarefree numbers A002110(m) < t < 2*A002110(m) such that A001221(t) = m.

The programs for A288813, there is no canonical definition to state claims against.
-/

/-! ## A288813.P5341422450429894005

`∩[A366882(n+1), A288784(n)]`
-/

namespace A288813.P5341422450429894005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366882 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288784 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A288813.P5341422450429894005

/-! ## A288813.P1428680960901905999

`record[∏{p}[A328763(n), #/A099545(n+1)]]`
-/

namespace A288813.P1428680960901905999
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328763 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, (p : ℚ) / (A099545 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288813.P1428680960901905999

/-!
# A288814: a(n) is the smallest composite number whose prime divisors (with multiplicity) sum to n.

The programs for A288814, there is no canonical definition to state claims against.
-/

/-! ## A288814.P9459452639950095474

`A280739(n+4)-A255061(A368000(n+1))`
-/

namespace A288814.P9459452639950095474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280739 (n + 4) - A255061 (A368000 (n + 1)).toNat

end

end A288814.P9459452639950095474

/-!
# A288815: Paired Jacobsthal function applied to the product of the first n primes.

The programs for A288815, there is no canonical definition to state claims against.
-/

/-! ## A288815.P13225745354958975543

`A394988(A050871(n+1))`
-/

namespace A288815.P13225745354958975543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394988 (A050871 (n + 1)).toNat

end

end A288815.P13225745354958975543

/-! ## A288815.P138924279683387853

`2*A013581(A057436(n+1))`
-/

namespace A288815.P138924279683387853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A013581 (A057436 (n + 1)).toNat

end

end A288815.P138924279683387853

/-!
# A288817: Number of set partitions of [n] such that each subset is sum-free.

The programs for A288817, there is no canonical definition to state claims against.
-/

/-! ## A288817.P12704988365428605681

`A132085(or(2, A009212(n)))`
-/

namespace A288817.P12704988365428605681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132085 (Int.lor 2 (A009212 n)).toNat

end

end A288817.P12704988365428605681

/-!
# A288818: Number of ways in which one can insert * and ^ into the decimal digits of n to create a valid (see comments) base-ten factorization statement.

The programs for A288818, there is no canonical definition to state claims against.
-/

/-! ## A288818.P15487451920672279563

`or(A010051(n+1), A102683(A117791(n)))`
-/

namespace A288818.P15487451920672279563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010051 (n + 1)) (A102683 (A117791 n).toNat)

end

end A288818.P15487451920672279563

/-! ## A288818.P8409356082451140341

`or(A102683(A117791(n)), A283991(n+1))`
-/

namespace A288818.P8409356082451140341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A102683 (A117791 n).toNat) (A283991 (n + 1))

end

end A288818.P8409356082451140341

/-! ## A288818.P775823668840447246

`A127323(A006983(n+1))+A010051(n+1)`
-/

namespace A288818.P775823668840447246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127323 (A006983 (n + 1)).toNat + A010051 (n + 1)

end

end A288818.P775823668840447246

/-! ## A288818.P4732101958653586914

`A024155(A275065(n))+A010051(n+1)`
-/

namespace A288818.P4732101958653586914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024155 (A275065 n).toNat + A010051 (n + 1)

end

end A288818.P4732101958653586914

/-! ## A288818.P10909409613772491011

`A111899(n+1)+A010051(A319708(n+1))`
-/

namespace A288818.P10909409613772491011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111899 (n + 1) + A010051 (A319708 (n + 1)).toNat

end

end A288818.P10909409613772491011

/-!
# A288819: Record maxima in A288818.

The programs for A288819, there is no canonical definition to state claims against.
-/

/-! ## A288819.P4759156835530695823

`lt[A129522(A129527(3*n+2)), A129560(2*n+5)]`
-/

namespace A288819.P4759156835530695823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129522 (A129527 (3 * n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129560 (2 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288819.P4759156835530695823

/-! ## A288819.P8991043835262079444

`lt[A001222(A039879(2*(n+1))), 3]`
-/

namespace A288819.P8991043835262079444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A039879 (2 * (n + 1))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A288819.P8991043835262079444

/-! ## A288819.P16174774821098040489

`record[A275633(n+2)%A275579(n+1)]`
-/

namespace A288819.P16174774821098040489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A275633 (n + 2)) (A275579 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288819.P16174774821098040489

/-! ## A288819.P9295844745947446604

`eq[A007862(n+1), A008479(A008487(n))]`
-/

namespace A288819.P9295844745947446604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007862 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008479 (A008487 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288819.P9295844745947446604

/-! ## A288819.P8863466222280621778

`lt[A080099(A079125(n+5)), A309570(n)]`
-/

namespace A288819.P8863466222280621778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080099 (A079125 (n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309570 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A288819.P8863466222280621778

/-!
# A288820: Indices of records in A288818.

The programs for A288820, there is no canonical definition to state claims against.
-/

/-! ## A288820.P16108983380379673084

`A195264(A258096(∑[n]))`
-/

namespace A288820.P16108983380379673084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195264 (A258096 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A288820.P16108983380379673084

/-!
# A288822: Numbers k such that 10^k - 800001 is prime.

The programs for A288822, there is no canonical definition to state claims against.
-/

/-! ## A288822.P17320400599000666022

`A171829(A055257(n+1))`
-/

namespace A288822.P17320400599000666022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171829 (A055257 (n + 1)).toNat

end

end A288822.P17320400599000666022

/-!
# A288824: Numbers k such that (26*10^k + 61)/3 is prime.

The programs for A288824, there is no canonical definition to state claims against.
-/

/-! ## A288824.P5770406127514955255

`eq[A025448(n), A062157(A117108(n+1))]`
-/

namespace A288824.P5770406127514955255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025448 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A117108 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288824.P5770406127514955255

/-!
# A288825: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 515", based on the 5-celled von Neumann neighborhood.

The programs for A288825, the canonical program `A288825.P4961399432013327451` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288825 has offset 0).

The definition of A288825 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288825.P15565745798430786460

`or(1, ∑[10^n]-10^floor(n/2))`
-/

namespace A288825.P15565745798430786460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) - (10 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)))

end

end A288825.P15565745798430786460

namespace A288825

/-- `or(1, ∑[10^n]-10^floor(n/2))` -/
def P15565745798430786460.Spec : Prop :=
  ∀ n, P15565745798430786460.a n = A288825 n

end A288825

/-! ## A288825.P4961399432013327451

`A000042(1+n)-A178500(floor(n/2))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288825

/-- `A000042(1+n)-A178500(floor(n/2))` -/
def P4961399432013327451.Spec : Prop :=
  ∀ n, P4961399432013327451.a n = A288825 n

theorem P4961399432013327451.correct : P4961399432013327451.Spec := by
  intro n
  simp only [A288825]

end A288825

/-! ## A288825.P5077181508078715207

`∑[A011557(n)]-A178500(A004526(n))`
-/

namespace A288825.P5077181508078715207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A178500 (A004526 n).toNat

end

end A288825.P5077181508078715207

namespace A288825

/-- `∑[A011557(n)]-A178500(A004526(n))` -/
def P5077181508078715207.Spec : Prop :=
  ∀ n, P5077181508078715207.a n = A288825 n

end A288825

/-! ## A288825.P14657928920542207969

`A002275(n+1)-A178500(A004526(n))`
-/

namespace A288825.P14657928920542207969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (n + 1) - A178500 (A004526 n).toNat

end

end A288825.P14657928920542207969

namespace A288825

/-- `A002275(n+1)-A178500(A004526(n))` -/
def P14657928920542207969.Spec : Prop :=
  ∀ n, P14657928920542207969.a n = A288825 n

end A288825

/-! ## A288825.P9104990174994587134

`A007088(A288827(n))`
-/

namespace A288825.P9104990174994587134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288827 n).toNat

end

end A288825.P9104990174994587134

namespace A288825

/-- `A007088(A288827(n))` -/
def P9104990174994587134.Spec : Prop :=
  ∀ n, P9104990174994587134.a n = A288825 n

end A288825

/-!
# A288826: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 515", based on the 5-celled von Neumann neighborhood.

The programs for A288826, the canonical program `A288826.P8999188853409678325` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288826 has offset 0).

The definition of A288826 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288826.P3829974224071385874

`A285476(n)+A000042(n+1)-A286508(n)`
-/

namespace A288826.P3829974224071385874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285476 n + A000042 (n + 1) - A286508 n

end

end A288826.P3829974224071385874

namespace A288826

/-- `A285476(n)+A000042(n+1)-A286508(n)` -/
def P3829974224071385874.Spec : Prop :=
  ∀ n, P3829974224071385874.a n = A288826 n

end A288826

/-! ## A288826.P3378568442574229610

`A000042(n+1)-A286508(n)%A288769(n)`
-/

namespace A288826.P3378568442574229610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) - Int.tmod (A286508 n) (A288769 n)

end

end A288826.P3378568442574229610

namespace A288826

/-- `A000042(n+1)-A286508(n)%A288769(n)` -/
def P3378568442574229610.Spec : Prop :=
  ∀ n, P3378568442574229610.a n = A288826 n

end A288826

/-! ## A288826.P8999188853409678325

`A094026(2*n+1)-A011557(n+1)%A094026(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288826

/-- `A094026(2*n+1)-A011557(n+1)%A094026(n+1)` -/
def P8999188853409678325.Spec : Prop :=
  ∀ n, P8999188853409678325.a n = A288826 n

theorem P8999188853409678325.correct : P8999188853409678325.Spec := by
  intro n
  simp only [A288826]

end A288826

/-! ## A288826.P9472788708764978754

`A007088(A288828(n))`
-/

namespace A288826.P9472788708764978754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288828 n).toNat

end

end A288826.P9472788708764978754

namespace A288826

/-- `A007088(A288828(n))` -/
def P9472788708764978754.Spec : Prop :=
  ∀ n, P9472788708764978754.a n = A288826 n

end A288826

/-! ## A288826.P3443914964456512451

`A305989(A288827(n))`
-/

namespace A288826.P3443914964456512451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A288827 n).toNat

end

end A288826.P3443914964456512451

namespace A288826

/-- `A305989(A288827(n))` -/
def P3443914964456512451.Spec : Prop :=
  ∀ n, P3443914964456512451.a n = A288826 n

end A288826

/-!
# A288827: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 515", based on the 5-celled von Neumann neighborhood.

The programs for A288827, the canonical program `A288827.P320174240893427926` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288827 has offset 0).

The definition of A288827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288827.P112205942065148464

`ogf((1-4x^2+4x^3+2x^4-4x^5)/(1-3x+6x^3-4x^4))`
-/

namespace A288827.P112205942065148464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -4, 4, 2, -4] [1, -3, 0, 6, -4] n

end

end A288827.P112205942065148464

namespace A288827

/-- `ogf((1-4x^2+4x^3+2x^4-4x^5)/(1-3x+6x^3-4x^4))` -/
def P112205942065148464.Spec : Prop :=
  ∀ n, P112205942065148464.a n = A288827 n

/-- Found by the tactic `generating_function`. -/
theorem P112205942065148464.correct : P112205942065148464.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288827, Nat.add_sub_cancel, A288827.P112205942065148464.a, A288827.P320174240893427926.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A288827

/-! ## A288827.P320174240893427926

`3*a(n-1)-6*a(n-3)+4*a(n-4)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=13, a(4)=27, a(5)=59`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288827

/-- `3*a(n-1)-6*a(n-3)+4*a(n-4)` -/
def P320174240893427926.Spec : Prop :=
  ∀ n, P320174240893427926.a n = A288827 n

theorem P320174240893427926.correct : P320174240893427926.Spec := by
  intro n
  simp only [A288827]

end A288827

/-! ## A288827.P16352775892295826655

`or(1, A126646(n)-A016116(n))`
-/

namespace A288827.P16352775892295826655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A126646 n - A016116 n)

end

end A288827.P16352775892295826655

namespace A288827

/-- `or(1, A126646(n)-A016116(n))` -/
def P16352775892295826655.Spec : Prop :=
  ∀ n, P16352775892295826655.a n = A288827 n

end A288827

/-! ## A288827.P3968535428871345908

`A000079(n+1)-or(1, A016116(n))`
-/

namespace A288827.P3968535428871345908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - Int.lor 1 (A016116 n)

end

end A288827.P3968535428871345908

namespace A288827

/-- `A000079(n+1)-or(1, A016116(n))` -/
def P3968535428871345908.Spec : Prop :=
  ∀ n, P3968535428871345908.a n = A288827 n

end A288827

/-! ## A288827.P7982670719998618278

`A000079(n+1)-or(1, A131572(n))`
-/

namespace A288827.P7982670719998618278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - Int.lor 1 (A131572 n)

end

end A288827.P7982670719998618278

namespace A288827

/-- `A000079(n+1)-or(1, A131572(n))` -/
def P7982670719998618278.Spec : Prop :=
  ∀ n, P7982670719998618278.a n = A288827 n

end A288827

/-! ## A288827.P10707933261197875533

`A000225(n+1)-A155559(A004526(n))`
-/

namespace A288827.P10707933261197875533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) - A155559 (A004526 n).toNat

end

end A288827.P10707933261197875533

namespace A288827

/-- `A000225(n+1)-A155559(A004526(n))` -/
def P10707933261197875533.Spec : Prop :=
  ∀ n, P10707933261197875533.a n = A288827 n

end A288827

/-! ## A288827.P8508265685406386965

`A000079(n+1)-or(1, A000079(A004526(n)))`
-/

namespace A288827.P8508265685406386965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - Int.lor 1 (A000079 (A004526 n).toNat)

end

end A288827.P8508265685406386965

namespace A288827

/-- `A000079(n+1)-or(1, A000079(A004526(n)))` -/
def P8508265685406386965.Spec : Prop :=
  ∀ n, P8508265685406386965.a n = A288827 n

end A288827

/-! ## A288827.P5195008075025464063

`A016116(A317440(n+1))-or(1, A016116(n))`
-/

namespace A288827.P5195008075025464063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (A317440 (n + 1)).toNat - Int.lor 1 (A016116 n)

end

end A288827.P5195008075025464063

namespace A288827

/-- `A016116(A317440(n+1))-or(1, A016116(n))` -/
def P5195008075025464063.Spec : Prop :=
  ∀ n, P5195008075025464063.a n = A288827 n

end A288827

/-! ## A288827.P17056846924369402424

`A081118(ceil(n²/2)+1)`
-/

namespace A288827.P17056846924369402424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081118 (⌈(n ^ 2 : ℚ) / 2⌉ + 1).toNat

end

end A288827.P17056846924369402424

namespace A288827

/-- `A081118(ceil(n²/2)+1)` -/
def P17056846924369402424.Spec : Prop :=
  ∀ n, P17056846924369402424.a n = A288827 n

end A288827

/-! ## A288827.P16916625567126380270

`A043569(A061925(n))-1`
-/

namespace A288827.P16916625567126380270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043569 (A061925 n).toNat - 1

end

end A288827.P16916625567126380270

namespace A288827

/-- `A043569(A061925(n))-1` -/
def P16916625567126380270.Spec : Prop :=
  ∀ n, P16916625567126380270.a n = A288827 n

end A288827

/-! ## A288827.P17604636907825307400

`A224195(A000982(n)+1)-2`
-/

namespace A288827.P17604636907825307400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224195 (A000982 n + 1).toNat - 2

end

end A288827.P17604636907825307400

namespace A288827

/-- `A224195(A000982(n)+1)-2` -/
def P17604636907825307400.Spec : Prop :=
  ∀ n, P17604636907825307400.a n = A288827 n

end A288827

/-! ## A288827.P1457769637946965822

`A354294(n+1)-A025485(n²)`
-/

namespace A288827.P1457769637946965822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354294 (n + 1) - A025485 (n ^ 2)

end

end A288827.P1457769637946965822

namespace A288827

/-- `A354294(n+1)-A025485(n²)` -/
def P1457769637946965822.Spec : Prop :=
  ∀ n, P1457769637946965822.a n = A288827 n

end A288827

/-! ## A288827.P14563186978384818462

`A224195(A004526(n²+1)+1)-2`
-/

namespace A288827.P14563186978384818462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224195 (A004526 (n ^ 2 + 1) + 1).toNat - 2

end

end A288827.P14563186978384818462

namespace A288827

/-- `A224195(A004526(n²+1)+1)-2` -/
def P14563186978384818462.Spec : Prop :=
  ∀ n, P14563186978384818462.a n = A288827 n

end A288827

/-!
# A288828: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 515", based on the 5-celled von Neumann neighborhood.

The programs for A288828, the canonical program `A288828.P4093762577739422167` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288828 has offset 0).

The definition of A288828 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288828.P15653737888007983649

`ogf((1-4x^2+2x^3+8x^4-8x^5)/(1-3x+6x^3-4x^4))`
-/

namespace A288828.P15653737888007983649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -4, 2, 8, -8] [1, -3, 0, 6, -4] n

end

end A288828.P15653737888007983649

namespace A288828

/-- `ogf((1-4x^2+2x^3+8x^4-8x^5)/(1-3x+6x^3-4x^4))` -/
def P15653737888007983649.Spec : Prop :=
  ∀ n, P15653737888007983649.a n = A288828 n

end A288828

/-! ## A288828.P181949155102953779

`3*a(n-1)-6*a(n-3)+4*a(n-4)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=11, a(4)=27, a(5)=55`
-/

namespace A288828.P181949155102953779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 11, 27, 55] fun n a =>
  3 * a (n - 1) - 6 * a (n - 3) + 4 * a (n - 4)

end

end A288828.P181949155102953779

namespace A288828

/-- `3*a(n-1)-6*a(n-3)+4*a(n-4)` -/
def P181949155102953779.Spec : Prop :=
  ∀ n, P181949155102953779.a n = A288828 n

end A288828

/-! ## A288828.P4093762577739422167

`a(n-1)-xor(-A052552(n), a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288828

/-- `a(n-1)-xor(-A052552(n), a(n-1))` -/
def P4093762577739422167.Spec : Prop :=
  ∀ n, P4093762577739422167.a n = A288828 n

theorem P4093762577739422167.correct : P4093762577739422167.Spec := by
  intro n
  simp only [A288828]

end A288828

/-! ## A288828.P757782127049574689

`A134824(n)+A122746(n)`
-/

namespace A288828.P757782127049574689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134824 n + A122746 n

end

end A288828.P757782127049574689

namespace A288828

/-- `A134824(n)+A122746(n)` -/
def P757782127049574689.Spec : Prop :=
  ∀ n, P757782127049574689.a n = A288828 n

end A288828

/-! ## A288828.P6655191901782099289

`A122746(n)-A036563(n)%2`
-/

namespace A288828.P6655191901782099289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122746 n - Int.tmod (A036563 n) 2

end

end A288828.P6655191901782099289

namespace A288828

/-- `A122746(n)-A036563(n)%2` -/
def P6655191901782099289.Spec : Prop :=
  ∀ n, P6655191901782099289.a n = A288828 n

end A288828

/-! ## A288828.P3782373615408828191

`or(A122746(n)-1, A000079(n))`
-/

namespace A288828.P3782373615408828191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A122746 n - 1) (A000079 n)

end

end A288828.P3782373615408828191

namespace A288828

/-- `or(A122746(n)-1, A000079(n))` -/
def P3782373615408828191.Spec : Prop :=
  ∀ n, P3782373615408828191.a n = A288828 n

end A288828

/-! ## A288828.P12253831538163098649

`or(1, A122746(n)-A060576(n))`
-/

namespace A288828.P12253831538163098649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A122746 n - A060576 n)

end

end A288828.P12253831538163098649

namespace A288828

/-- `or(1, A122746(n)-A060576(n))` -/
def P12253831538163098649.Spec : Prop :=
  ∀ n, P12253831538163098649.a n = A288828 n

end A288828

/-! ## A288828.P3504187301016091749

`or(A122746(n)-1, A075195(n+1))`
-/

namespace A288828.P3504187301016091749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A122746 n - 1) (A075195 (n + 1))

end

end A288828.P3504187301016091749

namespace A288828

/-- `or(A122746(n)-1, A075195(n+1))` -/
def P3504187301016091749.Spec : Prop :=
  ∀ n, P3504187301016091749.a n = A288828 n

end A288828

/-! ## A288828.P5789037070733004525

`or(A051437(n), A156589(A065033(n)))`
-/

namespace A288828.P5789037070733004525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A051437 n) (A156589 (A065033 n).toNat)

end

end A288828.P5789037070733004525

namespace A288828

/-- `or(A051437(n), A156589(A065033(n)))` -/
def P5789037070733004525.Spec : Prop :=
  ∀ n, P5789037070733004525.a n = A288828 n

end A288828

/-! ## A288828.P12625347663825092468

`A052955(A060000(2*n+1))-A016116(n+1)`
-/

namespace A288828.P12625347663825092468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A060000 (2 * n + 1)).toNat - A016116 (n + 1)

end

end A288828.P12625347663825092468

namespace A288828

/-- `A052955(A060000(2*n+1))-A016116(n+1)` -/
def P12625347663825092468.Spec : Prop :=
  ∀ n, P12625347663825092468.a n = A288828 n

end A288828

/-! ## A288828.P2456991643685802196

`A000225(n+1)-A027383(n+1)%A027383(n)`
-/

namespace A288828.P2456991643685802196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) - Int.tmod (A027383 (n + 1)) (A027383 n)

end

end A288828.P2456991643685802196

namespace A288828

/-- `A000225(n+1)-A027383(n+1)%A027383(n)` -/
def P2456991643685802196.Spec : Prop :=
  ∀ n, P2456991643685802196.a n = A288828 n

end A288828

/-! ## A288828.P9988581414594594084

`A000225(n+1)-A016116(n+1)%A052955(n)`
-/

namespace A288828.P9988581414594594084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) - Int.tmod (A016116 (n + 1)) (A052955 n)

end

end A288828.P9988581414594594084

namespace A288828

/-- `A000225(n+1)-A016116(n+1)%A052955(n)` -/
def P9988581414594594084.Spec : Prop :=
  ∀ n, P9988581414594594084.a n = A288828 n

end A288828

/-! ## A288828.P11799940708803413143

`or(A000225(n+1)-A016116(n+1), A268956(n+2))`
-/

namespace A288828.P11799940708803413143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000225 (n + 1) - A016116 (n + 1)) (A268956 (n + 2))

end

end A288828.P11799940708803413143

namespace A288828

/-- `or(A000225(n+1)-A016116(n+1), A268956(n+2))` -/
def P11799940708803413143.Spec : Prop :=
  ∀ n, P11799940708803413143.a n = A288828 n

end A288828

/-! ## A288828.P17572857186974447170

`or(A000225(n+1)-A016116(n+1), A016116(2*n))`
-/

namespace A288828.P17572857186974447170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000225 (n + 1) - A016116 (n + 1)) (A016116 (2 * n))

end

end A288828.P17572857186974447170

namespace A288828

/-- `or(A000225(n+1)-A016116(n+1), A016116(2*n))` -/
def P17572857186974447170.Spec : Prop :=
  ∀ n, P17572857186974447170.a n = A288828 n

end A288828

/-! ## A288828.P5128144370449477971

`or(A094024(2*n+1)-A016116(n+1), A016116(2*n))`
-/

namespace A288828.P5128144370449477971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A094024 (2 * n + 1) - A016116 (n + 1)) (A016116 (2 * n))

end

end A288828.P5128144370449477971

namespace A288828

/-- `or(A094024(2*n+1)-A016116(n+1), A016116(2*n))` -/
def P5128144370449477971.Spec : Prop :=
  ∀ n, P5128144370449477971.a n = A288828 n

end A288828

/-! ## A288828.P129728193681367494

`record[xor(A000225(n), A005418(n+1))]`
-/

namespace A288828.P129728193681367494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000225 n) (A005418 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288828.P129728193681367494

namespace A288828

/-- `record[xor(A000225(n), A005418(n+1))]` -/
def P129728193681367494.Spec : Prop :=
  ∀ n, P129728193681367494.a n = A288828 n

end A288828

/-! ## A288828.P7837583113958132592

`or(A288664(2*n+1)-A016116(n+1), A016116(2*n))`
-/

namespace A288828.P7837583113958132592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A288664 (2 * n + 1) - A016116 (n + 1)) (A016116 (2 * n))

end

end A288828.P7837583113958132592

namespace A288828

/-- `or(A288664(2*n+1)-A016116(n+1), A016116(2*n))` -/
def P7837583113958132592.Spec : Prop :=
  ∀ n, P7837583113958132592.a n = A288828 n

end A288828

/-! ## A288828.P16506667033402579449

`or(A288664(2*n+1)-A131572(n+1), A131572(2*n+1))`
-/

namespace A288828.P16506667033402579449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A288664 (2 * n + 1) - A131572 (n + 1)) (A131572 (2 * n + 1))

end

end A288828.P16506667033402579449

namespace A288828

/-- `or(A288664(2*n+1)-A131572(n+1), A131572(2*n+1))` -/
def P16506667033402579449.Spec : Prop :=
  ∀ n, P16506667033402579449.a n = A288828 n

end A288828

/-!
# A288829: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 517", based on the 5-celled von Neumann neighborhood.

The programs for A288829, there is no canonical definition to state claims against.
-/

/-! ## A288829.P14207220116237994931

`A007088(A288831(n))`
-/

namespace A288829.P14207220116237994931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288831 n).toNat

end

end A288829.P14207220116237994931

/-! ## A288829.P9235968298489339109

`A185544(2*A288831(n))`
-/

namespace A288829.P9235968298489339109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288831 n).toNat

end

end A288829.P9235968298489339109

/-! ## A288829.P18295369319537503872

`A288899(A004891(n+1))`
-/

namespace A288829.P18295369319537503872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288899 (A004891 (n + 1)).toNat

end

end A288829.P18295369319537503872

/-!
# A288830: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 517", based on the 5-celled von Neumann neighborhood.

The programs for A288830, there is no canonical definition to state claims against.
-/

/-! ## A288830.P1907422965166830017

`A007088(A288832(n))`
-/

namespace A288830.P1907422965166830017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288832 n).toNat

end

end A288830.P1907422965166830017

/-! ## A288830.P3765391033646476735

`A305989(lcm(2, A288831(n))/2)`
-/

namespace A288830.P3765391033646476735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (SequenceMachineLib.roundAway ((Int.lcm 2 (A288831 n) : ℚ) / 2)).toNat

end

end A288830.P3765391033646476735

/-! ## A288830.P16040120616641942366

`A305989(A288831(n))`
-/

namespace A288830.P16040120616641942366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A288831 n).toNat

end

end A288830.P16040120616641942366

/-! ## A288830.P1100483435099781407

`A185544(2*A288832(n))`
-/

namespace A288830.P1100483435099781407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288832 n).toNat

end

end A288830.P1100483435099781407

/-!
# A288831: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 517", based on the 5-celled von Neumann neighborhood.

The programs for A288831, there is no canonical definition to state claims against.
-/

/-! ## A288831.P1262155101729929075

`or(A122746(n), A341793(A010049(n)))`
-/

namespace A288831.P1262155101729929075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A122746 n) (A341793 ((A010049 n).toNat + 10))

end

end A288831.P1262155101729929075

/-! ## A288831.P1922937977098878950

`or(A077267(A184510(n)), A288901(n))`
-/

namespace A288831.P1922937977098878950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A077267 (A184510 n).toNat) (A288901 n)

end

end A288831.P1922937977098878950

/-! ## A288831.P2189979189762787873

`or(A025462(A291114(n)), A288901(n))`
-/

namespace A288831.P2189979189762787873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A025462 (A291114 n).toNat) (A288901 n)

end

end A288831.P2189979189762787873

/-! ## A288831.P8010480599532643677

`or(A288901(n), A341793(A010049(n)))`
-/

namespace A288831.P8010480599532643677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A288901 n) (A341793 ((A010049 n).toNat + 10))

end

end A288831.P8010480599532643677

/-!
# A288832: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 517", based on the 5-celled von Neumann neighborhood.

The programs for A288832, there is no canonical definition to state claims against.
-/

/-! ## A288832.P8187235202151505989

`A325401(lcm(2, A288831(n))/2)`
-/

namespace A288832.P8187235202151505989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (SequenceMachineLib.roundAway ((Int.lcm 2 (A288831 n) : ℚ) / 2)).toNat

end

end A288832.P8187235202151505989

/-! ## A288832.P1944108259969381788

`A325401(A288831(n))`
-/

namespace A288832.P1944108259969381788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (A288831 n).toNat

end

end A288832.P1944108259969381788

/-! ## A288832.P13490233904389599680

`A030101(A288831(n))`
-/

namespace A288832.P13490233904389599680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A288831 n).toNat

end

end A288832.P13490233904389599680

/-! ## A288832.P2327354027744918953

`A288902(A004891(n+1))`
-/

namespace A288832.P2327354027744918953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288902 (A004891 (n + 1)).toNat

end

end A288832.P2327354027744918953

/-!
# A288834: a(n) = (n+1) * 3^(n-1).

The programs for A288834, the canonical program `A288834.P11438510228507860857` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288834 has offset 1).

The definition of A288834 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+2)*3^n` (program `A288834.P11438510228507860857`, by `A288834.P11438510228507860857.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288834.P11438510228507860857

`(n+2)*3^n`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288834

/-- `(n+2)*3^n` -/
def P11438510228507860857.Spec : Prop :=
  ∀ n, (P11438510228507860857.a n : ℤ) = A288834 (n + 1)

theorem P11438510228507860857.correct : P11438510228507860857.Spec := by
  intro n
  simp only [A288834, Nat.add_sub_cancel]

end A288834

/-! ## A288834.P13826146967836843377

`6*a(n-1)-9*a(n-2)` with `a(0)=2, a(1)=9`
-/

namespace A288834.P13826146967836843377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 9] fun n a =>
  6 * a (n - 1) - 9 * a (n - 2)

end

end A288834.P13826146967836843377

namespace A288834

/-- `6*a(n-1)-9*a(n-2)` -/
def P13826146967836843377.Spec : Prop :=
  ∀ n, P13826146967836843377.a n = A288834 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P13826146967836843377.correct : P13826146967836843377.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A288834, Nat.add_sub_cancel, A288834.P13826146967836843377.a, A288834.P11438510228507860857.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A288834, Nat.add_sub_cancel, A288834.P13826146967836843377.a, A288834.P11438510228507860857.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A288834

/-! ## A288834.P17960259727973234772

`A027471(n+3)/3`
-/

namespace A288834.P17960259727973234772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027471 (n + 3) : ℚ) / 3

end

end A288834.P17960259727973234772

namespace A288834

/-- `A027471(n+3)/3` -/
def P17960259727973234772.Spec : Prop :=
  ∀ n, P17960259727973234772.a n = (A288834 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17960259727973234772.correct : P17960259727973234772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288834] [A288834.P17960259727973234772.a, A288834.P11438510228507860857.a] [A027471, A027471.P8490952223029099495.a]

end A288834

/-! ## A288834.P16306286215862782661

`ogf((2-3x)/(1-6x+9x^2))`
-/

namespace A288834.P16306286215862782661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3] [1, -6, 9] n

end

end A288834.P16306286215862782661

namespace A288834

/-- `ogf((2-3x)/(1-6x+9x^2))` -/
def P16306286215862782661.Spec : Prop :=
  ∀ n, P16306286215862782661.a n = A288834 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16306286215862782661.correct : P16306286215862782661.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A288834, Nat.add_sub_cancel, A288834.P16306286215862782661.a, A288834.P11438510228507860857.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A288834

/-! ## A288834.P5279822173850433880

`3^n/tan(acot(n+2))`
-/

namespace A288834.P5279822173850433880
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℝ) / Real.tan (SequenceMachineLib.acot (n + 2 : ℝ))

end

end A288834.P5279822173850433880

namespace A288834

/-- `3^n/tan(acot(n+2))` -/
def P5279822173850433880.Spec : Prop :=
  ∀ n, P5279822173850433880.a n = (A288834 (n + 1) : ℝ)

end A288834

/-! ## A288834.P6830805892997426723

`3^n/cot(atan(n+2))`
-/

namespace A288834.P6830805892997426723
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℝ) / Real.cot (Real.arctan (n + 2 : ℝ))

end

end A288834.P6830805892997426723

namespace A288834

/-- `3^n/cot(atan(n+2))` -/
def P6830805892997426723.Spec : Prop :=
  ∀ n, P6830805892997426723.a n = (A288834 (n + 1) : ℝ)

end A288834

/-! ## A288834.P11825040646537411003

`C(n+2, n+1)/3^-n`
-/

namespace A288834.P11825040646537411003
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) (n + 1) : ℚ) / (3 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A288834.P11825040646537411003

namespace A288834

/-- `C(n+2, n+1)/3^-n` -/
def P11825040646537411003.Spec : Prop :=
  ∀ n, P11825040646537411003.a n = (A288834 (n + 1) : ℚ)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P11825040646537411003.correct : P11825040646537411003.Spec := by
  intro n
  simp only [A288834, Nat.add_sub_cancel, A288834.P11825040646537411003.a, A288834.P11438510228507860857.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A288834

/-! ## A288834.P13602120171910819556

`(3/(n+1)+3)*a(n-1)` with `a(0)=2`
-/

namespace A288834.P13602120171910819556
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  (3 / (n + 1 : ℚ) + 3) * a (n - 1)

end

end A288834.P13602120171910819556

namespace A288834

/-- `(3/(n+1)+3)*a(n-1)` -/
def P13602120171910819556.Spec : Prop :=
  ∀ n, P13602120171910819556.a n = (A288834 (n + 1) : ℚ)

end A288834

/-! ## A288834.P13267932416400375904

`(n+2)*∑[3*a(n-1)]` with `a(0)=1, a(1)=2`
-/

namespace A288834.P13267932416400375904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288834.P13267932416400375904

namespace A288834

/-- `(n+2)*∑[3*a(n-1)]` -/
def P13267932416400375904.Spec : Prop :=
  ∀ n, (P13267932416400375904.a n : ℤ) = A288834 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13267932416400375904.correct : P13267932416400375904.Spec := by
  sequence_tactic Tactics.keepers_merged [A288834] [A288834.P13267932416400375904.f1, A288834.P13267932416400375904.a, A288834.P11438510228507860857.a] []

end A288834

/-! ## A288834.P12413479143276144353

`(n+2)*record[3*a(n-2)]` with `a(0)=1, a(1)=0`
-/

namespace A288834.P12413479143276144353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  3 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288834.P12413479143276144353

namespace A288834

/-- `(n+2)*record[3*a(n-2)]` -/
def P12413479143276144353.Spec : Prop :=
  ∀ n, (P12413479143276144353.a n : ℤ) = A288834 (n + 1)

end A288834

/-! ## A288834.P9279843307268247526

`a(n-1)+a(n-1)+a(n-1)+3^n` with `a(0)=2`
-/

namespace A288834.P9279843307268247526
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + 3 ^ n))

end

end A288834.P9279843307268247526

namespace A288834

/-- `a(n-1)+a(n-1)+a(n-1)+3^n` -/
def P9279843307268247526.Spec : Prop :=
  ∀ n, (P9279843307268247526.a n : ℤ) = A288834 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P9279843307268247526.correct : P9279843307268247526.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A288834, Nat.add_sub_cancel, A288834.P9279843307268247526.a, A288834.P11438510228507860857.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A288834, Nat.add_sub_cancel, A288834.P9279843307268247526.a, A288834.P11438510228507860857.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A288834

/-! ## A288834.P4788004675975190093

`A027261(n+1)/2`
-/

namespace A288834.P4788004675975190093
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027261 (n + 1) : ℚ) / 2

end

end A288834.P4788004675975190093

namespace A288834

/-- `A027261(n+1)/2` -/
def P4788004675975190093.Spec : Prop :=
  ∀ n, P4788004675975190093.a n = (A288834 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4788004675975190093.correct : P4788004675975190093.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288834] [A288834.P4788004675975190093.a, A288834.P11438510228507860857.a] [A027261, A027261.P6808650977396239567.a]

end A288834

/-! ## A288834.P15784903394855594355

`A159715(n+2)/2`
-/

namespace A288834.P15784903394855594355
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A159715 (n + 2) : ℚ) / 2

end

end A288834.P15784903394855594355

namespace A288834

/-- `A159715(n+2)/2` -/
def P15784903394855594355.Spec : Prop :=
  ∀ n, P15784903394855594355.a n = (A288834 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15784903394855594355.correct : P15784903394855594355.Spec := by
  intro n
  simp only [A288834, Nat.add_sub_cancel, A288834.P15784903394855594355.a, A288834.P11438510228507860857.a, A159715, A159715.P7674003241616951973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288834

/-! ## A288834.P8568634964872046966

`abs((n+2)*A352779(n))`
-/

namespace A288834.P8568634964872046966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n + 2 : ℤ) * A352779 n|

end

end A288834.P8568634964872046966

namespace A288834

/-- `abs((n+2)*A352779(n))` -/
def P8568634964872046966.Spec : Prop :=
  ∀ n, P8568634964872046966.a n = A288834 (n + 1)

end A288834

/-! ## A288834.P9686621968977146441

`A036290(n)+Δ[3^n]`
-/

namespace A288834.P9686621968977146441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036290 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A288834.P9686621968977146441

namespace A288834

/-- `A036290(n)+Δ[3^n]` -/
def P9686621968977146441.Spec : Prop :=
  ∀ n, P9686621968977146441.a n = A288834 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9686621968977146441.correct : P9686621968977146441.Spec := by
  intro n
  simp only [A288834, Nat.add_sub_cancel, A288834.P9686621968977146441.f1, A288834.P9686621968977146441.a, A288834.P11438510228507860857.a, A036290, A036290.P13464595081009669665.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288834

/-! ## A288834.P15521994056028726294

`(n+2)*A008776(n)/2`
-/

namespace A288834.P15521994056028726294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * A008776 n : ℚ) / 2

end

end A288834.P15521994056028726294

namespace A288834

/-- `(n+2)*A008776(n)/2` -/
def P15521994056028726294.Spec : Prop :=
  ∀ n, P15521994056028726294.a n = (A288834 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15521994056028726294.correct : P15521994056028726294.Spec := by
  intro n
  simp only [A288834, Nat.add_sub_cancel, A288834.P15521994056028726294.a, A288834.P11438510228507860857.a, A008776, A008776.P11088121667404015999.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288834

/-! ## A288834.P11395279733151651774

`A027471(n+2)+3^n`
-/

namespace A288834.P11395279733151651774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027471 (n + 2) + (3 ^ n : ℤ)

end

end A288834.P11395279733151651774

namespace A288834

/-- `A027471(n+2)+3^n` -/
def P11395279733151651774.Spec : Prop :=
  ∀ n, P11395279733151651774.a n = A288834 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11395279733151651774.correct : P11395279733151651774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288834] [A288834.P11395279733151651774.a, A288834.P11438510228507860857.a] [A027471, A027471.P8490952223029099495.a]

end A288834

/-! ## A288834.P1152219298524521686

`A064017(n+2)-3^n`
-/

namespace A288834.P1152219298524521686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064017 (n + 2) - (3 ^ n : ℤ)

end

end A288834.P1152219298524521686

namespace A288834

/-- `A064017(n+2)-3^n` -/
def P1152219298524521686.Spec : Prop :=
  ∀ n, P1152219298524521686.a n = A288834 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1152219298524521686.correct : P1152219298524521686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288834] [A288834.P1152219298524521686.a, A288834.P11438510228507860857.a] [A064017, A064017.P1457114385268100959.a, A025192, A025192.P8781029619259186440.a, A027471, A027471.P8490952223029099495.a]

end A288834

/-! ## A288834.P16295094704297685731

`(n+2)*A025192(n+1)/2`
-/

namespace A288834.P16295094704297685731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * A025192 (n + 1) : ℚ) / 2

end

end A288834.P16295094704297685731

namespace A288834

/-- `(n+2)*A025192(n+1)/2` -/
def P16295094704297685731.Spec : Prop :=
  ∀ n, P16295094704297685731.a n = (A288834 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16295094704297685731.correct : P16295094704297685731.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288834] [A288834.P16295094704297685731.a, A288834.P11438510228507860857.a] [A025192, A025192.P8781029619259186440.a]

end A288834

/-! ## A288834.P11722320046448692181

`2*A229472(n+3)-(n+2)`
-/

namespace A288834.P11722320046448692181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A229472 (n + 3) - (n + 2 : ℤ)

end

end A288834.P11722320046448692181

namespace A288834

/-- `2*A229472(n+3)-(n+2)` -/
def P11722320046448692181.Spec : Prop :=
  ∀ n, P11722320046448692181.a n = A288834 (n + 1)

end A288834

/-!
# A288835: a(n) = (1/2!)*3^n*(n+3)*(n).

The programs for A288835, the canonical program `A288835.P15070679721809307286` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288835 has offset 1).

The definition of A288835 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1/2!*3^(n+1)*(n+4)*(n+1)` (program `A288835.P17492186856037625366`, by `A288835.P17492186856037625366.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288835.P17492186856037625366

`1/2!*3^(n+1)*(n+4)*(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A288835.P17492186856037625366
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial 2 : ℚ) * (3 ^ (n + 1) : ℚ) * (n + 4 : ℚ) * (n + 1 : ℚ)

end

end A288835.P17492186856037625366

namespace A288835

/-- `1/2!*3^(n+1)*(n+4)*(n+1)` -/
def P17492186856037625366.Spec : Prop :=
  ∀ n, P17492186856037625366.a n = (A288835 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17492186856037625366.correct : P17492186856037625366.Spec := by
  intro n
  simp only [A288835, Nat.add_sub_cancel, A288835.P17492186856037625366.a, A288835.P15070679721809307286.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288835

/-! ## A288835.P3903043065988631557

`(n+1)*(n+4)*3^(n+1)/2`
-/

namespace A288835.P3903043065988631557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 4) * 3 ^ (n + 1) : ℚ) / 2

end

end A288835.P3903043065988631557

namespace A288835

/-- `(n+1)*(n+4)*3^(n+1)/2` -/
def P3903043065988631557.Spec : Prop :=
  ∀ n, P3903043065988631557.a n = (A288835 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3903043065988631557.correct : P3903043065988631557.Spec := by
  intro n
  simp only [A288835, Nat.add_sub_cancel, A288835.P3903043065988631557.a, A288835.P15070679721809307286.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288835

/-! ## A288835.P12355562507218521324

`lcm(3, ∑[n+2]*3^(n+1))`
-/

namespace A288835.P12355562507218521324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 ((∑ j ∈ Finset.range (n + 1), f1 j) * 3 ^ (n + 1))

end

end A288835.P12355562507218521324

namespace A288835

/-- `lcm(3, ∑[n+2]*3^(n+1))` -/
def P12355562507218521324.Spec : Prop :=
  ∀ n, (P12355562507218521324.a n : ℤ) = A288835 (n + 1)

end A288835

/-! ## A288835.P15409522340921342398

`∑[2+gcd(n, n)]*3^(n+1)`
-/

namespace A288835.P15409522340921342398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + Nat.gcd n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * 3 ^ (n + 1)

end

end A288835.P15409522340921342398

namespace A288835

/-- `∑[2+gcd(n, n)]*3^(n+1)` -/
def P15409522340921342398.Spec : Prop :=
  ∀ n, (P15409522340921342398.a n : ℤ) = A288835 (n + 1)

end A288835

/-! ## A288835.P2663030253676534944

`and(∑[n+2], -1)*3^(n+1)`
-/

namespace A288835.P2663030253676534944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (-1) * (3 ^ (n + 1) : ℤ)

end

end A288835.P2663030253676534944

namespace A288835

/-- `and(∑[n+2], -1)*3^(n+1)` -/
def P2663030253676534944.Spec : Prop :=
  ∀ n, P2663030253676534944.a n = A288835 (n + 1)

end A288835

/-! ## A288835.P15070679721809307286

`(C(n+3, 2)-1)*3^(n+1)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288835

/-- `(C(n+3, 2)-1)*3^(n+1)` -/
def P15070679721809307286.Spec : Prop :=
  ∀ n, P15070679721809307286.a n = A288835 (n + 1)

theorem P15070679721809307286.correct : P15070679721809307286.Spec := by
  intro n
  simp only [A288835, Nat.add_sub_cancel]

end A288835

/-! ## A288835.P6142224880892447123

`3*a(n-1)+(n+2)*3^(n+1)` with `a(0)=6`
-/

namespace A288835.P6142224880892447123
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6] fun n a =>
  3 * a (n - 1) + (n + 2) * 3 ^ (n + 1)

end

end A288835.P6142224880892447123

namespace A288835

/-- `3*a(n-1)+(n+2)*3^(n+1)` -/
def P6142224880892447123.Spec : Prop :=
  ∀ n, (P6142224880892447123.a n : ℤ) = A288835 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6142224880892447123.correct : P6142224880892447123.Spec := by
  sequence_tactic Tactics.keepers_merged [A288835] [A288835.P6142224880892447123.a, A288835.P15070679721809307286.a] []

end A288835

/-! ## A288835.P11588481955334522126

`3^n*A140091(n+1)`
-/

namespace A288835.P11588481955334522126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A140091 (n + 1)

end

end A288835.P11588481955334522126

namespace A288835

/-- `3^n*A140091(n+1)` -/
def P11588481955334522126.Spec : Prop :=
  ∀ n, P11588481955334522126.a n = A288835 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11588481955334522126.correct : P11588481955334522126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288835] [A288835.P11588481955334522126.a, A288835.P15070679721809307286.a] [A140091, A140091.P14997291960642192641.a]

end A288835

/-! ## A288835.P3319659063313580293

`∑[n+2]*A000244(n+1)`
-/

namespace A288835.P3319659063313580293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A000244 (n + 1)

end

end A288835.P3319659063313580293

namespace A288835

/-- `∑[n+2]*A000244(n+1)` -/
def P3319659063313580293.Spec : Prop :=
  ∀ n, P3319659063313580293.a n = A288835 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3319659063313580293.correct : P3319659063313580293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288835] [A288835.P3319659063313580293.f1, A288835.P3319659063313580293.a, A288835.P15070679721809307286.a] [A000244, A000244.P17162167222172810417.a]

end A288835

/-! ## A288835.P16866487751268160045

`3^(n+1)*A000096(n+1)`
-/

namespace A288835.P16866487751268160045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) : ℤ) * A000096 (n + 1)

end

end A288835.P16866487751268160045

namespace A288835

/-- `3^(n+1)*A000096(n+1)` -/
def P16866487751268160045.Spec : Prop :=
  ∀ n, P16866487751268160045.a n = A288835 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16866487751268160045.correct : P16866487751268160045.Spec := by
  intro n
  simp only [A288835, Nat.add_sub_cancel, A288835.P16866487751268160045.a, A288835.P15070679721809307286.a, A000096, A000096.P6925830517264718723.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288835

/-! ## A288835.P4886309056920681546

`∑[n+2]*Δ[A007051(n+1)]`
-/

namespace A288835.P4886309056920681546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * (f2 (n + 1) - f2 n)

end

end A288835.P4886309056920681546

namespace A288835

/-- `∑[n+2]*Δ[A007051(n+1)]` -/
def P4886309056920681546.Spec : Prop :=
  ∀ n, P4886309056920681546.a n = A288835 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4886309056920681546.correct : P4886309056920681546.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288835] [A288835.P4886309056920681546.f1, A288835.P4886309056920681546.f2, A288835.P4886309056920681546.a, A288835.P15070679721809307286.a] [A007051, A007051.P7538091996316338365.a]

end A288835

/-! ## A288835.P14016845591607205588

`A027472(n+4)-A000244(n+1)`
-/

namespace A288835.P14016845591607205588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027472 (n + 4) - A000244 (n + 1)

end

end A288835.P14016845591607205588

namespace A288835

/-- `A027472(n+4)-A000244(n+1)` -/
def P14016845591607205588.Spec : Prop :=
  ∀ n, P14016845591607205588.a n = A288835 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14016845591607205588.correct : P14016845591607205588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288835] [A288835.P14016845591607205588.a, A288835.P15070679721809307286.a] [A000244, A000244.P17162167222172810417.a, A027472, A027472.P10528694330442229026.a]

end A288835

/-! ## A288835.P2999729053883966071

`2*A069515(n+2)-A129530(n+1)`
-/

namespace A288835.P2999729053883966071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A069515 (n + 2) - A129530 (n + 1)

end

end A288835.P2999729053883966071

namespace A288835

/-- `2*A069515(n+2)-A129530(n+1)` -/
def P2999729053883966071.Spec : Prop :=
  ∀ n, P2999729053883966071.a n = A288835 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2999729053883966071.correct : P2999729053883966071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288835] [A288835.P2999729053883966071.a, A288835.P15070679721809307286.a] [A069515, A069515.P13378998557004900445.a, A129530, A129530.P15859394819639315620.a]

end A288835

/-! ## A288835.P16801458367481222034

`A027472(n+4)-A056449(2*n+1)`
-/

namespace A288835.P16801458367481222034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027472 (n + 4) - A056449 (2 * n + 1)

end

end A288835.P16801458367481222034

namespace A288835

/-- `A027472(n+4)-A056449(2*n+1)` -/
def P16801458367481222034.Spec : Prop :=
  ∀ n, P16801458367481222034.a n = A288835 (n + 1)

end A288835

/-! ## A288835.P10724529075483749990

`A036068(n+1)/A036068(n)*A027472(n+3)`
-/

namespace A288835.P10724529075483749990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036068 (n + 1) : ℚ) / (A036068 n : ℚ) * (A027472 (n + 3) : ℚ)

end

end A288835.P10724529075483749990

namespace A288835

/-- `A036068(n+1)/A036068(n)*A027472(n+3)` -/
def P10724529075483749990.Spec : Prop :=
  ∀ n, P10724529075483749990.a n = (A288835 (n + 1) : ℚ)

end A288835

/-! ## A288835.P16536076617800456

`A036290(n+1)+A000217(n+1)*A000244(n+1)`
-/

namespace A288835.P16536076617800456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036290 (n + 1) + A000217 (n + 1) * A000244 (n + 1)

end

end A288835.P16536076617800456

namespace A288835

/-- `A036290(n+1)+A000217(n+1)*A000244(n+1)` -/
def P16536076617800456.Spec : Prop :=
  ∀ n, P16536076617800456.a n = A288835 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16536076617800456.correct : P16536076617800456.Spec := by
  intro n
  simp only [A288835, Nat.add_sub_cancel, A288835.P16536076617800456.a, A288835.P15070679721809307286.a, A000217, A000217.P10269402890581615239.a, A000244, A000244.P17162167222172810417.a, A036290, A036290.P13464595081009669665.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288835

/-! ## A288835.P12919407653835549629

`A000244(n+1)*A253145(n+1)-A000244(n+1)`
-/

namespace A288835.P12919407653835549629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (n + 1) * A253145 (n + 1) - A000244 (n + 1)

end

end A288835.P12919407653835549629

namespace A288835

/-- `A000244(n+1)*A253145(n+1)-A000244(n+1)` -/
def P12919407653835549629.Spec : Prop :=
  ∀ n, P12919407653835549629.a n = A288835 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12919407653835549629.correct : P12919407653835549629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288835] [A288835.P12919407653835549629.a, A288835.P15070679721809307286.a] [A000244, A000244.P17162167222172810417.a, A253145, A253145.P11100362844238910885.a]

end A288835

/-! ## A288835.P8838897755254068637

`A036290(n+1)+A116138(n+1)/2`
-/

namespace A288835.P8838897755254068637
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036290 (n + 1) : ℚ) + (A116138 (n + 1) : ℚ) / 2

end

end A288835.P8838897755254068637

namespace A288835

/-- `A036290(n+1)+A116138(n+1)/2` -/
def P8838897755254068637.Spec : Prop :=
  ∀ n, P8838897755254068637.a n = (A288835 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8838897755254068637.correct : P8838897755254068637.Spec := by
  intro n
  simp only [A288835, Nat.add_sub_cancel, A288835.P8838897755254068637.a, A288835.P15070679721809307286.a, A036290, A036290.P13464595081009669665.a, A116138, A116138.P12016771194482355886.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288835

/-! ## A288835.P573327759215342194

`A006043(n+1)/2-A000244(n+1)`
-/

namespace A288835.P573327759215342194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006043 (n + 1) : ℚ) / 2 - (A000244 (n + 1) : ℚ)

end

end A288835.P573327759215342194

namespace A288835

/-- `A006043(n+1)/2-A000244(n+1)` -/
def P573327759215342194.Spec : Prop :=
  ∀ n, P573327759215342194.a n = (A288835 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P573327759215342194.correct : P573327759215342194.Spec := by
  intro n
  simp only [A288835, Nat.add_sub_cancel, A288835.P573327759215342194.a, A288835.P15070679721809307286.a, A000244, A000244.P17162167222172810417.a, A006043, A006043.P694516092793321870.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288835

/-! ## A288835.P14943864832529536281

`A116138(n+1)-A128797(n+1)/2`
-/

namespace A288835.P14943864832529536281
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116138 (n + 1) : ℚ) - (A128797 (n + 1) : ℚ) / 2

end

end A288835.P14943864832529536281

namespace A288835

/-- `A116138(n+1)-A128797(n+1)/2` -/
def P14943864832529536281.Spec : Prop :=
  ∀ n, P14943864832529536281.a n = (A288835 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14943864832529536281.correct : P14943864832529536281.Spec := by
  intro n
  simp only [A288835, Nat.add_sub_cancel, A288835.P14943864832529536281.a, A288835.P15070679721809307286.a, A116138, A116138.P12016771194482355886.a, A128797, A128797.P16414781802524646076.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A288835

/-!
# A288836: a(n) = (1/3!)*3^(n+1)*(n+5)*(n+1)*(n).

The programs for A288836, the canonical program `A288836.P17927164926113450996` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288836 has offset 1).

The definition of A288836 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1/3!*3^(n+2)*(n+6)*(n+2)*(n+1)` (program `A288836.P10666888256854179619`, by `A288836.P10666888256854179619.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288836.P10666888256854179619

`1/3!*3^(n+2)*(n+6)*(n+2)*(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A288836.P10666888256854179619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial 3 : ℚ) * (3 ^ (n + 2) : ℚ) * (n + 6 : ℚ) * (n + 2 : ℚ) * (n + 1 : ℚ)

end

end A288836.P10666888256854179619

namespace A288836

/-- `1/3!*3^(n+2)*(n+6)*(n+2)*(n+1)` -/
def P10666888256854179619.Spec : Prop :=
  ∀ n, P10666888256854179619.a n = (A288836 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10666888256854179619.correct : P10666888256854179619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288836] [A288836.P10666888256854179619.a, A288836.P17927164926113450996.a] [A129530, A129530.P15859394819639315620.a]

end A288836

/-! ## A288836.P4043594117800811720

`3^(n+2)*∑[∑[n+2]]`
-/

namespace A288836.P4043594117800811720
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ (n + 2) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A288836.P4043594117800811720

namespace A288836

/-- `3^(n+2)*∑[∑[n+2]]` -/
def P4043594117800811720.Spec : Prop :=
  ∀ n, (P4043594117800811720.a n : ℤ) = A288836 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4043594117800811720.correct : P4043594117800811720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288836] [A288836.P4043594117800811720.f2, A288836.P4043594117800811720.f1, A288836.P4043594117800811720.a, A288836.P17927164926113450996.a] [A129530, A129530.P15859394819639315620.a]

end A288836

/-! ## A288836.P15666879770557920801

`(n+6)*A116138(n+1)/2`
-/

namespace A288836.P15666879770557920801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 6 : ℤ) * A116138 (n + 1) : ℚ) / 2

end

end A288836.P15666879770557920801

namespace A288836

/-- `(n+6)*A116138(n+1)/2` -/
def P15666879770557920801.Spec : Prop :=
  ∀ n, P15666879770557920801.a n = (A288836 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15666879770557920801.correct : P15666879770557920801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A288836] [A288836.P15666879770557920801.a, A288836.P17927164926113450996.a] [A116138, A116138.P12016771194482355886.a, A129530, A129530.P15859394819639315620.a]

end A288836

/-! ## A288836.P17927164926113450996

`(n+7)*A129530(n+2)-A129530(n+2)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288836

/-- `(n+7)*A129530(n+2)-A129530(n+2)` -/
def P17927164926113450996.Spec : Prop :=
  ∀ n, P17927164926113450996.a n = A288836 (n + 1)

theorem P17927164926113450996.correct : P17927164926113450996.Spec := by
  intro n
  simp only [A288836, Nat.add_sub_cancel]

end A288836

/-!
# A288838: a(n) = (1/4!)*3^(n+2)*(n+7)*(n+2)*(n+1)*(n).

The programs for A288838, the canonical program `A288838.P10104175603550825633` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288838 has offset 1).

The definition of A288838 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288838.P10104175603550825633

`1/4!*3^(n+3)*(n+8)*(n+3)*(n+2)*(n+1)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288838

/-- `1/4!*3^(n+3)*(n+8)*(n+3)*(n+2)*(n+1)` -/
def P10104175603550825633.Spec : Prop :=
  ∀ n, P10104175603550825633.a n = (A288838 (n + 1) : ℚ)

end A288838

/-! ## A288838.P3405546629303053357

`3^(n+1)*3*(n+1)*(n+2)*(n+3)*(n+8)/8`
-/

namespace A288838.P3405546629303053357
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) * 3 * (n + 1) * (n + 2) * (n + 3) * (n + 8) : ℚ) / 8

end

end A288838.P3405546629303053357

namespace A288838

/-- `3^(n+1)*3*(n+1)*(n+2)*(n+3)*(n+8)/8` -/
def P3405546629303053357.Spec : Prop :=
  ∀ n, P3405546629303053357.a n = (A288838 (n + 1) : ℚ)

end A288838

/-! ## A288838.P14852672789361004829

`∑[A055998(n+4)/2*A116138(n+1)]`
-/

namespace A288838.P14852672789361004829
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055998 (n + 4) : ℚ) / 2 * (A116138 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288838.P14852672789361004829

namespace A288838

/-- `∑[A055998(n+4)/2*A116138(n+1)]` -/
def P14852672789361004829.Spec : Prop :=
  ∀ n, P14852672789361004829.a n = (A288838 (n + 1) : ℚ)

end A288838

/-!
# A288841: Number of matchings in the n-barbell graph.

The programs for A288841, the canonical program `A288841.P3607955811981306337` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288841 has offset 1).

The definition of A288841 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288841.P3607955811981306337

`A000085(n+1)²+A000085(n)²`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288841

/-- `A000085(n+1)²+A000085(n)²` -/
def P3607955811981306337.Spec : Prop :=
  ∀ n, P3607955811981306337.a n = A288841 (n + 1)

theorem P3607955811981306337.correct : P3607955811981306337.Spec := by
  intro n
  simp only [A288841, Nat.add_sub_cancel]

end A288841

/-! ## A288841.P1128223549549337815

`A111883(1+n)+A111883(n)`
-/

namespace A288841.P1128223549549337815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111883 (1 + n) + A111883 n

end

end A288841.P1128223549549337815

namespace A288841

/-- `A111883(1+n)+A111883(n)` -/
def P1128223549549337815.Spec : Prop :=
  ∀ n, P1128223549549337815.a n = A288841 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1128223549549337815.correct : P1128223549549337815.Spec := by
  intro n
  simp only [A288841, Nat.add_sub_cancel, A288841.P1128223549549337815.a, A288841.P3607955811981306337.a, A000085, A000085.P6317799103021482191.a, A111883, A111883.P5174649499070392793.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A288841

/-!
# A288842: Triangle (sans apex) of coefficients of terms of the form (eM_1)^j*(eM_2)^k re construction of triangle A287768.

The programs for A288842, there is no canonical definition to state claims against.
-/

/-! ## A288842.P12276440621423190269

`A029635(1+n)*A098355(A083920(n))`
-/

namespace A288842.P12276440621423190269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029635 (1 + n) * A098355 (A083920 n).toNat

end

end A288842.P12276440621423190269

/-! ## A288842.P14893171304940094282

`A029635(n+1)/A007318(n+1)*A055373(n+1)`
-/

namespace A288842.P14893171304940094282
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029635 (n + 1) : ℚ) / (A007318 (n + 1) : ℚ) * (A055373 (n + 1) : ℚ)

end

end A288842.P14893171304940094282

/-!
# A288845: Values of n such that 4^n ends in n, or expomorphic numbers in base 4.

The programs for A288845, there is no canonical definition to state claims against.
-/

/-! ## A288845.P13527349342278387166

`∑[record[A011557(n)*A133614(n)]]`
-/

namespace A288845.P13527349342278387166
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n * A133614 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288845.P13527349342278387166

/-! ## A288845.P6361765890672488099

`∑[A000027(A290545(n))*A133614(n)]`
-/

namespace A288845.P6361765890672488099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A290545 n).toNat * A133614 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288845.P6361765890672488099

/-!
# A288849: Number of distinct rational numbers that can be obtained in n steps by a straight-line program (SLP) starting at 1 using addition, subtraction, multiplication and division.

The programs for A288849, there is no canonical definition to state claims against.
-/

/-! ## A288849.P4480868749315754799

`∑[A255072(A289383(n))+1]`
-/

namespace A288849.P4480868749315754799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255072 (A289383 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288849.P4480868749315754799

/-! ## A288849.P6598127894089579953

`A003714(n)+∑[A144728(A327647(n+1))]`
-/

namespace A288849.P6598127894089579953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144728 (A327647 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003714 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288849.P6598127894089579953

/-!
# A288850: Number of distinct nonnegative rational numbers that can be obtained in n steps by a straight-line program (SLP) starting at 1 using addition, subtraction, multiplication and division.

The programs for A288850, there is no canonical definition to state claims against.
-/

/-! ## A288850.P16420985399846818918

`A325954(A317787(2*(n+1)))+n+1+floor(sqrt(2*(n+1))-1/2)`
-/

namespace A288850.P16420985399846818918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325954 (A317787 (2 * (n + 1))).toNat + ((n + 1 : ℤ) + ⌊Real.sqrt (2 * (n + 1) : ℝ) - ((1 : ℚ) / 2 : ℝ)⌋)

end

end A288850.P16420985399846818918

/-! ## A288850.P14608532868707619375

`A192945(n)+A001222(A034385(n))`
-/

namespace A288850.P14608532868707619375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192945 n + A001222 (A034385 n).toNat

end

end A288850.P14608532868707619375

/-!
# A288851: Exponents a(1), a(2), ... such that E_6, 1 - 504*q - 16632*q^2 - ... (A013973) is equal to (1-q)^a(1) (1-q^2)^a(2) (1-q^3)^a(3) ... .

The programs for A288851, there is no canonical definition to state claims against.
-/

/-! ## A288851.P15376189055825066511

`12*A289396(n+1)`
-/

namespace A288851.P15376189055825066511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A289396 (n + 1)

end

end A288851.P15376189055825066511

/-! ## A288851.P4483146541299796783

`A289061(n+1)/2+12`
-/

namespace A288851.P4483146541299796783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289061 (n + 1) : ℚ) / 2 + 12

end

end A288851.P4483146541299796783

/-! ## A288851.P3741529975006361341

`A289024(n+1)-A110163(n+1)`
-/

namespace A288851.P3741529975006361341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289024 (n + 1) - A110163 (n + 1)

end

end A288851.P3741529975006361341

/-! ## A288851.P2754179754010878008

`A289029(n+1)-A288471(n+1)`
-/

namespace A288851.P2754179754010878008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289029 (n + 1) - A288471 (n + 1)

end

end A288851.P2754179754010878008

/-!
# A288853: Triangle read by rows: T(n,k) is the number of surjective linear mappings from an n-dimensional vector space over F_2 onto a k-dimensional vector space, n>=0, 0<=k<=n.

The programs for A288853, the canonical program `A288853.P17913150628851843081` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288853 has offset 0).

The definition of A288853 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022166, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A288853.P17913150628851843081

`A002884(col(n))*A022166(C(row(n)+1, 2)+col(n))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A288853

/-- `A002884(col(n))*A022166(C(row(n)+1, 2)+col(n))` -/
def P17913150628851843081.Spec : Prop :=
  ∀ n, P17913150628851843081.a n = A288853 n

theorem P17913150628851843081.correct : P17913150628851843081.Spec := by
  intro n
  simp only [A288853]

end A288853

/-! ## A288853.P492208843960765857

`A286331(n)/A022166(n)`
-/

namespace A288853.P492208843960765857
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A286331 n : ℚ) / (A022166 n : ℚ)

end

end A288853.P492208843960765857

namespace A288853

/-- `A286331(n)/A022166(n)` -/
def P492208843960765857.Spec : Prop :=
  ∀ n, P492208843960765857.a n = (A288853 n : ℚ)

end A288853

/-! ## A288853.P5594058923365227780

`A348622(n)/A117401(n)`
-/

namespace A288853.P5594058923365227780
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A348622 n : ℚ) / (A117401 n : ℚ)

end

end A288853.P5594058923365227780

namespace A288853

/-- `A348622(n)/A117401(n)` -/
def P5594058923365227780.Spec : Prop :=
  ∀ n, P5594058923365227780.a n = (A288853 n : ℚ)

end A288853

/-! ## A288853.P15596720697012431119

`gcd(A286331(n), A348622(n))`
-/

namespace A288853.P15596720697012431119
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A286331 n) (A348622 n)

end

end A288853.P15596720697012431119

namespace A288853

/-- `gcd(A286331(n), A348622(n))` -/
def P15596720697012431119.Spec : Prop :=
  ∀ n, (P15596720697012431119.a n : ℤ) = A288853 n

end A288853

/-! ## A288853.P9803738918334852652

`A348622(n)/sqrt(A118185(n))`
-/

namespace A288853.P9803738918334852652
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A348622 n : ℝ) / Real.sqrt (A118185 n : ℝ)

end

end A288853.P9803738918334852652

namespace A288853

/-- `A348622(n)/sqrt(A118185(n))` -/
def P9803738918334852652.Spec : Prop :=
  ∀ n, P9803738918334852652.a n = (A288853 n : ℝ)

end A288853

/-!
# A288854: The unique longest sequence of squares where each number (after the first) is obtained by prefixing a single digit to its predecessor.

The programs for A288854, there is no canonical definition to state claims against.
-/

/-! ## A288854.P8029654666067740538

`record[(5*A157405(n))²]`
-/

namespace A288854.P8029654666067740538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * A157405 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288854.P8029654666067740538

/-!
# A288855: 1-limiting word of the mapping 00->1000, 10->011, starting with 00.

The programs for A288855, there is no canonical definition to state claims against.
-/

/-! ## A288855.P7584880650445433304

`Δ[fp[A288857(n+1)]]`
-/

namespace A288855.P7584880650445433304
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288857 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288855.P7584880650445433304

/-! ## A288855.P4554002169714621518

`char[comp[A288856(1+n)-1]]`
-/

namespace A288855.P4554002169714621518
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288856 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288855.P4554002169714621518

/-! ## A288855.P1369944575670234825

`1-char[A288856(n+1)-1]`
-/

namespace A288855.P1369944575670234825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288856 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288855.P1369944575670234825

/-! ## A288855.P3069831913979813395

`char[comp[A288856(Δ[n²]-n)]-1]`
-/

namespace A288855.P3069831913979813395
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288856 ((f3 (n + 1) : ℤ) - (f3 n : ℤ) - (n : ℤ)).toNat

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288855.P3069831913979813395

/-! ## A288855.P5952844704169146889

`char[record[A288857(A344180(n))]-1]`
-/

namespace A288855.P5952844704169146889
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288857 (A344180 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288855.P5952844704169146889

/-! ## A288855.P6721498709498527645

`abs(char[A288856(A028310(n))-1]-1)`
-/

namespace A288855.P6721498709498527645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288856 (A028310 n).toNat - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - 1|

end

end A288855.P6721498709498527645

/-!
# A288856: Positions of 0 in A288855; complement of A288857.

The programs for A288856, there is no canonical definition to state claims against.
-/

/-! ## A288856.P11052755840821858385

`comp[A288857(n+1)-1]+1`
-/

namespace A288856.P11052755840821858385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288857 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288856.P11052755840821858385

/-! ## A288856.P16110026498419236413

`eq[0, A288855(n+1)]+1`
-/

namespace A288856.P16110026498419236413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288855 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288856.P16110026498419236413

/-! ## A288856.P2647387043972750766

`eq[0, A288855(A028310(n))]`
-/

namespace A288856.P2647387043972750766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288855 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288856.P2647387043972750766

/-! ## A288856.P13520676055266351009

`A020725(eq[0, A288855(n+1)])`
-/

namespace A288856.P13520676055266351009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288856.P13520676055266351009

/-! ## A288856.P9046875918798315598

`eq[char[A288857(n+1)], A000007(n)]`
-/

namespace A288856.P9046875918798315598
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288857 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288856.P9046875918798315598

/-! ## A288856.P5280541994790968362

`eq[char[A288857(n+1)], A091225(2*(n+1))]`
-/

namespace A288856.P5280541994790968362
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288857 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091225 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288856.P5280541994790968362

/-!
# A288857: Positions of 1 in A288855; complement of A288856.

The programs for A288857, there is no canonical definition to state claims against.
-/

/-! ## A288857.P9784391811412187355

`comp[A288856(1+n)-1]+1`
-/

namespace A288857.P9784391811412187355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288856 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288857.P9784391811412187355

/-! ## A288857.P3665940250259563425

`lt[0, A288855(n+1)]+1`
-/

namespace A288857.P3665940250259563425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288855 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288857.P3665940250259563425

/-! ## A288857.P12903008029754286658

`eq[1, A288855(1+n)]+1`
-/

namespace A288857.P12903008029754286658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288855 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288857.P12903008029754286658

/-! ## A288857.P11090093060337769340

`lt[0, n*A288855(A028310(n))]`
-/

namespace A288857.P11090093060337769340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288855 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A288857.P11090093060337769340

/-! ## A288857.P12880439537879903409

`record[A000027(n+1)*A288855(n+1)]`
-/

namespace A288857.P12880439537879903409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A288855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288857.P12880439537879903409

/-! ## A288857.P2264347827869127846

`record[A038722(A038722(n+1))*A288855(n+1)]`
-/

namespace A288857.P2264347827869127846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (A038722 (n + 1)).toNat * A288855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288857.P2264347827869127846

/-! ## A288857.P10811984371226320036

`eq[char[A288856(n+1)], A091225(2*(n+1))]`
-/

namespace A288857.P10811984371226320036
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288856 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091225 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288857.P10811984371226320036

/-! ## A288857.P2746925205874181787

`record[A008619(n)*A288855(A008619(n))]`
-/

namespace A288857.P2746925205874181787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n * A288855 (A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288857.P2746925205874181787

/-! ## A288857.P2623872842274038269

`record[A000463(2*n+1)*A288855(n+1)]`
-/

namespace A288857.P2623872842274038269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (2 * n + 1) * A288855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288857.P2623872842274038269

/-! ## A288857.P6503837638043595209

`record[A268385(A268385(n+1))*A288855(n+1)]`
-/

namespace A288857.P6503837638043595209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268385 (A268385 (n + 1)).toNat * A288855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288857.P6503837638043595209

/-!
# A288858: 2-limiting word of the mapping 00->1000, 10->011, starting with 00.

The programs for A288858, there is no canonical definition to state claims against.
-/

/-! ## A288858.P6999285742156375625

`Δ[fp[A288860(n+1)]]`
-/

namespace A288858.P6999285742156375625
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288860 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288858.P6999285742156375625

/-! ## A288858.P6287274814945569143

`char[comp[A288859(1+n)-1]]`
-/

namespace A288858.P6287274814945569143
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288859 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288858.P6287274814945569143

/-! ## A288858.P1368850754219893714

`1-char[A288859(xor(1, n)+1)-1]`
-/

namespace A288858.P1368850754219893714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288859 (Nat.xor 1 n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288858.P1368850754219893714

/-! ## A288858.P8293822175551170215

`1-char[A288859(abs(xor(n, -2)))-1]`
-/

namespace A288858.P8293822175551170215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288859 |Int.xor (n : ℤ) (-2)|.toNat - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288858.P8293822175551170215

/-! ## A288858.P16421822432034512236

`(char[A288859(round(sqrt(n²+1)))-1]-1)²`
-/

namespace A288858.P16421822432034512236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288859 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - 1) ^ 2

end

end A288858.P16421822432034512236

/-! ## A288858.P4598419162416332140

`xor(1, char[A288859(A344180(n))-1])`
-/

namespace A288858.P4598419162416332140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288859 (A344180 n).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A288858.P4598419162416332140

/-! ## A288858.P16031537542466189062

`1-char[A288859(A344180(n+1))-1]`
-/

namespace A288858.P16031537542466189062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288859 (A344180 (n + 1)).toNat - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288858.P16031537542466189062

/-! ## A288858.P7904869185721063911

`A000040(n+1)%2-char[A288859(n+2)-1]`
-/

namespace A288858.P7904869185721063911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288859 (n + 2) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 2 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A288858.P7904869185721063911

/-! ## A288858.P5223862371706058312

`(char[A288859(A344180(n))-1]-1)^A062383(n)`
-/

namespace A288858.P5223862371706058312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288859 (A344180 n).toNat - 1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - 1 : ℚ) ^ (A062383 n : ℤ)

end

end A288858.P5223862371706058312

/-!
# A288859: Positions of 0 in A288858; complement of A288860.

The programs for A288859, there is no canonical definition to state claims against.
-/

/-! ## A288859.P5482575378040260202

`comp[A288860(n+1)-1]+1`
-/

namespace A288859.P5482575378040260202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288860 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288859.P5482575378040260202

/-! ## A288859.P3934845337484059914

`eq[0, A288858(n+1)]+1`
-/

namespace A288859.P3934845337484059914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288858 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288859.P3934845337484059914

/-! ## A288859.P16674942224422171491

`lt[n*A288858(A028310(n)), n]`
-/

namespace A288859.P16674942224422171491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288858 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A288859.P16674942224422171491

/-! ## A288859.P12354437938293132892

`eq[char[A288860(n+1)], A091225(2*(n+1))]`
-/

namespace A288859.P12354437938293132892
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288860 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091225 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288859.P12354437938293132892

/-! ## A288859.P9460454268572989078

`eq[A000007(n), A288858(A028310(n))]`
-/

namespace A288859.P9460454268572989078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288858 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288859.P9460454268572989078

/-! ## A288859.P14453889647047481953

`eq[A000038(n), A288858(A028310(n))]`
-/

namespace A288859.P14453889647047481953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288858 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288859.P14453889647047481953

/-! ## A288859.P10718930766049641611

`eq[A000007(n), A288858(A065033(2*n))]`
-/

namespace A288859.P10718930766049641611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288858 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288859.P10718930766049641611

/-! ## A288859.P9393465586610379157

`eq[A000038(n), A288858(A065033(2*n))]`
-/

namespace A288859.P9393465586610379157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288858 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288859.P9393465586610379157

/-!
# A288860: Positions of 1 in A288858; complement of A288859.

The programs for A288860, there is no canonical definition to state claims against.
-/

/-! ## A288860.P15331933413767261317

`comp[A288859(1+n)-1]+1`
-/

namespace A288860.P15331933413767261317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288859 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288860.P15331933413767261317

/-! ## A288860.P16375987540919872717

`eq[1, A288858(1+n)]+1`
-/

namespace A288860.P16375987540919872717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288858 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288860.P16375987540919872717

/-! ## A288860.P10744880736594376283

`record[(2+n)*A288858(n+2)]`
-/

namespace A288860.P10744880736594376283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 + n : ℤ) * A288858 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288860.P10744880736594376283

/-! ## A288860.P5353383964923892862

`lt[1, 2*A288858(n+1)]+1`
-/

namespace A288860.P5353383964923892862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A288858 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288860.P5353383964923892862

/-! ## A288860.P15303111649007707031

`lt[0, A288858(A028310(n))]`
-/

namespace A288860.P15303111649007707031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288858 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A288860.P15303111649007707031

/-! ## A288860.P15460317707164932680

`filter[A344180(n), A288858(#)]`
-/

namespace A288860.P15460317707164932680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288858 (f1 j).toNat = 1) n)

end

end A288860.P15460317707164932680

/-! ## A288860.P8773494777367375508

`A020725(eq[1, A288858(n+1)])`
-/

namespace A288860.P8773494777367375508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288858 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288860.P8773494777367375508

/-! ## A288860.P2665407400133507828

`eq[1, A288858(A000007(n)+n)]`
-/

namespace A288860.P2665407400133507828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288858 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288860.P2665407400133507828

/-! ## A288860.P2996599459465190922

`eq[char[A288859(n+1)], A000007(n)]`
-/

namespace A288860.P2996599459465190922
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288859 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288860.P2996599459465190922

/-! ## A288860.P1033514283186037433

`eq[char[A288859(n+1)], A000038(n)]`
-/

namespace A288860.P1033514283186037433
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288859 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288860.P1033514283186037433

/-! ## A288860.P341682026340818975

`filter[A092942(n+1), A288858(#)]`
-/

namespace A288860.P341682026340818975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288858 (f1 j).toNat = 1) n)

end

end A288860.P341682026340818975

/-! ## A288860.P3561702124757536942

`filter[A133622(n+1), A288858(#)]`
-/

namespace A288860.P3561702124757536942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288858 (f1 j).toNat = 1) n)

end

end A288860.P3561702124757536942

/-! ## A288860.P3777844317605987544

`filter[A152271(n), A288858(#)]`
-/

namespace A288860.P3777844317605987544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288858 (f1 j).toNat = 1) n)

end

end A288860.P3777844317605987544

/-! ## A288860.P1331657605986639285

`filter[A158416(n), A288858(#)]`
-/

namespace A288860.P1331657605986639285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288858 (f1 j).toNat = 1) n)

end

end A288860.P1331657605986639285

/-! ## A288860.P2581973754384919377

`eq[1, A288858(A065033(2*n))]`
-/

namespace A288860.P2581973754384919377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288858 (A065033 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288860.P2581973754384919377

/-! ## A288860.P7660394717795116706

`filter[A144112(2*n+1), A288858(#)]`
-/

namespace A288860.P7660394717795116706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144112 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288858 (f1 j).toNat = 1) n)

end

end A288860.P7660394717795116706

/-! ## A288860.P9131723863555116771

`filter[A051340(n), A288858(#)]`
-/

namespace A288860.P9131723863555116771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051340 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288858 (f1 j).toNat = 1) n)

end

end A288860.P9131723863555116771

/-! ## A288860.P9818639787845263556

`filter[A130296(n+1), A288858(#)]`
-/

namespace A288860.P9818639787845263556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288858 (f1 j).toNat = 1) n)

end

end A288860.P9818639787845263556

/-!
# A288861: 3-limiting word of the mapping 00->1000, 10->011, starting with 00.

The programs for A288861, there is no canonical definition to state claims against.
-/

/-! ## A288861.P12492101813721969869

`Δ[fp[A288863(n+1)]]`
-/

namespace A288861.P12492101813721969869
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288863 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288861.P12492101813721969869

/-! ## A288861.P11405302599986571054

`char[A288863(1+n)-1]`
-/

namespace A288861.P11405302599986571054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288863 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288861.P11405302599986571054

/-! ## A288861.P2070302667945050014

`char[comp[A288862(1+n)-1]]`
-/

namespace A288861.P2070302667945050014
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288862 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288861.P2070302667945050014

/-! ## A288861.P12541751576098577705

`A321694(or(A047208(n+1), A340678(n+1)))`
-/

namespace A288861.P12541751576098577705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321694 (Int.lor (A047208 (n + 1)) (A340678 (n + 1))).toNat

end

end A288861.P12541751576098577705

/-! ## A288861.P15452033080500738174

`A188295(A312562(n)+A133684(n))`
-/

namespace A288861.P15452033080500738174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188295 (A312562 n + A133684 n).toNat

end

end A288861.P15452033080500738174

/-!
# A288862: Positions of 0 in A288861; complement of A288863.

The programs for A288862, there is no canonical definition to state claims against.
-/

/-! ## A288862.P7774253368695429072

`eq[0, A288861(n+1)]+1`
-/

namespace A288862.P7774253368695429072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288861 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288862.P7774253368695429072

/-! ## A288862.P15813070559009682426

`lt[n*A288861(A028310(n)), n]`
-/

namespace A288862.P15813070559009682426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288861 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A288862.P15813070559009682426

/-! ## A288862.P14680033975147538485

`eq[char[A288863(n+1)], A091225(2*(n+1))]`
-/

namespace A288862.P14680033975147538485
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288863 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091225 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288862.P14680033975147538485

/-! ## A288862.P4940482473185792172

`record[n+1-A267047(n)*A288861(n+1)]`
-/

namespace A288862.P4940482473185792172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A267047 n * A288861 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288862.P4940482473185792172

/-! ## A288862.P17794751533215024726

`record[n+1-A014132(n+1)*A288861(n+1)]`
-/

namespace A288862.P17794751533215024726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A014132 (n + 1) * A288861 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288862.P17794751533215024726

/-! ## A288862.P15719249545771672508

`record[n+1-A079946(n+1)*A288861(n+1)]`
-/

namespace A288862.P15719249545771672508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A079946 (n + 1) * A288861 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288862.P15719249545771672508

/-! ## A288862.P7748498720240634784

`eq[A000007(n), A288861(A028310(n))]`
-/

namespace A288862.P7748498720240634784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288861 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288862.P7748498720240634784

/-! ## A288862.P9129102559479616939

`eq[A000038(n), A288861(A028310(n))]`
-/

namespace A288862.P9129102559479616939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288861 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A288862.P9129102559479616939

/-! ## A288862.P15294852031514994034

`record[A055396(A288861(n+1)+A000040(n+1))]`
-/

namespace A288862.P15294852031514994034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A288861 (n + 1) + A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288862.P15294852031514994034

/-!
# A288863: Positions of 1 in A288861; complement of A288862.

The programs for A288863, there is no canonical definition to state claims against.
-/

/-! ## A288863.P7956333507202754070

`comp[A288862(1+n)-1]+1`
-/

namespace A288863.P7956333507202754070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288862 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288863.P7956333507202754070

/-! ## A288863.P8227175239181799291

`lt[0, A288861(n+1)]+1`
-/

namespace A288863.P8227175239181799291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288861 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288863.P8227175239181799291

/-! ## A288863.P5627318947501545453

`record[(n+2)*A288861(n+2)]`
-/

namespace A288863.P5627318947501545453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A288861 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288863.P5627318947501545453

/-! ## A288863.P6808248184664966634

`lt[0, A288861(A028310(n))]`
-/

namespace A288863.P6808248184664966634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288861 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A288863.P6808248184664966634

/-! ## A288863.P12244950748476837677

`filter[A344180(n), A288861(#)]`
-/

namespace A288863.P12244950748476837677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288861 (f1 j).toNat = 1) n)

end

end A288863.P12244950748476837677

/-! ## A288863.P17924825115404370480

`A020725(eq[1, A288861(n+1)])`
-/

namespace A288863.P17924825115404370480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288861 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288863.P17924825115404370480

/-! ## A288863.P15440929400969440539

`eq[1, A288861(A000007(n)+n)]`
-/

namespace A288863.P15440929400969440539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288861 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288863.P15440929400969440539

/-! ## A288863.P14933645980241629865

`eq[char[A288862(n+1)], A000007(n)]`
-/

namespace A288863.P14933645980241629865
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288862 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288863.P14933645980241629865

/-! ## A288863.P12498662453602351751

`eq[char[A288862(n+1)], A000038(n)]`
-/

namespace A288863.P12498662453602351751
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288862 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288863.P12498662453602351751

/-! ## A288863.P5064636746013581301

`filter[A092942(n+1), A288861(#)]`
-/

namespace A288863.P5064636746013581301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288861 (f1 j).toNat = 1) n)

end

end A288863.P5064636746013581301

/-! ## A288863.P4372732508066071181

`filter[A133622(n+1), A288861(#)]`
-/

namespace A288863.P4372732508066071181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288861 (f1 j).toNat = 1) n)

end

end A288863.P4372732508066071181

/-! ## A288863.P8423410092972680453

`filter[A152271(n), A288861(#)]`
-/

namespace A288863.P8423410092972680453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288861 (f1 j).toNat = 1) n)

end

end A288863.P8423410092972680453

/-! ## A288863.P8105697273905058698

`filter[A158416(n), A288861(#)]`
-/

namespace A288863.P8105697273905058698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288861 (f1 j).toNat = 1) n)

end

end A288863.P8105697273905058698

/-! ## A288863.P9077601274883672995

`filter[A174571(n+1), A288861(#)]`
-/

namespace A288863.P9077601274883672995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288861 (f1 j).toNat = 1) n)

end

end A288863.P9077601274883672995

/-! ## A288863.P11428353122779360457

`filter[A144112(2*n+1), A288861(#)]`
-/

namespace A288863.P11428353122779360457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144112 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288861 (f1 j).toNat = 1) n)

end

end A288863.P11428353122779360457

/-! ## A288863.P9805393698589988814

`filter[A130296(n+1), A288861(#)]`
-/

namespace A288863.P9805393698589988814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288861 (f1 j).toNat = 1) n)

end

end A288863.P9805393698589988814

/-! ## A288863.P12385531931036292265

`filter[A051340(n), A288861(#)]`
-/

namespace A288863.P12385531931036292265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051340 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288861 (f1 j).toNat = 1) n)

end

end A288863.P12385531931036292265

/-!
# A288864: 4-limiting word of the mapping 00->1000, 10->011, starting with 00.

The programs for A288864, there is no canonical definition to state claims against.
-/

/-! ## A288864.P17243177852216222300

`Δ[fp[A288866(n+1)]]`
-/

namespace A288864.P17243177852216222300
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288866 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A288864.P17243177852216222300

/-! ## A288864.P16259863833064248921

`char[A288866(1+n)-1]`
-/

namespace A288864.P16259863833064248921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288866 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288864.P16259863833064248921

/-! ## A288864.P5888832662602644456

`char[comp[A288865(1+n)-1]]`
-/

namespace A288864.P5888832662602644456
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288865 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A288864.P5888832662602644456

/-! ## A288864.P6603850631438237751

`char[A023443(comp[A288865(n+1)])]`
-/

namespace A288864.P6603850631438237751
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288865 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A288864.P6603850631438237751

/-! ## A288864.P18219210994911050358

`A011558(A294227(n+1))`
-/

namespace A288864.P18219210994911050358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011558 (A294227 (n + 1)).toNat

end

end A288864.P18219210994911050358

/-!
# A288865: Positions of 0 in A288864; complement of A288866.

The programs for A288865, there is no canonical definition to state claims against.
-/

/-! ## A288865.P2933063742730306436

`comp[A288866(n+1)-1]+1`
-/

namespace A288865.P2933063742730306436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288866 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288865.P2933063742730306436

/-! ## A288865.P10454604084594364860

`eq[0, A288864(n+1)]+1`
-/

namespace A288865.P10454604084594364860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288864 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288865.P10454604084594364860

/-! ## A288865.P10000055405084627745

`lt[n*A288864(A028310(n)), n]`
-/

namespace A288865.P10000055405084627745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A288864 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A288865.P10000055405084627745

/-! ## A288865.P9598171100377184369

`record[(1-A288864(n+1))*A000027(n+1)]`
-/

namespace A288865.P9598171100377184369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A288864 (n + 1)) * A000027 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288865.P9598171100377184369

/-! ## A288865.P13244570974125098205

`record[n+1-A008586(n*A288864(n+1))]`
-/

namespace A288865.P13244570974125098205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A008586 ((n : ℤ) * A288864 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288865.P13244570974125098205

/-! ## A288865.P14578914829299304519

`record[n+1-A109044(n*A288864(n+1))]`
-/

namespace A288865.P14578914829299304519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A109044 ((n : ℤ) * A288864 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288865.P14578914829299304519

/-! ## A288865.P6136131588273170804

`record[n+1-A160895(n+1)*A288864(n+1)]`
-/

namespace A288865.P6136131588273170804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A160895 (n + 1) * A288864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288865.P6136131588273170804

/-! ## A288865.P13144491770726034853

`eq[char[A288866(n+1)], A091225(2*(n+1))]`
-/

namespace A288865.P13144491770726034853
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288866 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091225 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288865.P13144491770726034853

/-! ## A288865.P14748785993695233558

`A000720(p?[A288864(n+1)+A000040(n+1)])`
-/

namespace A288865.P14748785993695233558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288864 (n + 1) + A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A288865.P14748785993695233558

/-! ## A288865.P17993981273360665545

`record[A008619(2*n)-n*A288864(n+1)]`
-/

namespace A288865.P17993981273360665545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * n) - (n : ℤ) * A288864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288865.P17993981273360665545

/-!
# A288866: Positions of 1 in A288864; complement of A288865.

The programs for A288866, there is no canonical definition to state claims against.
-/

/-! ## A288866.P12013354277853363656

`comp[A288865(1+n)-1]+1`
-/

namespace A288866.P12013354277853363656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288865 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A288866.P12013354277853363656

/-! ## A288866.P17543954092765425114

`lt[0, A288864(n+1)]+1`
-/

namespace A288866.P17543954092765425114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288864 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A288866.P17543954092765425114

/-! ## A288866.P14167706098904275886

`eq[1, A288864(1+n)]+1`
-/

namespace A288866.P14167706098904275886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288864 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A288866.P14167706098904275886

/-! ## A288866.P17577387864779398567

`record[(n+2)*A288864(n+2)]`
-/

namespace A288866.P17577387864779398567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A288864 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288866.P17577387864779398567

/-! ## A288866.P15943860796212186548

`lt[0, A288864(A028310(n))]`
-/

namespace A288866.P15943860796212186548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288864 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A288866.P15943860796212186548

/-! ## A288866.P872566028321875330

`filter[A344180(n), A288864(#)]`
-/

namespace A288866.P872566028321875330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288864 (f1 j).toNat = 1) n)

end

end A288866.P872566028321875330

/-! ## A288866.P14834905548290969686

`A020725(eq[1, A288864(n+1)])`
-/

namespace A288866.P14834905548290969686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A288866.P14834905548290969686

/-! ## A288866.P2679685974980368748

`eq[1, A288864(A000007(n)+n)]`
-/

namespace A288866.P2679685974980368748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288864 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A288866.P2679685974980368748

/-! ## A288866.P607526210507745060

`eq[char[A288865(n+1)], A000007(n)]`
-/

namespace A288866.P607526210507745060
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288865 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A288866.P607526210507745060

/-! ## A288866.P2201695121466182436

`A000720(p?[A000040(n+1)*A288864(n+1)])`
-/

namespace A288866.P2201695121466182436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A288864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A288866.P2201695121466182436

/-! ## A288866.P15491418162007473582

`filter[A092942(n+1), A288864(#)]`
-/

namespace A288866.P15491418162007473582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288864 (f1 j).toNat = 1) n)

end

end A288866.P15491418162007473582

/-! ## A288866.P17370629412185588292

`filter[A282738(n), A288864(#)]`
-/

namespace A288866.P17370629412185588292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282738 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288864 (f1 j).toNat = 1) n)

end

end A288866.P17370629412185588292

/-! ## A288866.P4421466589952562196

`filter[A133622(n+1), A288864(#)]`
-/

namespace A288866.P4421466589952562196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288864 (f1 j).toNat = 1) n)

end

end A288866.P4421466589952562196

/-! ## A288866.P17928273406404205067

`filter[A152271(n), A288864(#)]`
-/

namespace A288866.P17928273406404205067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288864 (f1 j).toNat = 1) n)

end

end A288866.P17928273406404205067

/-! ## A288866.P8537128924450929568

`filter[A158416(n), A288864(#)]`
-/

namespace A288866.P8537128924450929568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288864 (f1 j).toNat = 1) n)

end

end A288866.P8537128924450929568

/-! ## A288866.P4860233514047583119

`filter[A144112(2*n+1), A288864(#)]`
-/

namespace A288866.P4860233514047583119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144112 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288864 (f1 j).toNat = 1) n)

end

end A288866.P4860233514047583119

/-! ## A288866.P7433777217131220154

`filter[A130296(n+1), A288864(#)]`
-/

namespace A288866.P7433777217131220154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288864 (f1 j).toNat = 1) n)

end

end A288866.P7433777217131220154

/-! ## A288866.P9506335382016794811

`filter[A051340(n), A288864(#)]`
-/

namespace A288866.P9506335382016794811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051340 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288864 (f1 j).toNat = 1) n)

end

end A288866.P9506335382016794811

/-!
# A288869: Numerators of z-sequence for the Sheffer matrix T = P*Lah = A271703 = A007318*A271703 = (exp(t), t/(1-t)).

The programs for A288869, there is no canonical definition to state claims against.
-/

/-! ## A288869.P2735360369242566518

`(-1)^n*A052852(round(sqrt(n²+1)))`
-/

namespace A288869.P2735360369242566518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A052852 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A288869.P2735360369242566518

/-! ## A288869.P6704854262278056400

`(-1)^n*A176120(A027379(n))`
-/

namespace A288869.P6704854262278056400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A176120 (A027379 n).toNat

end

end A288869.P6704854262278056400

/-! ## A288869.P10763263188376480442

`A000007(n)+A052852(n)*(-1)^n`
-/

namespace A288869.P10763263188376480442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + A052852 n * (-1) ^ n

end

end A288869.P10763263188376480442

/-! ## A288869.P15811368371451631907

`A033999(n)*A059110(A000124(n))`
-/

namespace A288869.P15811368371451631907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A059110 (A000124 n).toNat

end

end A288869.P15811368371451631907

/-! ## A288869.P11065337074576406943

`A033999(n)*A176120(A055998(n))`
-/

namespace A288869.P11065337074576406943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A176120 (A055998 n).toNat

end

end A288869.P11065337074576406943

/-! ## A288869.P14796275816146518

`A033999(n)*A059110(∑[A028310(n)])`
-/

namespace A288869.P14796275816146518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A059110 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A288869.P14796275816146518

/-! ## A288869.P2868483805285366333

`A059110(A000124(n))/A033999(n+2)`
-/

namespace A288869.P2868483805285366333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059110 (A000124 n).toNat : ℚ) / (A033999 (n + 2) : ℚ)

end

end A288869.P2868483805285366333

/-! ## A288869.P3454674955222022357

`A033999(n)*A059114(∑[A028310(n)])`
-/

namespace A288869.P3454674955222022357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A059114 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A288869.P3454674955222022357

/-!
# A288870: Triangle T from array A(k,n) = (2*k+1)*2^n + 1, k >=0, n >= 0 read by downwards antidiagonals.

The programs for A288870, the canonical program `A288870.P14700068043003361804` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288870 has offset 0).

The definition of A288870 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A288870.anchor (n : ℕ) : (A288870 n : ℚ) = (2 * SequenceMachineLib.triCol n + 1 : ℚ) * (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) + 1` in `Proof.A288.A288870`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288870.P14700068043003361804

`(2*col(n)+1)*2^(row(n)-col(n))+1`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288870

/-- `(2*col(n)+1)*2^(row(n)-col(n))+1` -/
def P14700068043003361804.Spec : Prop :=
  ∀ n, P14700068043003361804.a n = (A288870 n : ℚ)

end A288870

/-! ## A288870.P18255761398037220877

`Δ[∑[char[∑[n]]]²-n]+2*T(n-1,k)` with `a(0)=2`
-/

namespace A288870.P18255761398037220877
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  f1 (n + 1) - f1 n + 2 * SequenceMachineLib.triUp a n

end

end A288870.P18255761398037220877

namespace A288870

/-- `Δ[∑[char[∑[n]]]²-n]+2*T(n-1,k)` -/
def P18255761398037220877.Spec : Prop :=
  ∀ n, P18255761398037220877.a n = A288870 n

end A288870

/-! ## A288870.P11047461779992407775

`A054582(n)+1`
-/

namespace A288870.P11047461779992407775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054582 n + 1

end

end A288870.P11047461779992407775

namespace A288870

/-- `A054582(n)+1` -/
def P11047461779992407775.Spec : Prop :=
  ∀ n, P11047461779992407775.a n = A288870 n

end A288870

/-! ## A288870.P6164557463401119999

`A075300(n)+2`
-/

namespace A288870.P6164557463401119999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075300 n + 2

end

end A288870.P6164557463401119999

namespace A288870

/-- `A075300(n)+2` -/
def P6164557463401119999.Spec : Prop :=
  ∀ n, P6164557463401119999.a n = A288870 n

end A288870

/-! ## A288870.P7463146377852483664

`(A241957(n+1)+3)/2`
-/

namespace A288870.P7463146377852483664
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A241957 (n + 1) + 3 : ℚ) / 2

end

end A288870.P7463146377852483664

namespace A288870

/-- `(A241957(n+1)+3)/2` -/
def P7463146377852483664.Spec : Prop :=
  ∀ n, P7463146377852483664.a n = (A288870 n : ℚ)

end A288870

/-! ## A288870.P17596717492116409624

`A257791(n+1)/4+1`
-/

namespace A288870.P17596717492116409624
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257791 (n + 1) : ℚ) / 4 + 1

end

end A288870.P17596717492116409624

namespace A288870

/-- `A257791(n+1)/4+1` -/
def P17596717492116409624.Spec : Prop :=
  ∀ n, P17596717492116409624.a n = (A288870 n : ℚ)

end A288870

/-! ## A288870.P10745429841963642573

`A376102(n)+A130321(n)`
-/

namespace A288870.P10745429841963642573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376102 n + A130321 n

end

end A288870.P10745429841963642573

namespace A288870

/-- `A376102(n)+A130321(n)` -/
def P10745429841963642573.Spec : Prop :=
  ∀ n, P10745429841963642573.a n = A288870 n

end A288870

/-! ## A288870.P18029686540638010167

`A135764(A038722(n+1))+1`
-/

namespace A288870.P18029686540638010167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135764 (A038722 (n + 1)).toNat + 1

end

end A288870.P18029686540638010167

namespace A288870

/-- `A135764(A038722(n+1))+1` -/
def P18029686540638010167.Spec : Prop :=
  ∀ n, P18029686540638010167.a n = A288870 n

end A288870

/-! ## A288870.P11672672475265548308

`A135764(A061579(n)+1)+1`
-/

namespace A288870.P11672672475265548308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135764 (A061579 n + 1).toNat + 1

end

end A288870.P11672672475265548308

namespace A288870

/-- `A135764(A061579(n)+1)+1` -/
def P11672672475265548308.Spec : Prop :=
  ∀ n, P11672672475265548308.a n = A288870 n

end A288870

/-! ## A288870.P18104407347198640730

`2*A054582(n)-A075300(n)`
-/

namespace A288870.P18104407347198640730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054582 n - A075300 n

end

end A288870.P18104407347198640730

namespace A288870

/-- `2*A054582(n)-A075300(n)` -/
def P18104407347198640730.Spec : Prop :=
  ∀ n, P18104407347198640730.a n = A288870 n

end A288870

/-! ## A288870.P1112532965986700011

`n-(A023443(n)-A054582(n))`
-/

namespace A288870.P1112532965986700011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A023443 n - A054582 n)

end

end A288870.P1112532965986700011

namespace A288870

/-- `n-(A023443(n)-A054582(n))` -/
def P1112532965986700011.Spec : Prop :=
  ∀ n, P1112532965986700011.a n = A288870 n

end A288870

/-! ## A288870.P10423312655055165541

`A000124(n)-(∑[n]-A054582(n))`
-/

namespace A288870.P10423312655055165541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A054582 n)

end

end A288870.P10423312655055165541

namespace A288870

/-- `A000124(n)-(∑[n]-A054582(n))` -/
def P10423312655055165541.Spec : Prop :=
  ∀ n, P10423312655055165541.a n = A288870 n

end A288870

/-! ## A288870.P13246791922378233034

`A130321(n)*A158405(n+1)+1`
-/

namespace A288870.P13246791922378233034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 n * A158405 (n + 1) + 1

end

end A288870.P13246791922378233034

namespace A288870

/-- `A130321(n)*A158405(n+1)+1` -/
def P13246791922378233034.Spec : Prop :=
  ∀ n, P13246791922378233034.a n = A288870 n

end A288870

/-! ## A288870.P9067697496989432574

`A118416(n+1)/A059268(n)+1`
-/

namespace A288870.P9067697496989432574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A118416 (n + 1) : ℚ) / (A059268 n : ℚ) + 1

end

end A288870.P9067697496989432574

namespace A288870

/-- `A118416(n+1)/A059268(n)+1` -/
def P9067697496989432574.Spec : Prop :=
  ∀ n, P9067697496989432574.a n = (A288870 n : ℚ)

end A288870

/-! ## A288870.P2075624831641262604

`A075302(A061579(n))+2`
-/

namespace A288870.P2075624831641262604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075302 (A061579 n).toNat + 2

end

end A288870.P2075624831641262604

namespace A288870

/-- `A075302(A061579(n))+2` -/
def P2075624831641262604.Spec : Prop :=
  ∀ n, P2075624831641262604.a n = A288870 n

end A288870

/-! ## A288870.P12509834925006435972

`A014682(A241957(n+1)+1)+1`
-/

namespace A288870.P12509834925006435972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A241957 (n + 1) + 1).toNat + 1

end

end A288870.P12509834925006435972

namespace A288870

/-- `A014682(A241957(n+1)+1)+1` -/
def P12509834925006435972.Spec : Prop :=
  ∀ n, P12509834925006435972.a n = A288870 n

end A288870

/-! ## A288870.P11926109914502409228

`A139708(A345254(n+1))+1`
-/

namespace A288870.P11926109914502409228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139708 (A345254 (n + 1)).toNat + 1

end

end A288870.P11926109914502409228

namespace A288870

/-- `A139708(A345254(n+1))+1` -/
def P11926109914502409228.Spec : Prop :=
  ∀ n, P11926109914502409228.a n = A288870 n

end A288870

/-!
# A288871: Triangle t needed for the e.g.f.s of the column sequences of A288870 with leading zeros.

The programs for A288871, the canonical program `A288871.P10311782980894230392` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288871 has offset 1).

The definition of A288871 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A288871.P10311782980894230392

`2^(row(n)+1)+(row(n)+1)*2^(col(n)+1)+2^col(n)`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288871

/-- `2^(row(n)+1)+(row(n)+1)*2^(col(n)+1)+2^col(n)` -/
def P10311782980894230392.Spec : Prop :=
  ∀ n, (P10311782980894230392.a n : ℤ) = A288871 (n + 1)

theorem P10311782980894230392.correct : P10311782980894230392.Spec := by
  intro n
  simp only [A288871, Nat.add_sub_cancel]

end A288871

/-! ## A288871.P8422184878695670315

`A118413(comp[∑[n]])+∏[char[∑[n]]+1]`
-/

namespace A288871.P8422184878695670315
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f4 j = n then 1 else 0) + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118413 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + ((∏ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

end

end A288871.P8422184878695670315

namespace A288871

/-- `A118413(comp[∑[n]])+∏[char[∑[n]]+1]` -/
def P8422184878695670315.Spec : Prop :=
  ∀ n, P8422184878695670315.a n = A288871 (n + 1)

end A288871

/-! ## A288871.P5553222321971129216

`A140513(n)+A118413(comp[∑[n]])`
-/

namespace A288871.P5553222321971129216
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140513 n + A118413 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A288871.P5553222321971129216

namespace A288871

/-- `A140513(n)+A118413(comp[∑[n]])` -/
def P5553222321971129216.Spec : Prop :=
  ∀ n, P5553222321971129216.a n = A288871 (n + 1)

end A288871

/-! ## A288871.P17453772157912198689

`2*A173786(n)+A118413(n+1)`
-/

namespace A288871.P17453772157912198689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A173786 n + A118413 (n + 1)

end

end A288871.P17453772157912198689

namespace A288871

/-- `2*A173786(n)+A118413(n+1)` -/
def P17453772157912198689.Spec : Prop :=
  ∀ n, P17453772157912198689.a n = A288871 (n + 1)

end A288871

/-! ## A288871.P3453203427602057335

`A173786(comp[∑[n]])+A118413(n+1)`
-/

namespace A288871.P3453203427602057335
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173786 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + A118413 (n + 1)

end

end A288871.P3453203427602057335

namespace A288871

/-- `A173786(comp[∑[n]])+A118413(n+1)` -/
def P3453203427602057335.Spec : Prop :=
  ∀ n, P3453203427602057335.a n = A288871 (n + 1)

end A288871

/-! ## A288871.P7014556416199668816

`A087322(n+1)+A008619(A204985(n+1))`
-/

namespace A288871.P7014556416199668816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087322 (n + 1) + A008619 (A204985 (n + 1)).toNat

end

end A288871.P7014556416199668816

namespace A288871

/-- `A087322(n+1)+A008619(A204985(n+1))` -/
def P7014556416199668816.Spec : Prop :=
  ∀ n, P7014556416199668816.a n = A288871 (n + 1)

end A288871

/-! ## A288871.P10524860767007522772

`A018900(n+1)+A118413(n+1)+A059268(n)`
-/

namespace A288871.P10524860767007522772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018900 (n + 1) + (A118413 (n + 1) + A059268 n)

end

end A288871.P10524860767007522772

namespace A288871

/-- `A018900(n+1)+A118413(n+1)+A059268(n)` -/
def P10524860767007522772.Spec : Prop :=
  ∀ n, P10524860767007522772.a n = A288871 (n + 1)

end A288871

/-! ## A288871.P10134336829283918235

`A018900(n+1)+A059268(n)*A111650(n+1)`
-/

namespace A288871.P10134336829283918235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018900 (n + 1) + A059268 n * A111650 (n + 1)

end

end A288871.P10134336829283918235

namespace A288871

/-- `A018900(n+1)+A059268(n)*A111650(n+1)` -/
def P10134336829283918235.Spec : Prop :=
  ∀ n, P10134336829283918235.a n = A288871 (n + 1)

end A288871

/-!
# A288872: Denominators for generalized Bernoulli numbers B[5,j](n), for j=1..4, n >= 0.

The programs for A288872, the canonical program `A288872.P1540144498736755834` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288872 has offset 0).

The definition of A288872 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288872.P1540144498736755834

`lcm(5, A027642(n))/5`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A288872

/-- `lcm(5, A027642(n))/5` -/
def P1540144498736755834.Spec : Prop :=
  ∀ n, P1540144498736755834.a n = (A288872 n : ℚ)

end A288872

/-! ## A288872.P9151904145095168380

`A027642(n)/gcd(5, A141056(n))`
-/

namespace A288872.P9151904145095168380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027642 n : ℚ) / (Int.gcd 5 (A141056 n) : ℚ)

end

end A288872.P9151904145095168380

namespace A288872

/-- `A027642(n)/gcd(5, A141056(n))` -/
def P9151904145095168380.Spec : Prop :=
  ∀ n, P9151904145095168380.a n = (A288872 n : ℚ)

end A288872

/-! ## A288872.P10088803485877707691

`A027642(n)/A001844(val(A027642(n), 5))`
-/

namespace A288872.P10088803485877707691
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027642 n : ℚ) / (A001844 (SequenceMachineLib.valuation (A027642 n).toNat 5) : ℚ)

end

end A288872.P10088803485877707691

namespace A288872

/-- `A027642(n)/A001844(val(A027642(n), 5))` -/
def P10088803485877707691.Spec : Prop :=
  ∀ n, P10088803485877707691.a n = (A288872 n : ℚ)

end A288872

/-! ## A288872.P3646966273964374613

`A027642(n)/A099504(val(A027642(n), 5))`
-/

namespace A288872.P3646966273964374613
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027642 n : ℚ) / (A099504 (SequenceMachineLib.valuation (A027642 n).toNat 5) : ℚ)

end

end A288872.P3646966273964374613

namespace A288872

/-- `A027642(n)/A099504(val(A027642(n), 5))` -/
def P3646966273964374613.Spec : Prop :=
  ∀ n, P3646966273964374613.a n = (A288872 n : ℚ)

end A288872

/-! ## A288872.P7774340154602314077

`A027642(n)/A313533(val(A027642(n), 5))`
-/

namespace A288872.P7774340154602314077
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027642 n : ℚ) / (A313533 (SequenceMachineLib.valuation (A027642 n).toNat 5) : ℚ)

end

end A288872.P7774340154602314077

namespace A288872

/-- `A027642(n)/A313533(val(A027642(n), 5))` -/
def P7774340154602314077.Spec : Prop :=
  ∀ n, P7774340154602314077.a n = (A288872 n : ℚ)

end A288872

/-! ## A288872.P17155377136609671612

`gcd(A024049(n), A027642(n))`
-/

namespace A288872.P17155377136609671612
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A024049 n) (A027642 n)

end

end A288872.P17155377136609671612

namespace A288872

/-- `gcd(A024049(n), A027642(n))` -/
def P17155377136609671612.Spec : Prop :=
  ∀ n, (P17155377136609671612.a n : ℤ) = A288872 n

end A288872

/-! ## A288872.P6374085635048166147

`A157867(n)/∑[A005054(n)]`
-/

namespace A288872.P6374085635048166147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005054 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157867 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A288872.P6374085635048166147

namespace A288872

/-- `A157867(n)/∑[A005054(n)]` -/
def P6374085635048166147.Spec : Prop :=
  ∀ n, P6374085635048166147.a n = (A288872 n : ℚ)

end A288872

/-! ## A288872.P4223958491977357913

`gcd(ceil(A002445(n)/5), A227540(n))`
-/

namespace A288872.P4223958491977357913
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌈(A002445 n : ℚ) / 5⌉ (A227540 n)

end

end A288872.P4223958491977357913

namespace A288872

/-- `gcd(ceil(A002445(n)/5), A227540(n))` -/
def P4223958491977357913.Spec : Prop :=
  ∀ n, (P4223958491977357913.a n : ℤ) = A288872 n

end A288872

/-!
# A288873: Numerators of scaled Bernoulli numbers 4^n*B(n), with B(n) = A027641(n)/A027642(n).

The programs for A288873, there is no canonical definition to state claims against.
-/

/-! ## A288873.P1945027512263386920

`A027641(n)*A081294(n)`
-/

namespace A288873.P1945027512263386920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027641 n * A081294 n

end

end A288873.P1945027512263386920

/-! ## A288873.P9073811862857599231

`A009117(n)*A164555(n)`
-/

namespace A288873.P9073811862857599231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009117 n * A164555 n

end

end A288873.P9073811862857599231

/-! ## A288873.P12964401060028042809

`A122803(n)*A239275(n)`
-/

namespace A288873.P12964401060028042809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 n * A239275 n

end

end A288873.P12964401060028042809

/-! ## A288873.P7330570003993226671

`A011782(2*n)*A027641(n)`
-/

namespace A288873.P7330570003993226671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (2 * n) * A027641 n

end

end A288873.P7330570003993226671

/-! ## A288873.P10713054654498799709

`A027641(n)*A158302(2*n)`
-/

namespace A288873.P10713054654498799709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027641 n * A158302 (2 * n)

end

end A288873.P10713054654498799709

/-! ## A288873.P2592252258124267522

`A000079(A004273(n))*A027641(n)`
-/

namespace A288873.P2592252258124267522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A004273 n).toNat * A027641 n

end

end A288873.P2592252258124267522

/-!
# A288874: Row reversed version of triangle A201637 (second-order Eulerian triangle).

The programs for A288874, the canonical program `A288874.P3915195995230332810` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288874 has offset 0).

The definition of A288874 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A201637, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A288874.P3915195995230332810

`A201637(C(row(n)+1, 2)+row(n)-col(n))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A288874

/-- `A201637(C(row(n)+1, 2)+row(n)-col(n))` -/
def P3915195995230332810.Spec : Prop :=
  ∀ n, P3915195995230332810.a n = A288874 n

theorem P3915195995230332810.correct : P3915195995230332810.Spec := by
  intro n
  simp only [A288874]

end A288874

/-! ## A288874.P17098164070515737716

`(row(n)+col(n)-1)*T(n-1,k)+(row(n)+1-col(n))*T(n-1,k-1)` with `a(0)=1`
-/

namespace A288874.P17098164070515737716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℤ) - 1) * SequenceMachineLib.triUp a n + ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUpLeft a n

end

end A288874.P17098164070515737716

namespace A288874

/-- `(row(n)+col(n)-1)*T(n-1,k)+(row(n)+1-col(n))*T(n-1,k-1)` -/
def P17098164070515737716.Spec : Prop :=
  ∀ n, P17098164070515737716.a n = A288874 n

end A288874

/-! ## A288874.P12976116250450787639

`A163936(C(2, n²)+n)`
-/

namespace A288874.P12976116250450787639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163936 (Nat.choose 2 (n ^ 2) + n)

end

end A288874.P12976116250450787639

namespace A288874

/-- `A163936(C(2, n²)+n)` -/
def P12976116250450787639.Spec : Prop :=
  ∀ n, P12976116250450787639.a n = A288874 n

end A288874

/-! ## A288874.P10635460250473431375

`A156141(n)-A201637(n)`
-/

namespace A288874.P10635460250473431375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156141 n - A201637 n

end

end A288874.P10635460250473431375

namespace A288874

/-- `A156141(n)-A201637(n)` -/
def P10635460250473431375.Spec : Prop :=
  ∀ n, P10635460250473431375.a n = A288874 n

end A288874

/-!
# A288875: Triangle read by rows. The rows give the coefficients of the numerator polynomials for the o.g.f.s of the diagonal sequences of triangle A028338.

The programs for A288875, the canonical program `A288875.P2890396918857235632` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288875 has offset 0).

The definition of A288875 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1496 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A288875.P2890396918857235632

`(2*row(n)+2*col(n)-1)*T(n-1,k)+(2*row(n)+1-2*col(n))*T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288875

/-- `(2*row(n)+2*col(n)-1)*T(n-1,k)+(2*row(n)+1-2*col(n))*T(n-1,k-1)` -/
def P2890396918857235632.Spec : Prop :=
  ∀ n, P2890396918857235632.a n = A288875 n

theorem P2890396918857235632.correct : P2890396918857235632.Spec := by
  intro n
  simp only [A288875]

end A288875

/-! ## A288875.P2658698202346219897

`A214406(∑[2*n]%comp[∑[n]])`
-/

namespace A288875.P2658698202346219897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214406 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A288875.P2658698202346219897

namespace A288875

/-- `A214406(∑[2*n]%comp[∑[n]])` -/
def P2658698202346219897.Spec : Prop :=
  ∀ n, P2658698202346219897.a n = A288875 n

end A288875

/-! ## A288875.P631246262887639759

`A290315(A061579(n))/A130321(n)`
-/

namespace A288875.P631246262887639759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A290315 (A061579 n).toNat : ℚ) / (A130321 n : ℚ)

end

end A288875.P631246262887639759

namespace A288875

/-- `A290315(A061579(n))/A130321(n)` -/
def P631246262887639759.Spec : Prop :=
  ∀ n, P631246262887639759.a n = (A288875 n : ℚ)

end A288875

/-!
# A288876: a(n) = binomial(n+4, n)^2. Square of the fifth diagonal sequence of A007318 (Pascal). Fifth diagonal sequence of A008459.

The programs for A288876, the canonical program `A288876.P285765633794888374` is in `Seq.B000.C043`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A288876 has offset 0).

The definition of A288876 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n+4, n)²` (program `A288876.P285765633794888374`, by `A288876.P285765633794888374.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A288876.P285765633794888374

`C(n+4, n)²`

The canonical program, it is in `Seq.B000.C043`.
-/

namespace A288876

/-- `C(n+4, n)²` -/
def P285765633794888374.Spec : Prop :=
  ∀ n, (P285765633794888374.a n : ℤ) = A288876 n

theorem P285765633794888374.correct : P285765633794888374.Spec := by
  intro n
  simp only [A288876]

end A288876

/-! ## A288876.P5594820788428171599

`ogf((1+16x+36x^2+16x^3+x^4)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`
-/

namespace A288876.P5594820788428171599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 16, 36, 16, 1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] n

end

end A288876.P5594820788428171599

namespace A288876

/-- `ogf((1+16x+36x^2+16x^3+x^4)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P5594820788428171599.Spec : Prop :=
  ∀ n, P5594820788428171599.a n = A288876 n

end A288876

/-! ## A288876.P8314036932179758721

`C(4+n, 4)^2`
-/

namespace A288876.P8314036932179758721
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (4 + n) 4 ^ 2

end

end A288876.P8314036932179758721

namespace A288876

/-- `C(4+n, 4)^2` -/
def P8314036932179758721.Spec : Prop :=
  ∀ n, (P8314036932179758721.a n : ℤ) = A288876 n

end A288876

/-! ## A288876.P3258020087832072030

`∑[∑[∑[1+n]]]²`
-/

namespace A288876.P3258020087832072030
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A288876.P3258020087832072030

namespace A288876

/-- `∑[∑[∑[1+n]]]²` -/
def P3258020087832072030.Spec : Prop :=
  ∀ n, (P3258020087832072030.a n : ℤ) = A288876 n

end A288876

/-! ## A288876.P10827627993519799534

`root(C(n+4, 4), 1/2)`
-/

namespace A288876.P10827627993519799534
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 4) 4 : ℝ) ^ (1 / ((1 : ℚ) / 2 : ℝ))

end

end A288876.P10827627993519799534

namespace A288876

/-- `root(C(n+4, 4), 1/2)` -/
def P10827627993519799534.Spec : Prop :=
  ∀ n, P10827627993519799534.a n = (A288876 n : ℝ)

end A288876

/-! ## A288876.P6549615689803208702

`∑[∑[∑[-xor(n, -1)]]]^2`
-/

namespace A288876.P6549615689803208702
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (n : ℤ) (-1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A288876.P6549615689803208702

namespace A288876

/-- `∑[∑[∑[-xor(n, -1)]]]^2` -/
def P6549615689803208702.Spec : Prop :=
  ∀ n, P6549615689803208702.a n = A288876 n

end A288876

/-! ## A288876.P6161053404994719741

`∑[∑[∑[n+1]]]^acos(cos(2))`
-/

namespace A288876.P6161053404994719741
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) ^ (Real.arccos (Real.cos (2 : ℝ)))

end

end A288876.P6161053404994719741

namespace A288876

/-- `∑[∑[∑[n+1]]]^acos(cos(2))` -/
def P6161053404994719741.Spec : Prop :=
  ∀ n, P6161053404994719741.a n = (A288876 n : ℝ)

end A288876

/-! ## A288876.P14966842129553703600

`∑[∑[∑[a(n-1)-1]]]²` with `a(0)=-1`
-/

namespace A288876.P14966842129553703600
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f3 =>
  f3 (n - 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A288876.P14966842129553703600

namespace A288876

/-- `∑[∑[∑[a(n-1)-1]]]²` -/
def P14966842129553703600.Spec : Prop :=
  ∀ n, P14966842129553703600.a n = A288876 n

end A288876

/-! ## A288876.P11152729987205969917

`(4/n+1)²*a(n-1)` with `a(0)=1`
-/

namespace A288876.P11152729987205969917
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (4 / (n : ℚ) + 1) ^ 2 * a (n - 1)

end

end A288876.P11152729987205969917

namespace A288876

/-- `(4/n+1)²*a(n-1)` -/
def P11152729987205969917.Spec : Prop :=
  ∀ n, P11152729987205969917.a n = (A288876 n : ℚ)

end A288876

/-! ## A288876.P13322222956886615797

`a(n-1)/(n/(n+4))²` with `a(0)=1`
-/

namespace A288876.P13322222956886615797
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((n : ℚ) / (n + 4 : ℚ)) ^ 2

end

end A288876.P13322222956886615797

namespace A288876

/-- `a(n-1)/(n/(n+4))²` -/
def P13322222956886615797.Spec : Prop :=
  ∀ n, P13322222956886615797.a n = (A288876 n : ℚ)

end A288876

/-! ## A288876.P14186861079613591054

`∑[∑[∑[n+1]]]^(2%(n+2))`
-/

namespace A288876.P14186861079613591054
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ (2 % (n + 2))

end

end A288876.P14186861079613591054

namespace A288876

/-- `∑[∑[∑[n+1]]]^(2%(n+2))` -/
def P14186861079613591054.Spec : Prop :=
  ∀ n, (P14186861079613591054.a n : ℤ) = A288876 n

end A288876

/-! ## A288876.P9856921586196050189

`∑[∑[∑[n+1]]]^gcd(2, 2*n)`
-/

namespace A288876.P9856921586196050189
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ Nat.gcd 2 (2 * n)

end

end A288876.P9856921586196050189

namespace A288876

/-- `∑[∑[∑[n+1]]]^gcd(2, 2*n)` -/
def P9856921586196050189.Spec : Prop :=
  ∀ n, (P9856921586196050189.a n : ℤ) = A288876 n

end A288876

/-! ## A288876.P6648079132409582991

`∑[∑[∑[n+1]]]^ceil(atan(n+1))`
-/

namespace A288876.P6648079132409582991
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) ^ (⌈Real.arctan (n + 1 : ℝ)⌉ : ℤ)

end

end A288876.P6648079132409582991

namespace A288876

/-- `∑[∑[∑[n+1]]]^ceil(atan(n+1))` -/
def P6648079132409582991.Spec : Prop :=
  ∀ n, P6648079132409582991.a n = (A288876 n : ℚ)

end A288876

/-! ## A288876.P18221872486257768401

`∑[∑[n+1]+a(n-1)]^2` with `a(0)=1`
-/

namespace A288876.P18221872486257768401
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  ∑ j ∈ Finset.range (n + 1), f2 j + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A288876.P18221872486257768401

namespace A288876

/-- `∑[∑[n+1]+a(n-1)]^2` -/
def P18221872486257768401.Spec : Prop :=
  ∀ n, (P18221872486257768401.a n : ℤ) = A288876 n

end A288876

/-! ## A288876.P11075917386385859619

`∑[A000292(n+1)]^2`
-/

namespace A288876.P11075917386385859619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A288876.P11075917386385859619

namespace A288876

/-- `∑[A000292(n+1)]^2` -/
def P11075917386385859619.Spec : Prop :=
  ∀ n, P11075917386385859619.a n = A288876 n

end A288876

/-! ## A288876.P8287046344412501328

`∑[∑[∑[A245380(n+1)]]]`
-/

namespace A288876.P8287046344412501328
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245380 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288876.P8287046344412501328

namespace A288876

/-- `∑[∑[∑[A245380(n+1)]]]` -/
def P8287046344412501328.Spec : Prop :=
  ∀ n, P8287046344412501328.a n = A288876 n

end A288876

/-! ## A288876.P8443163535480347380

`A001297(n+1)²/A000537(n+1)`
-/

namespace A288876.P8443163535480347380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001297 (n + 1) ^ 2 : ℚ) / (A000537 (n + 1) : ℚ)

end

end A288876.P8443163535480347380

namespace A288876

/-- `A001297(n+1)²/A000537(n+1)` -/
def P8443163535480347380.Spec : Prop :=
  ∀ n, P8443163535480347380.a n = (A288876 n : ℚ)

end A288876

/-! ## A288876.P9747390508965808402

`A001297(n+1)²/A000217(n+1)²`
-/

namespace A288876.P9747390508965808402
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001297 (n + 1) ^ 2 : ℚ) / (A000217 (n + 1) ^ 2 : ℚ)

end

end A288876.P9747390508965808402

namespace A288876

/-- `A001297(n+1)²/A000217(n+1)²` -/
def P9747390508965808402.Spec : Prop :=
  ∀ n, P9747390508965808402.a n = (A288876 n : ℚ)

end A288876

/-! ## A288876.P9102583811351809649

`∑[A132458(n+4)]`
-/

namespace A288876.P9102583811351809649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132458 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A288876.P9102583811351809649

namespace A288876

/-- `∑[A132458(n+4)]` -/
def P9102583811351809649.Spec : Prop :=
  ∀ n, P9102583811351809649.a n = A288876 n

end A288876

/-! ## A288876.P7843180153054980033

`record[(A052762(A028242(n)+3)/24)²]`
-/

namespace A288876.P7843180153054980033
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A052762 (A028242 n + 3).toNat : ℚ) / 24) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288876.P7843180153054980033

namespace A288876

/-- `record[(A052762(A028242(n)+3)/24)²]` -/
def P7843180153054980033.Spec : Prop :=
  ∀ n, P7843180153054980033.a n = (A288876 n : ℚ)

end A288876

/-!
# A288878: Primes of the form k!3 + 3^2, where k!3 is the triple factorial number (A007661).

The programs for A288878, there is no canonical definition to state claims against.
-/

/-! ## A288878.P17440013464827454063

`9+A007661(A247865(n+1))`
-/

namespace A288878.P17440013464827454063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 + A007661 (A247865 (n + 1)).toNat

end

end A288878.P17440013464827454063

/-! ## A288878.P4436930516817917169

`p?[A007661(n)+9]`
-/

namespace A288878.P4436930516817917169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007661 n + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288878.P4436930516817917169

/-! ## A288878.P5385760707421818688

`p?[A129116(∑[n+2]-1)+9]`
-/

namespace A288878.P5385760707421818688
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129116 (∑ j ∈ Finset.range (n + 1), f2 j - 1) + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288878.P5385760707421818688

/-!
# A288879: Primes of the form k!3 + 3^3, where k!3 is the triple factorial number (A007661).

The programs for A288879, there is no canonical definition to state claims against.
-/

/-! ## A288879.P820558014335846702

`27+A007661(A247886(n+1))`
-/

namespace A288879.P820558014335846702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  27 + A007661 (A247886 (n + 1)).toNat

end

end A288879.P820558014335846702

/-! ## A288879.P2569330123542493921

`p?[A007661(n)+27]`
-/

namespace A288879.P2569330123542493921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007661 n + 27

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288879.P2569330123542493921

/-! ## A288879.P8049350379412622374

`p?[A288889(n+1)+24]`
-/

namespace A288879.P8049350379412622374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288889 (n + 1) + 24

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288879.P8049350379412622374

/-!
# A288880: Primes of the form k!3 + 3^4, where k!3 is the triple factorial number (A007661).

The programs for A288880, there is no canonical definition to state claims against.
-/

/-! ## A288880.P13919832595453130086

`81+A007661(A247866(n+1))`
-/

namespace A288880.P13919832595453130086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  81 + A007661 (A247866 (n + 1)).toNat

end

end A288880.P13919832595453130086

/-!
# A288881: Primes of the form k!3 + 3^5, where k!3 is the triple factorial number (A007661).

The programs for A288881, there is no canonical definition to state claims against.
-/

/-! ## A288881.P5943102579886682798

`243+A007661(A247868(n+1))`
-/

namespace A288881.P5943102579886682798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  243 + A007661 (A247868 (n + 1)).toNat

end

end A288881.P5943102579886682798

/-!
# A288882: Primes of the form k!3 + 3^6, where k!3 is the triple factorial number (A007661).

The programs for A288882, there is no canonical definition to state claims against.
-/

/-! ## A288882.P6357612826744840192

`729+A007661(A247467(n+1))`
-/

namespace A288882.P6357612826744840192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  729 + A007661 (A247467 (n + 1)).toNat

end

end A288882.P6357612826744840192

/-!
# A288887: Triangle read by rows: T(n,k) is the number of times k is a member of a sum-free subset of {1, ..., n} for 1 <= k <= n.

The programs for A288887, there is no canonical definition to state claims against.
-/

/-! ## A288887.P1865840961753897848

`A287820(A325367(n+1)+A005803(n))`
-/

namespace A288887.P1865840961753897848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287820 (A325367 (n + 1) + A005803 n).toNat

end

end A288887.P1865840961753897848

/-!
# A288888: a(n) is the total number of elements in all sum-free subsets of {1,...,n}.

The programs for A288888, there is no canonical definition to state claims against.
-/

/-! ## A288888.P6536102147240370611

`A295138(n)+A243055(A143917(n))`
-/

namespace A288888.P6536102147240370611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295138 n + A243055 (A143917 n).toNat

end

end A288888.P6536102147240370611

/-!
# A288889: Primes of the form k!3+3, where k!3 is the triple factorial number (A007661).

The programs for A288889, there is no canonical definition to state claims against.
-/

/-! ## A288889.P3418081142080383008

`A007661(A249400(n+1))+3`
-/

namespace A288889.P3418081142080383008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007661 (A249400 (n + 1)).toNat + 3

end

end A288889.P3418081142080383008

/-! ## A288889.P5335266081514141847

`p?[A007661(n)+3]`
-/

namespace A288889.P5335266081514141847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007661 n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288889.P5335266081514141847

/-! ## A288889.P18219602738243340131

`p?[Δ[A114347(n)]+3]`
-/

namespace A288889.P18219602738243340131
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114347 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288889.P18219602738243340131

/-! ## A288889.P10958079689539724807

`p?[A129116(∑[n+2]-1)+3]`
-/

namespace A288889.P10958079689539724807
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129116 (∑ j ∈ Finset.range (n + 1), f2 j - 1) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288889.P10958079689539724807

/-! ## A288889.P14865747719943021171

`p?[(n%3)!*A161474(n)+3]`
-/

namespace A288889.P14865747719943021171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n % 3) : ℤ) * A161474 n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288889.P14865747719943021171

/-!
# A288890: Primes of the form k!4+2, where k!4 is the quadruple factorial number (A007662).

The programs for A288890, there is no canonical definition to state claims against.
-/

/-! ## A288890.P18167450539595962022

`A007662(A283553(n+2))+2`
-/

namespace A288890.P18167450539595962022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007662 (A283553 (n + 2)).toNat + 2

end

end A288890.P18167450539595962022

/-! ## A288890.P17110474121374142243

`p?[Δ[A108895(n)]+2]`
-/

namespace A288890.P17110474121374142243
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108895 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288890.P17110474121374142243

/-! ## A288890.P9415505826321402078

`p?[A007662(n+1)+2]`
-/

namespace A288890.P9415505826321402078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007662 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288890.P9415505826321402078

/-! ## A288890.P6074866350923496070

`record[A006530(∏[(2*n+1)/a(n-1)]+2)]` with `a(0)=1`
-/

namespace A288890.P6074866350923496070
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f2 =>
  (2 * n + 1 : ℚ) / f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (SequenceMachineLib.roundAway (∏ j ∈ Finset.range (n + 1), f2 j + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288890.P6074866350923496070

/-! ## A288890.P3598400779713861423

`record[A082284(A249100(∑[n]))]`
-/

namespace A288890.P3598400779713861423
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082284 (A249100 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A288890.P3598400779713861423

/-!
# A288891: Primes of the form k!6+2, where k!6 is the sextuple factorial number (A085158).

The programs for A288891, there is no canonical definition to state claims against.
-/

/-! ## A288891.P14988989322390399144

`A085158(A287207(n+2))+2`
-/

namespace A288891.P14988989322390399144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (A287207 (n + 2)).toNat + 2

end

end A288891.P14988989322390399144

/-! ## A288891.P5546128707272091937

`p?[A085158(n+1)+2]`
-/

namespace A288891.P5546128707272091937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085158 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288891.P5546128707272091937

/-!
# A288892: Primes of the form k!12+2, where k!12 is the 12-way factorial number.

The programs for A288892, there is no canonical definition to state claims against.
-/

/-! ## A288892.P15499667537051534427

`p?[record[or(n, A061674(n))]]`
-/

namespace A288892.P15499667537051534427
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A061674 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288892.P15499667537051534427

/-! ## A288892.P3925479324216491501

`p?[or(2*n+3, A000719(n))]`
-/

namespace A288892.P3925479324216491501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 * n + 3 : ℤ) (A000719 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288892.P3925479324216491501

/-! ## A288892.P16179526404230032839

`or((p?[3*n+1]+2)/3, ∑[A215962(n+1)])`
-/

namespace A288892.P16179526404230032839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215962 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.roundAway ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 2 : ℚ) / 3)) (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A288892.P16179526404230032839

/-!
# A288893: Primes of the form k!14+2, where k!14 is the 14-way factorial number.

The programs for A288893, there is no canonical definition to state claims against.
-/

/-! ## A288893.P16900485900471444350

`p?[(n+1)*A271952(n)+2]`
-/

namespace A288893.P16900485900471444350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A271952 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A288893.P16900485900471444350

/-!
# A288895: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 521", based on the 5-celled von Neumann neighborhood.

The programs for A288895, there is no canonical definition to state claims against.
-/

/-! ## A288895.P14522030017436223598

`A289038(n)+A288050(n)-A288336(n)`
-/

namespace A288895.P14522030017436223598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289038 n + A288050 n - A288336 n

end

end A288895.P14522030017436223598

/-! ## A288895.P5973218686000350816

`A288903(n)+A288503(n)-A288336(n)`
-/

namespace A288895.P5973218686000350816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288903 n + A288503 n - A288336 n

end

end A288895.P5973218686000350816

/-! ## A288895.P13171504666620248688

`A288809(n)+A288805(n)-A288336(n)`
-/

namespace A288895.P13171504666620248688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288809 n + A288805 n - A288336 n

end

end A288895.P13171504666620248688

/-! ## A288895.P9921903217246683839

`A288810(n)+A288806(n)-A288336(n)`
-/

namespace A288895.P9921903217246683839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288810 n + A288806 n - A288336 n

end

end A288895.P9921903217246683839

/-! ## A288895.P93935831575594763

`A289375(n)+A288435(n)-A288336(n)`
-/

namespace A288895.P93935831575594763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289375 n + A288435 n - A288336 n

end

end A288895.P93935831575594763

/-! ## A288895.P14216686905906107163

`A289527(n)+A288300(n)-A288336(n)`
-/

namespace A288895.P14216686905906107163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289527 n + A288300 n - A288336 n

end

end A288895.P14216686905906107163

/-! ## A288895.P12841881923857879887

`A289937(n)+A288121(n)-A288336(n)`
-/

namespace A288895.P12841881923857879887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289937 n + A288121 n - A288336 n

end

end A288895.P12841881923857879887

/-! ## A288895.P14399072808041229682

`A289577(n)+A288494(n)-A288336(n)`
-/

namespace A288895.P14399072808041229682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289577 n + A288494 n - A288336 n

end

end A288895.P14399072808041229682

/-! ## A288895.P11120217053389541763

`A289963(n)+A288393(n)-A288336(n)`
-/

namespace A288895.P11120217053389541763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289963 n + A288393 n - A288336 n

end

end A288895.P11120217053389541763

/-! ## A288895.P11982134450924293716

`A289964(n)+A288394(n)-A288336(n)`
-/

namespace A288895.P11982134450924293716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289964 n + A288394 n - A288336 n

end

end A288895.P11982134450924293716

/-! ## A288895.P8905619417695008669

`∑[A011557(n)]+A057428(n)*A288336(n)`
-/

namespace A288895.P8905619417695008669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A057428 n * A288336 n

end

end A288895.P8905619417695008669

/-! ## A288895.P8959459181813858189

`A000042(n+1)+A000007(n)-A288336(n)`
-/

namespace A288895.P8959459181813858189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + A000007 n - A288336 n

end

end A288895.P8959459181813858189

/-! ## A288895.P2253261821719791585

`A000042(n+1)+A057428(n)*A288336(n)`
-/

namespace A288895.P2253261821719791585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (n + 1) + A057428 n * A288336 n

end

end A288895.P2253261821719791585

/-!
# A288896: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 521", based on the 5-celled von Neumann neighborhood.

The programs for A288896, there is no canonical definition to state claims against.
-/

/-! ## A288896.P7011377923998753206

`A000042(1+n)-A057427(n)*A288337(n)`
-/

namespace A288896.P7011377923998753206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (1 + n) - A057427 n * A288337 n

end

end A288896.P7011377923998753206

/-! ## A288896.P14471619204944949586

`A000042(1+n)-and(A001489(n), A288337(n))`
-/

namespace A288896.P14471619204944949586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (1 + n) - Int.land (A001489 n) (A288337 n)

end

end A288896.P14471619204944949586

/-! ## A288896.P14681103753557158398

`A007088(A288898(n))`
-/

namespace A288896.P14681103753557158398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288898 n).toNat

end

end A288896.P14681103753557158398

/-! ## A288896.P18125327504550825747

`A305989(A288897(n))`
-/

namespace A288896.P18125327504550825747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305989 (A288897 n).toNat

end

end A288896.P18125327504550825747

/-!
# A288897: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 521", based on the 5-celled von Neumann neighborhood.

The programs for A288897, there is no canonical definition to state claims against.
-/

/-! ## A288897.P3633888639079947706

`A095121(n)+1-A288338(n)`
-/

namespace A288897.P3633888639079947706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + (1 - A288338 n)

end

end A288897.P3633888639079947706

/-! ## A288897.P272337340605649897

`xor(record[A324713(n+1)], A288338(n))`
-/

namespace A288897.P272337340605649897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324713 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288338 n)

end

end A288897.P272337340605649897

/-! ## A288897.P212866754882446658

`xor(record[A324821(1+n)], A288338(n))`
-/

namespace A288897.P212866754882446658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324821 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A288338 n)

end

end A288897.P212866754882446658

/-! ## A288897.P10599835391368490454

`A052955(A004277(n))-A288338(n)`
-/

namespace A288897.P10599835391368490454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (A004277 n).toNat - A288338 n

end

end A288897.P10599835391368490454

/-! ## A288897.P5358216021918764156

`A126646(n)+A000007(n)-A288338(n)`
-/

namespace A288897.P5358216021918764156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n + A000007 n - A288338 n

end

end A288897.P5358216021918764156

/-! ## A288897.P173656737595576503

`A289040(n)+A288052(n)-A288338(n)`
-/

namespace A288897.P173656737595576503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289040 n + A288052 n - A288338 n

end

end A288897.P173656737595576503

/-! ## A288897.P1337418668111855016

`A288898(n)+A288339(n)-A288338(n)`
-/

namespace A288897.P1337418668111855016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288898 n + A288339 n - A288338 n

end

end A288897.P1337418668111855016

/-! ## A288897.P2640056929730788393

`A288905(n)+A288505(n)-A288338(n)`
-/

namespace A288897.P2640056929730788393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288905 n + A288505 n - A288338 n

end

end A288897.P2640056929730788393

/-! ## A288897.P7479301427836954867

`A289408(n)+A288014(n)-A288338(n)`
-/

namespace A288897.P7479301427836954867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289408 n + A288014 n - A288338 n

end

end A288897.P7479301427836954867

/-! ## A288897.P4128370034288988892

`A288807(n)+A288811(n)-A288338(n)`
-/

namespace A288897.P4128370034288988892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288807 n + (A288811 n - A288338 n)

end

end A288897.P4128370034288988892

/-! ## A288897.P18124530059530196721

`A288808(n)+A288812(n)-A288338(n)`
-/

namespace A288897.P18124530059530196721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288808 n + (A288812 n - A288338 n)

end

end A288897.P18124530059530196721

/-! ## A288897.P12722972799132290610

`A126646(n)-A288338(n)%A000079(n)`
-/

namespace A288897.P12722972799132290610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - Int.tmod (A288338 n) (A000079 n)

end

end A288897.P12722972799132290610

/-! ## A288897.P9920979841374839202

`xor(A126646(n)%A286508(n), A288338(n))`
-/

namespace A288897.P9920979841374839202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.tmod (A126646 n) (A286508 n)) (A288338 n)

end

end A288897.P9920979841374839202

/-!
# A288898: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 521", based on the 5-celled von Neumann neighborhood.

The programs for A288898, there is no canonical definition to state claims against.
-/

/-! ## A288898.P14366972756248384544

`A095121(n)+1-A288339(n)`
-/

namespace A288898.P14366972756248384544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095121 n + (1 - A288339 n)

end

end A288898.P14366972756248384544

/-! ## A288898.P14345013201588408165

`A198633(n)-(A288339(n)+1)`
-/

namespace A288898.P14345013201588408165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198633 n - (A288339 n + 1)

end

end A288898.P14345013201588408165

/-! ## A288898.P17000062689110470174

`or(1, A126646(n)-A288339(n))`
-/

namespace A288898.P17000062689110470174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A126646 n - A288339 n)

end

end A288898.P17000062689110470174

/-! ## A288898.P6598519814099495936

`or(1, ∑[A000079(n)]-A288339(n))`
-/

namespace A288898.P6598519814099495936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j - A288339 n)

end

end A288898.P6598519814099495936

/-! ## A288898.P10167928906852165670

`A288338(n)+A288897(n)-A288339(n)`
-/

namespace A288898.P10167928906852165670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288338 n + (A288897 n - A288339 n)

end

end A288898.P10167928906852165670

/-! ## A288898.P13868180575941069190

`A288807(n)+A288811(n)-A288339(n)`
-/

namespace A288898.P13868180575941069190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288807 n + (A288811 n - A288339 n)

end

end A288898.P13868180575941069190

/-! ## A288898.P17358566660158656696

`∑[A000079(n)]-A288339(n)%A175657(n)`
-/

namespace A288898.P17358566660158656696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - Int.tmod (A288339 n) (A175657 n)

end

end A288898.P17358566660158656696

/-!
# A288899: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 525", based on the 5-celled von Neumann neighborhood.

The programs for A288899, there is no canonical definition to state claims against.
-/

/-! ## A288899.P16119105842155647093

`A007088(A288901(n))`
-/

namespace A288899.P16119105842155647093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A288901 n).toNat

end

end A288899.P16119105842155647093

/-! ## A288899.P10071588212536556499

`A185544(2*A288901(n))`
-/

namespace A288899.P10071588212536556499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A288901 n).toNat

end

end A288899.P10071588212536556499

