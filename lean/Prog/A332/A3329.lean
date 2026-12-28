import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C032
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
import Seq.B009.C000
import Seq.B010.C000
import Seq.B011.C000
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_grind_references
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A332900: Lexicographically earliest infinite sequence such that a(i) = a(j) => f(i) = f(j), where f(n) = 0 if n > 1 and n is a square or twice square, with f(n) = n for all other numbers.

The programs for A332900, there is no canonical definition to state claims against.
-/

/-! ## A332900.P3475541090265927229

`A304492(A052410((n+1)²²))-char[8]`
-/

namespace A332900.P3475541090265927229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304492 (A052410 (((n + 1) ^ 2) ^ 2)).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A332900.P3475541090265927229

/-! ## A332900.P786074405260446392

`A007305(2^(A085985(n+1)+1))-char[8]`
-/

namespace A332900.P786074405260446392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007305 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A085985 (n + 1) + 1 : ℤ))).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A332900.P786074405260446392

/-! ## A332900.P5933341704627018924

`and(A085985(n+1)+A015161(n)!, A304492(n+1))`
-/

namespace A332900.P5933341704627018924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A085985 (n + 1) + (Nat.factorial (A015161 n).toNat : ℤ)) (A304492 (n + 1))

end

end A332900.P5933341704627018924

/-! ## A332900.P15695626657588892654

`A288325(A288324(n+1))+A085972(A304491(n+1))`
-/

namespace A332900.P15695626657588892654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288325 (A288324 (n + 1)).toNat + A085972 (A304491 (n + 1)).toNat

end

end A332900.P15695626657588892654

/-! ## A332900.P4658738232469335562

`A000005(A186748(n)+A010693(n)^A085985(n+1))`
-/

namespace A332900.P4658738232469335562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((A186748 n : ℚ) + (A010693 n : ℚ) ^ (A085985 (n + 1) : ℤ))).toNat

end

end A332900.P4658738232469335562

/-!
# A332901: Lexicographically earliest infinite sequence such that a(i) = a(j) => A278222(A332896(i)) = A278222(A332896(j)) for all i, j.

The programs for A332901, there is no canonical definition to state claims against.
-/

/-! ## A332901.P8767839402955050296

`A332898(n+1)+A051340(A185238(n))`
-/

namespace A332901.P8767839402955050296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332898 (n + 1) + A051340 (A185238 n).toNat

end

end A332901.P8767839402955050296

/-! ## A332901.P1638571394657230845

`A000120(A052940(A332898(A332997(A052940(n)))))`
-/

namespace A332901.P1638571394657230845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A052940 (A332898 (A332997 (A052940 n).toNat).toNat).toNat).toNat

end

end A332901.P1638571394657230845

/-! ## A332901.P9025525476444472736

`A058061(A085431(n+2))`
-/

namespace A332901.P9025525476444472736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058061 (A085431 (n + 2)).toNat

end

end A332901.P9025525476444472736

/-! ## A332901.P738132078500370868

`A332997(A086224(n))+A332898(n+1)`
-/

namespace A332901.P738132078500370868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332997 (A086224 n).toNat + A332898 (n + 1)

end

end A332901.P738132078500370868

/-! ## A332901.P7181321779447709266

`A105551(A006017(n))`
-/

namespace A332901.P7181321779447709266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105551 (A006017 n).toNat

end

end A332901.P7181321779447709266

/-!
# A332902: a(1) = 1, then after the first differences of A332809.

The programs for A332902, there is no canonical definition to state claims against.
-/

/-! ## A332902.P3235920853223365837

`1-Δ[A332810(A028310(n))]`
-/

namespace A332902.P3235920853223365837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332810 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A332902.P3235920853223365837

/-! ## A332902.P7083439176491747590

`Δ[A332809(A028310(n))%A005893(n)]`
-/

namespace A332902.P7083439176491747590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A332809 (A028310 n).toNat) (A005893 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332902.P7083439176491747590

/-! ## A332902.P9856297768441385360

`A332810(A028310(n))+1-A332810(n+1)`
-/

namespace A332902.P9856297768441385360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332810 (A028310 n).toNat + (1 - A332810 (n + 1))

end

end A332902.P9856297768441385360

/-! ## A332902.P6870781015169075412

`A332810(A028310(n))+A024000(A332810(n+1))`
-/

namespace A332902.P6870781015169075412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332810 (A028310 n).toNat + A024000 (A332810 (n + 1)).toNat

end

end A332902.P6870781015169075412

/-! ## A332902.P7072165374376054581

`A332809(n+1)-A057427(n)*A332809(A028310(n))`
-/

namespace A332902.P7072165374376054581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332809 (n + 1) - A057427 n * A332809 (A028310 n).toNat

end

end A332902.P7072165374376054581

/-! ## A332902.P11139716488181677585

`1-Δ[A332810(A000007(n)+n)]`
-/

namespace A332902.P11139716488181677585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332810 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A332902.P11139716488181677585

/-! ## A332902.P11741607354070307989

`Δ[A332809(A028310(n))+A057427(n)]`
-/

namespace A332902.P11741607354070307989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332809 (A028310 n).toNat + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332902.P11741607354070307989

/-!
# A332903: a(1) = 1, then after the first differences of A333123.

The programs for A332903, there is no canonical definition to state claims against.
-/

/-! ## A332903.P5652881775838761364

`A000007(n)+Δ[A333123(A028310(n))]`
-/

namespace A332903.P5652881775838761364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333123 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A332903.P5652881775838761364

/-! ## A332903.P3461667905940730678

`A333123(n+1)+A000007(n)-A333123(A028310(n))`
-/

namespace A332903.P3461667905940730678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333123 (n + 1) + (A000007 n - A333123 (A028310 n).toNat)

end

end A332903.P3461667905940730678

/-! ## A332903.P15373484644062440569

`A000007(n)+Δ[A333123(A123108(2*n))]`
-/

namespace A332903.P15373484644062440569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333123 (A123108 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A332903.P15373484644062440569

/-! ## A332903.P6682777582504904339

`Δ[A333123(A123108(2*n))+A057427(n)]`
-/

namespace A332903.P6682777582504904339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333123 (A123108 (2 * n)).toNat + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332903.P6682777582504904339

/-! ## A332903.P4380544458265342545

`Δ[A333123(A123108(2*n))%A003215(n)]`
-/

namespace A332903.P4380544458265342545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A333123 (A123108 (2 * n)).toNat) (A003215 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332903.P4380544458265342545

/-! ## A332903.P16724444286252808564

`Δ[A333123(A123108(2*n))+A036453(n+1)]`
-/

namespace A332903.P16724444286252808564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333123 (A123108 (2 * n)).toNat + A036453 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332903.P16724444286252808564

/-!
# A332906: Number of entries in the second cycles of all permutations of [n] when cycles are ordered by increasing lengths.

The programs for A332906, there is no canonical definition to state claims against.
-/

/-! ## A332906.P3784476859727154936

`A322383(∑[1+n]+2)`
-/

namespace A332906.P3784476859727154936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322383 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A332906.P3784476859727154936

/-! ## A332906.P17239523864433179734

`record[gcd(A098825(n), A322383(n+1))]`
-/

namespace A332906.P17239523864433179734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A098825 n) (A322383 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332906.P17239523864433179734

/-! ## A332906.P3406565810922074956

`record[gcd(A123125(n), A322383(n+2))]`
-/

namespace A332906.P3406565810922074956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A123125 n) (A322383 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332906.P3406565810922074956

/-! ## A332906.P16006864697730570410

`record[and(A287325(n), A322383(n+1))]`
-/

namespace A332906.P16006864697730570410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A287325 n) (A322383 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332906.P16006864697730570410

/-! ## A332906.P86735748266249414

`record[A322383(A133263(A037213(n)))]`
-/

namespace A332906.P86735748266249414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322383 (A133263 (A037213 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332906.P86735748266249414

/-! ## A332906.P17161545927615138016

`record[A322383(A133263(A142150(n)))]`
-/

namespace A332906.P17161545927615138016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322383 (A133263 (A142150 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332906.P17161545927615138016

/-!
# A332907: Number of entries in the third cycles of all permutations of [n] when cycles are ordered by increasing lengths.

The programs for A332907, there is no canonical definition to state claims against.
-/

/-! ## A332907.P17797987285005062502

`A322383(∑[n+2]+4)`
-/

namespace A332907.P17797987285005062502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322383 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A332907.P17797987285005062502

/-! ## A332907.P12175152749633442388

`record[A322383(n+6)%A322384(n+4)]`
-/

namespace A332907.P12175152749633442388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A322383 (n + 6)) (A322384 (n + 4))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332907.P12175152749633442388

/-! ## A332907.P12962552529663210016

`record[gcd(A322383(n+4), A398107(n))]`
-/

namespace A332907.P12962552529663210016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A322383 (n + 4)) (A398107 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332907.P12962552529663210016

/-!
# A332908: Number of entries in the fourth cycles of all permutations of [n] when cycles are ordered by increasing lengths.

The programs for A332908, there is no canonical definition to state claims against.
-/

/-! ## A332908.P556519633917322035

`A322383(A055999(n)+10)`
-/

namespace A332908.P556519633917322035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322383 (A055999 n + 10).toNat

end

end A332908.P556519633917322035

/-!
# A332909: Number of entries in the fifth cycles of all permutations of [n] when cycles are ordered by increasing lengths.

The programs for A332909, there is no canonical definition to state claims against.
-/

/-! ## A332909.P14286432351234134465

`A322383(A167499(3+n))`
-/

namespace A332909.P14286432351234134465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322383 (A167499 (3 + n)).toNat

end

end A332909.P14286432351234134465

/-!
# A332910: Number of entries in the sixth cycles of all permutations of [n] when cycles are ordered by increasing lengths.

The programs for A332910, there is no canonical definition to state claims against.
-/

/-! ## A332910.P5246599382532900783

`A322383(C(n+6, 2)+6)`
-/

namespace A332910.P5246599382532900783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322383 (Nat.choose (n + 6) 2 + 6)

end

end A332910.P5246599382532900783

/-!
# A332911: Number of entries in the seventh cycles of all permutations of [n] when cycles are ordered by increasing lengths.

The programs for A332911, there is no canonical definition to state claims against.
-/

/-! ## A332911.P6150648994139474545

`A322383(A000124(n+6)+6)`
-/

namespace A332911.P6150648994139474545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322383 (A000124 (n + 6) + 6).toNat

end

end A332911.P6150648994139474545

/-!
# A332912: Number of entries in the eighth cycles of all permutations of [n] when cycles are ordered by increasing lengths.

The programs for A332912, there is no canonical definition to state claims against.
-/

/-! ## A332912.P13169849870421365109

`A322383(eq[13, A066657(n)])`
-/

namespace A332912.P13169849870421365109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322383 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A332912.P13169849870421365109

/-!
# A332913: Number of entries in the ninth cycles of all permutations of [n] when cycles are ordered by increasing lengths.

The programs for A332913, there is no canonical definition to state claims against.
-/

/-! ## A332913.P11462146382359952713

`A322383(eq[17, A066657(n)])`
-/

namespace A332913.P11462146382359952713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322383 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A332913.P11462146382359952713

/-!
# A332914: Number of entries in the tenth cycles of all permutations of [n] when cycles are ordered by increasing lengths.

The programs for A332914, there is no canonical definition to state claims against.
-/

/-! ## A332914.P8523664886031067661

`A322383(eq[10, A130270(n+1)])`
-/

namespace A332914.P8523664886031067661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130270 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322383 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A332914.P8523664886031067661

/-!
# A332917: A332916(n)/2^a(n) is the average number of binary strings of length n with Levenshtein distance <= 3 from a uniform randomly sampled binary string of this length.

The programs for A332917, the canonical program `A332917.P5532838795615469198` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332917 has offset 3).

The definition of A332917 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332917.P5532838795615469198

`Δ[A092391(A289207(n))]+n`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A332917

/-- `Δ[A092391(A289207(n))]+n` -/
def P5532838795615469198.Spec : Prop :=
  ∀ n, P5532838795615469198.a n = A332917 (n + 3)

theorem P5532838795615469198.correct : P5532838795615469198.Spec := by
  intro n
  simp only [A332917, Nat.add_sub_cancel]

end A332917

/-! ## A332917.P14746300064918124834

`Δ[A092391(A289207(n))-A080956(n)]`
-/

namespace A332917.P14746300064918124834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092391 (A289207 n).toNat - A080956 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332917.P14746300064918124834

namespace A332917

/-- `Δ[A092391(A289207(n))-A080956(n)]` -/
def P14746300064918124834.Spec : Prop :=
  ∀ n, P14746300064918124834.a n = A332917 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P14746300064918124834.correct : P14746300064918124834.Spec := by
  sequence_tactic Tactics.unfold_references [A332917] [A332917.P14746300064918124834.f1, A332917.P14746300064918124834.a, A332917.P5532838795615469198.f1, A332917.P5532838795615469198.a] [A080956, A080956.P12689175688767201437.a, A092391, A092391.P1831081500129819331.a, A289207, A289207.P330536298103613015.a, A000120, A000120.P2816527436160941581.a, A000217, A000217.P10269402890581615239.a, A005187, A005187.P3874015513960485494.a] {features := ["choose"]}

end A332917

/-! ## A332917.P11336414896641109911

`A005843(n)-(n-Δ[A092391(A289207(n))])`
-/

namespace A332917.P11336414896641109911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092391 (A289207 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n - ((n : ℤ) - (f1 (n + 1) - f1 n))

end

end A332917.P11336414896641109911

namespace A332917

/-- `A005843(n)-(n-Δ[A092391(A289207(n))])` -/
def P11336414896641109911.Spec : Prop :=
  ∀ n, P11336414896641109911.a n = A332917 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P11336414896641109911.correct : P11336414896641109911.Spec := by
  sequence_tactic Tactics.unfold_references [A332917] [A332917.P11336414896641109911.f1, A332917.P11336414896641109911.a, A332917.P5532838795615469198.f1, A332917.P5532838795615469198.a] [A005843, A005843.P3167286115683555970.a, A092391, A092391.P1831081500129819331.a, A289207, A289207.P330536298103613015.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a] {features := []}

end A332917

/-! ## A332917.P3661418211032283679

`2-val(A052955(A004277(n))-(n-2), 2)+n`
-/

namespace A332917.P3661418211032283679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (SequenceMachineLib.valuation (A052955 (A004277 n).toNat - ((n : ℤ) - 2)).toNat 2 : ℤ) + (n : ℤ)

end

end A332917.P3661418211032283679

namespace A332917

/-- `2-val(A052955(A004277(n))-(n-2), 2)+n` -/
def P3661418211032283679.Spec : Prop :=
  ∀ n, P3661418211032283679.a n = A332917 (n + 3)

end A332917

/-! ## A332917.P8998180093611569064

`n+2-val(∏[n+3]-(n-1), 2)`
-/

namespace A332917.P8998180093611569064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - (SequenceMachineLib.valuation (((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n : ℤ) - 1)).toNat 2 : ℤ)

end

end A332917.P8998180093611569064

namespace A332917

/-- `n+2-val(∏[n+3]-(n-1), 2)` -/
def P8998180093611569064.Spec : Prop :=
  ∀ n, P8998180093611569064.a n = A332917 (n + 3)

end A332917

/-!
# A332918: Average number of binary strings of length n with Levenshtein distance <= 3 from a uniform randomly sampled binary string of this length, rounded to nearest integer.

The programs for A332918, the canonical program `A332918.P6503469499650915376` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332918 has offset 3).

The definition of A332918 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332918.P10968477491482124046

`round(A332916(n+3)/2^A332917(n+3))`
-/

namespace A332918.P10968477491482124046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A332916 (n + 3) : ℚ) / (2 : ℚ) ^ (A332917 (n + 3) : ℤ))

end

end A332918.P10968477491482124046

namespace A332918

/-- `round(A332916(n+3)/2^A332917(n+3))` -/
def P10968477491482124046.Spec : Prop :=
  ∀ n, P10968477491482124046.a n = A332918 (n + 3)

end A332918

/-! ## A332918.P6503469499650915376

`ogf((8-8x+5x^2+4x^3-5x^4+13x^5-3x^6+2x^7-x^8+3x^10-4x^11+3x^12-x^13)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332918

/-- `ogf((8-8x+5x^2+4x^3-5x^4+13x^5-3x^6+2x^7-x^8+3x^10-4x^11+3x^12-x^13)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))` -/
def P6503469499650915376.Spec : Prop :=
  ∀ n, P6503469499650915376.a n = A332918 (n + 3)

theorem P6503469499650915376.correct : P6503469499650915376.Spec := by
  intro n
  simp only [A332918, Nat.add_sub_cancel]

end A332918

/-!
# A332919: a(n) is the sum of the sums of squared digits of all n-digit numbers.

The programs for A332919, the canonical program `A332919.P13899088447934731004` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332919 has offset 1).

The definition of A332919 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332919.P5595880922801278811

`ogf((285-285x)/(1-20x+100x^2))`
-/

namespace A332919.P5595880922801278811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [285, -285] [1, -20, 100] n

end

end A332919.P5595880922801278811

namespace A332919

/-- `ogf((285-285x)/(1-20x+100x^2))` -/
def P5595880922801278811.Spec : Prop :=
  ∀ n, P5595880922801278811.a n = A332919 (n + 1)

end A332919

/-! ## A332919.P13899088447934731004

`57*2^(n-1)*5^n*(1+9*(n+1))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332919

/-- `57*2^(n-1)*5^n*(1+9*(n+1))` -/
def P13899088447934731004.Spec : Prop :=
  ∀ n, P13899088447934731004.a n = (A332919 (n + 1) : ℚ)

end A332919

/-! ## A332919.P10268314397588813988

`Δ[57/2*A126431(n)]`
-/

namespace A332919.P10268314397588813988
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (57 : ℚ) / 2 * (A126431 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332919.P10268314397588813988

namespace A332919

/-- `Δ[57/2*A126431(n)]` -/
def P10268314397588813988.Spec : Prop :=
  ∀ n, P10268314397588813988.a n = (A332919 (n + 1) : ℚ)

end A332919

/-!
# A332922: 2*a(n) are the perimeters of distinct triangles with integer sides i <= j <= k, whose area equals 2 times their perimeter. Terms occurring more than once belong to different triangles.

The programs for A332922, there is no canonical definition to state claims against.
-/

/-! ## A332922.P5820371690553651939

`3*(A070939(A241024(n+1))+1)`
-/

namespace A332922.P5820371690553651939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A070939 (A241024 (n + 1)).toNat + 1)

end

end A332922.P5820371690553651939

/-! ## A332922.P17959390154817500069

`3*(n+7-A185284(A312014(n)))`
-/

namespace A332922.P17959390154817500069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((n + 7 : ℤ) - A185284 (A312014 n).toNat)

end

end A332922.P17959390154817500069

/-! ## A332922.P9166914703424203015

`3*(n+7-A341994(A030226(n+1)))`
-/

namespace A332922.P9166914703424203015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((n + 7 : ℤ) - A341994 (A030226 (n + 1)).toNat)

end

end A332922.P9166914703424203015

/-!
# A332928: Number of entries in the n-th cycles of all permutations of [2n] when cycles are ordered by decreasing lengths.

The programs for A332928, there is no canonical definition to state claims against.
-/

/-! ## A332928.P11277126617401638568

`A322384(C(2*(n+1), 2)+n+1)`
-/

namespace A332928.P11277126617401638568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322384 (Nat.choose (2 * (n + 1)) 2 + (n + 1))

end

end A332928.P11277126617401638568

/-! ## A332928.P15056838280137745105

`A322384(2*(n+1)²)`
-/

namespace A332928.P15056838280137745105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322384 (2 * (n + 1) ^ 2)

end

end A332928.P15056838280137745105

/-! ## A332928.P19654390804137952

`record[A322384(A168281(n+1))]`
-/

namespace A332928.P19654390804137952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322384 (A168281 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332928.P19654390804137952

/-! ## A332928.P8196476990797331728

`record[A322384(∑[A168232(n+1)])]`
-/

namespace A332928.P8196476990797331728
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168232 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322384 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332928.P8196476990797331728

/-! ## A332928.P4596466908267462722

`record[A322384(Δ[A049778(n+1)])]`
-/

namespace A332928.P4596466908267462722
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049778 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322384 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332928.P4596466908267462722

/-!
# A332930: Number of polyominoes with n cells on the order-6 square tiling of the hyperbolic plane.

The programs for A332930, there is no canonical definition to state claims against.
-/

/-! ## A332930.P16745254480697503713

`A008620(A027923(n!))`
-/

namespace A332930.P16745254480697503713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A027923 (Nat.factorial n)).toNat

end

end A332930.P16745254480697503713

/-! ## A332930.P13424533361129039283

`A255934(or(5, A073155(n)))`
-/

namespace A332930.P13424533361129039283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255934 (Int.lor 5 (A073155 n)).toNat

end

end A332930.P13424533361129039283

/-! ## A332930.P13702886732516594449

`row(row(A058187(A014288(n))))`
-/

namespace A332930.P13702886732516594449
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.triRow (A058187 (A014288 n).toNat).toNat)

end

end A332930.P13702886732516594449

/-! ## A332930.P2243641059064943409

`A162340(floor(A000105(n)/2))`
-/

namespace A332930.P2243641059064943409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162340 ⌊(A000105 n : ℚ) / 2⌋.toNat

end

end A332930.P2243641059064943409

/-!
# A332931: Sum of round(sqrt(d)) where d runs through the divisors of n.

The programs for A332931, the canonical program `A332931.P8008434739767910089` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332931 has offset 1).

The definition of A332931 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332931.P8008434739767910089

`∑{d}[n+1, floor(1/2+sqrt(#))]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332931

/-- `∑{d}[n+1, floor(1/2+sqrt(#))]` -/
def P8008434739767910089.Spec : Prop :=
  ∀ n, P8008434739767910089.a n = A332931 (n + 1)

theorem P8008434739767910089.correct : P8008434739767910089.Spec := by
  intro n
  simp only [A332931, Nat.add_sub_cancel]

end A332931

/-! ## A332931.P8328243146562236796

`∑{d}[-xor(n, -1), round(sqrt(#))]`
-/

namespace A332931.P8328243146562236796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (n : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, SequenceMachineLib.roundAway (Real.sqrt (d : ℝ))

end

end A332931.P8328243146562236796

namespace A332931

/-- `∑{d}[-xor(n, -1), round(sqrt(#))]` -/
def P8328243146562236796.Spec : Prop :=
  ∀ n, P8328243146562236796.a n = A332931 (n + 1)

end A332931

/-! ## A332931.P7036548538851533179

`∑{d}[1+n, A001670(#)]/2`
-/

namespace A332931.P7036548538851533179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), A001670 d : ℤ) : ℚ) / 2

end

end A332931.P7036548538851533179

namespace A332931

/-- `∑{d}[1+n, A001670(#)]/2` -/
def P7036548538851533179.Spec : Prop :=
  ∀ n, P7036548538851533179.a n = (A332931 (n + 1) : ℚ)

end A332931

/-! ## A332931.P5213679097387657524

`abs(∑{d}[n+1, #-A000037(#)])`
-/

namespace A332931.P5213679097387657524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ d ∈ Nat.divisors (f1 n), ((d : ℤ) - A000037 d)|

end

end A332931.P5213679097387657524

namespace A332931

/-- `abs(∑{d}[n+1, #-A000037(#)])` -/
def P5213679097387657524.Spec : Prop :=
  ∀ n, P5213679097387657524.a n = A332931 (n + 1)

end A332931

/-! ## A332931.P2216089643728563492

`A004526(∑{d}[n+1, A001670(#)])`
-/

namespace A332931.P2216089643728563492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (∑ d ∈ Nat.divisors (f1 n), A001670 d).toNat

end

end A332931.P2216089643728563492

namespace A332931

/-- `A004526(∑{d}[n+1, A001670(#)])` -/
def P2216089643728563492.Spec : Prop :=
  ∀ n, P2216089643728563492.a n = A332931 (n + 1)

end A332931

/-! ## A332931.P18203972099516191073

`A032742(∑{d}[n+1, A001670(#)])`
-/

namespace A332931.P18203972099516191073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (∑ d ∈ Nat.divisors (f1 n), A001670 d).toNat

end

end A332931.P18203972099516191073

namespace A332931

/-- `A032742(∑{d}[n+1, A001670(#)])` -/
def P18203972099516191073.Spec : Prop :=
  ∀ n, P18203972099516191073.a n = A332931 (n + 1)

end A332931

/-! ## A332931.P7148926724380155184

`∑{d}[n+1, A100795(#+#)]/2`
-/

namespace A332931.P7148926724380155184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), A100795 (d + d) : ℤ) : ℚ) / 2

end

end A332931.P7148926724380155184

namespace A332931

/-- `∑{d}[n+1, A100795(#+#)]/2` -/
def P7148926724380155184.Spec : Prop :=
  ∀ n, P7148926724380155184.a n = (A332931 (n + 1) : ℚ)

end A332931

/-!
# A332932: Sum of ceiling(sqrt(d)) where d runs through the divisors of n.

The programs for A332932, the canonical program `A332932.P1495681285893349047` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332932 has offset 1).

The definition of A332932 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332932.P1495681285893349047

`∑{d}[n+1, ceil(sqrt(#))]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332932

/-- `∑{d}[n+1, ceil(sqrt(#))]` -/
def P1495681285893349047.Spec : Prop :=
  ∀ n, P1495681285893349047.a n = A332932 (n + 1)

theorem P1495681285893349047.correct : P1495681285893349047.Spec := by
  intro n
  simp only [A332932, Nat.add_sub_cancel]

end A332932

/-! ## A332932.P7179859302595689618

`A056595(n+1)+∑{d}[n+1, floor(sqrt(#))]`
-/

namespace A332932.P7179859302595689618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056595 (n + 1) + ((∑ d ∈ Nat.divisors (f1 n), Nat.sqrt d : ℕ) : ℤ)

end

end A332932.P7179859302595689618

namespace A332932

/-- `A056595(n+1)+∑{d}[n+1, floor(sqrt(#))]` -/
def P7179859302595689618.Spec : Prop :=
  ∀ n, P7179859302595689618.a n = A332932 (n + 1)

end A332932

/-! ## A332932.P1709770768571962258

`A086671(n+1)+A056595(n+1)`
-/

namespace A332932.P1709770768571962258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086671 (n + 1) + A056595 (n + 1)

end

end A332932.P1709770768571962258

namespace A332932

/-- `A086671(n+1)+A056595(n+1)` -/
def P1709770768571962258.Spec : Prop :=
  ∀ n, P1709770768571962258.a n = A332932 (n + 1)

end A332932

/-! ## A332932.P10133181885208494854

`A401865(n+1)+A000005(n+1)`
-/

namespace A332932.P10133181885208494854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401865 (n + 1) + A000005 (n + 1)

end

end A332932.P10133181885208494854

namespace A332932

/-- `A401865(n+1)+A000005(n+1)` -/
def P10133181885208494854.Spec : Prop :=
  ∀ n, P10133181885208494854.a n = A332932 (n + 1)

end A332932

/-! ## A332932.P15221791638513627293

`A086671(n+1)+A332935(n+1)-A332933(n+1)`
-/

namespace A332932.P15221791638513627293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086671 (n + 1) + (A332935 (n + 1) - A332933 (n + 1))

end

end A332932.P15221791638513627293

namespace A332932

/-- `A086671(n+1)+A332935(n+1)-A332933(n+1)` -/
def P15221791638513627293.Spec : Prop :=
  ∀ n, P15221791638513627293.a n = A332932 (n + 1)

end A332932

/-!
# A332933: Sum of floor(d^(3/2)) where d runs through the divisors of n.

The programs for A332933, the canonical program `A332933.P13431352946191094713` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332933 has offset 1).

The definition of A332933 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332933.P13431352946191094713

`∑{d}[n+1, floor(sqrt(#^3))]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332933

/-- `∑{d}[n+1, floor(sqrt(#^3))]` -/
def P13431352946191094713.Spec : Prop :=
  ∀ n, (P13431352946191094713.a n : ℤ) = A332933 (n + 1)

theorem P13431352946191094713.correct : P13431352946191094713.Spec := by
  intro n
  simp only [A332933, Nat.add_sub_cancel]

end A332933

/-! ## A332933.P7675717936645588368

`∑{d}[n+1, ceil(sqrt(#^3))]-A056595(n+1)`
-/

namespace A332933.P7675717936645588368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ⌈Real.sqrt (d ^ 3 : ℝ)⌉ - A056595 (n + 1)

end

end A332933.P7675717936645588368

namespace A332933

/-- `∑{d}[n+1, ceil(sqrt(#^3))]-A056595(n+1)` -/
def P7675717936645588368.Spec : Prop :=
  ∀ n, P7675717936645588368.a n = A332933 (n + 1)

end A332933

/-! ## A332933.P1472135177701803548

`A332935(n+1)-A056595(n+1)`
-/

namespace A332933.P1472135177701803548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332935 (n + 1) - A056595 (n + 1)

end

end A332933.P1472135177701803548

namespace A332933

/-- `A332935(n+1)-A056595(n+1)` -/
def P1472135177701803548.Spec : Prop :=
  ∀ n, P1472135177701803548.a n = A332933 (n + 1)

end A332933

/-! ## A332933.P2485809533440041804

`A086671(n+1)+A332935(n+1)-A332932(n+1)`
-/

namespace A332933.P2485809533440041804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086671 (n + 1) + (A332935 (n + 1) - A332932 (n + 1))

end

end A332933.P2485809533440041804

namespace A332933

/-- `A086671(n+1)+A332935(n+1)-A332932(n+1)` -/
def P2485809533440041804.Spec : Prop :=
  ∀ n, P2485809533440041804.a n = A332933 (n + 1)

end A332933

/-!
# A332934: Sum of round(d^(3/2)) where d runs through the divisors of n.

The programs for A332934, the canonical program `A332934.P5186518608748175517` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332934 has offset 1).

The definition of A332934 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332934.P5186518608748175517

`∑{d}[n+1, floor(1/2+sqrt(#^3))]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332934

/-- `∑{d}[n+1, floor(1/2+sqrt(#^3))]` -/
def P5186518608748175517.Spec : Prop :=
  ∀ n, P5186518608748175517.a n = A332934 (n + 1)

theorem P5186518608748175517.correct : P5186518608748175517.Spec := by
  intro n
  simp only [A332934, Nat.add_sub_cancel]

end A332934

/-!
# A332935: Sum of ceiling(n^(3/2)) where d runs through the divisors of n.

The programs for A332935, the canonical program `A332935.P18370354576889052317` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332935 has offset 1).

The definition of A332935 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332935.P18370354576889052317

`∑{d}[n+1, ceil(sqrt(#^3))]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332935

/-- `∑{d}[n+1, ceil(sqrt(#^3))]` -/
def P18370354576889052317.Spec : Prop :=
  ∀ n, P18370354576889052317.a n = A332935 (n + 1)

theorem P18370354576889052317.correct : P18370354576889052317.Spec := by
  intro n
  simp only [A332935, Nat.add_sub_cancel]

end A332935

/-! ## A332935.P17519693241397523991

`A056595(n+1)+∑{d}[n+1, floor(sqrt(#^3))]`
-/

namespace A332935.P17519693241397523991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056595 (n + 1) + ((∑ d ∈ Nat.divisors (f1 n), Nat.sqrt (d ^ 3) : ℕ) : ℤ)

end

end A332935.P17519693241397523991

namespace A332935

/-- `A056595(n+1)+∑{d}[n+1, floor(sqrt(#^3))]` -/
def P17519693241397523991.Spec : Prop :=
  ∀ n, P17519693241397523991.a n = A332935 (n + 1)

end A332935

/-! ## A332935.P17777515062741510055

`A332933(n+1)+A056595(n+1)`
-/

namespace A332935.P17777515062741510055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332933 (n + 1) + A056595 (n + 1)

end

end A332935.P17777515062741510055

namespace A332935

/-- `A332933(n+1)+A056595(n+1)` -/
def P17777515062741510055.Spec : Prop :=
  ∀ n, P17777515062741510055.a n = A332935 (n + 1)

end A332935

/-! ## A332935.P16347392992623528118

`A332932(n+1)+A332933(n+1)-A086671(n+1)`
-/

namespace A332935.P16347392992623528118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332932 (n + 1) + (A332933 (n + 1) - A086671 (n + 1))

end

end A332935.P16347392992623528118

namespace A332935

/-- `A332932(n+1)+A332933(n+1)-A086671(n+1)` -/
def P16347392992623528118.Spec : Prop :=
  ∀ n, P16347392992623528118.a n = A332935 (n + 1)

end A332935

/-!
# A332936: Number of blue nodes in n-th power graph W exponentiation of a cycle graph with 7 blue nodes and 1 green node.

The programs for A332936, the canonical program `A332936.P17568384257703294195` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332936 has offset 0).

The definition of A332936 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332936.P17568384257703294195

`8*a(n-1)-3*a(n-2)` with `a(0)=7, a(1)=51`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332936

/-- `8*a(n-1)-3*a(n-2)` -/
def P17568384257703294195.Spec : Prop :=
  ∀ n, P17568384257703294195.a n = A332936 n

theorem P17568384257703294195.correct : P17568384257703294195.Spec := by
  intro n
  simp only [A332936]

end A332936

/-! ## A332936.P10641487625533395544

`7*A190976(n+1)-5*A190976(n)`
-/

namespace A332936.P10641487625533395544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A190976 (n + 1) - 5 * A190976 n

end

end A332936.P10641487625533395544

namespace A332936

/-- `7*A190976(n+1)-5*A190976(n)` -/
def P10641487625533395544.Spec : Prop :=
  ∀ n, P10641487625533395544.a n = A332936 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10641487625533395544.correct : P10641487625533395544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332936] [A332936.P10641487625533395544.a, A332936.P17568384257703294195.a] [A190976, A190976.P14887446132807127778.a]

end A332936

/-! ## A332936.P4069240321380781378

`ogf((7-5x)/(1-8x+3x^2))`
-/

namespace A332936.P4069240321380781378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -5] [1, -8, 3] n

end

end A332936.P4069240321380781378

namespace A332936

/-- `ogf((7-5x)/(1-8x+3x^2))` -/
def P4069240321380781378.Spec : Prop :=
  ∀ n, P4069240321380781378.a n = A332936 n

/-- Found by the tactic `generating_function`. -/
theorem P4069240321380781378.correct : P4069240321380781378.Spec := by
  sequence_tactic Tactics.generating_function [A332936] [A332936.P4069240321380781378.a, A332936.P17568384257703294195.a] [] {numerator := [7, -5], denominator := [1, -8, 3], expansion := "program", seeds := 2, shifts := [1, 2], features := []}

end A332936

/-! ## A332936.P7404731177009258793

`Δ[A331211(n)/2]`
-/

namespace A332936.P7404731177009258793
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331211 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332936.P7404731177009258793

namespace A332936

/-- `Δ[A331211(n)/2]` -/
def P7404731177009258793.Spec : Prop :=
  ∀ n, P7404731177009258793.a n = (A332936 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7404731177009258793.correct : P7404731177009258793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332936] [A332936.P7404731177009258793.f1, A332936.P7404731177009258793.a, A332936.P17568384257703294195.a] [A331211, A331211.P16800113602452075746.a]

end A332936

/-! ## A332936.P8159433704791339106

`Δ[(A154636(n+1)-∑[A154636(n)])/2]`
-/

namespace A332936.P8159433704791339106
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154636 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A154636 (n + 1) - ∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332936.P8159433704791339106

namespace A332936

/-- `Δ[(A154636(n+1)-∑[A154636(n)])/2]` -/
def P8159433704791339106.Spec : Prop :=
  ∀ n, P8159433704791339106.a n = (A332936 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8159433704791339106.correct : P8159433704791339106.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A332936] [A332936.P8159433704791339106.f2, A332936.P8159433704791339106.f1, A332936.P8159433704791339106.a, A332936.P17568384257703294195.a] [A154636, A154636.P17438834934374412594.a]

end A332936

/-!
# A332937: a(n) is the greatest common divisor of the first two terms of row n of the Wythoff array (A035513).

The programs for A332937, the canonical program `A332937.P3500208439282462384` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332937 has offset 1).

The definition of A332937 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332937.P9020429130210863348

`gcd(floor(ϕ*(n+1)), n)`
-/

namespace A332937.P9020429130210863348
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊Real.goldenRatio * (n + 1 : ℝ)⌋ (n : ℤ)

end

end A332937.P9020429130210863348

namespace A332937

/-- `gcd(floor(ϕ*(n+1)), n)` -/
def P9020429130210863348.Spec : Prop :=
  ∀ n, (P9020429130210863348.a n : ℤ) = A332937 (n + 1)

end A332937

/-! ## A332937.P11507332647495743131

`gcd(2*ceil((n+1)/ϕ), 2*n)/2`
-/

namespace A332937.P11507332647495743131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.gcd (2 * ⌈(n + 1 : ℝ) / Real.goldenRatio⌉) (2 * n : ℤ) : ℚ) / 2

end

end A332937.P11507332647495743131

namespace A332937

/-- `gcd(2*ceil((n+1)/ϕ), 2*n)/2` -/
def P11507332647495743131.Spec : Prop :=
  ∀ n, P11507332647495743131.a n = (A332937 (n + 1) : ℚ)

end A332937

/-! ## A332937.P655214205791079232

`sqrt(gcd(n², A022344(n)))`
-/

namespace A332937.P655214205791079232
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Int.gcd (n ^ 2 : ℤ) (A022344 n) : ℝ)

end

end A332937.P655214205791079232

namespace A332937

/-- `sqrt(gcd(n², A022344(n)))` -/
def P655214205791079232.Spec : Prop :=
  ∀ n, P655214205791079232.a n = (A332937 (n + 1) : ℝ)

end A332937

/-! ## A332937.P3500208439282462384

`A004525(gcd(2*n, ∑[2*A001468(n)]))`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A332937

/-- `A004525(gcd(2*n, ∑[2*A001468(n)]))` -/
def P3500208439282462384.Spec : Prop :=
  ∀ n, P3500208439282462384.a n = A332937 (n + 1)

theorem P3500208439282462384.correct : P3500208439282462384.Spec := by
  intro n
  simp only [A332937, Nat.add_sub_cancel]

end A332937

/-!
# A332938: Indices of the primitive rows of the Wythoff array (A035513); see Comments.

The programs for A332938, the canonical program `A332938.P1381173369716588934` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332938 has offset 1).

The definition of A332938 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332938.P12774686953649898095

`eq[1, gcd(n, floor(ϕ*(n+1)))]+1`
-/

namespace A332938.P12774686953649898095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A332938.P12774686953649898095

namespace A332938

/-- `eq[1, gcd(n, floor(ϕ*(n+1)))]+1` -/
def P12774686953649898095.Spec : Prop :=
  ∀ n, (P12774686953649898095.a n : ℤ) = A332938 (n + 1)

end A332938

/-! ## A332938.P1381173369716588934

`eq[1, A332937(1+n)]+1`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A332938

/-- `eq[1, A332937(1+n)]+1` -/
def P1381173369716588934.Spec : Prop :=
  ∀ n, (P1381173369716588934.a n : ℤ) = A332938 (n + 1)

theorem P1381173369716588934.correct : P1381173369716588934.Spec := by
  intro n
  simp only [A332938, Nat.add_sub_cancel]

end A332938

/-! ## A332938.P4542068889380819123

`comp[A360374(n+1)-1]+1`
-/

namespace A332938.P4542068889380819123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360374 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A332938.P4542068889380819123

namespace A332938

/-- `comp[A360374(n+1)-1]+1` -/
def P4542068889380819123.Spec : Prop :=
  ∀ n, (P4542068889380819123.a n : ℤ) = A332938 (n + 1)

end A332938

/-! ## A332938.P22178501907075100

`eq[1, A000027(gcd(n-2*n, ceil((n+1)/ϕ)))]+1`
-/

namespace A332938.P22178501907075100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (Int.gcd ((n : ℤ) - (2 * n : ℤ)) ⌈(n + 1 : ℝ) / Real.goldenRatio⌉)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A332938.P22178501907075100

namespace A332938

/-- `eq[1, A000027(gcd(n-2*n, ceil((n+1)/ϕ)))]+1` -/
def P22178501907075100.Spec : Prop :=
  ∀ n, (P22178501907075100.a n : ℤ) = A332938 (n + 1)

end A332938

/-! ## A332938.P17162243321397211355

`record[A000027(n+1)/A332937(n+1)]`
-/

namespace A332938.P17162243321397211355
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A332937 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332938.P17162243321397211355

namespace A332938

/-- `record[A000027(n+1)/A332937(n+1)]` -/
def P17162243321397211355.Spec : Prop :=
  ∀ n, P17162243321397211355.a n = (A332938 (n + 1) : ℚ)

end A332938

/-! ## A332938.P2997352930832938088

`lt[gcd(n, A022344(n)), 2]+1`
-/

namespace A332938.P2997352930832938088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A022344 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A332938.P2997352930832938088

namespace A332938

/-- `lt[gcd(n, A022344(n)), 2]+1` -/
def P2997352930832938088.Spec : Prop :=
  ∀ n, (P2997352930832938088.a n : ℤ) = A332938 (n + 1)

end A332938

/-! ## A332938.P14175744362920694324

`record[A005408(n)-n*A332937(n+1)]`
-/

namespace A332938.P14175744362920694324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - (n : ℤ) * A332937 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332938.P14175744362920694324

namespace A332938

/-- `record[A005408(n)-n*A332937(n+1)]` -/
def P14175744362920694324.Spec : Prop :=
  ∀ n, P14175744362920694324.a n = A332938 (n + 1)

end A332938

/-! ## A332938.P16922516738009536282

`eq[1, gcd(A028310(n)-1, ceil(n/ϕ))]`
-/

namespace A332938.P16922516738009536282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A028310 n - 1) ⌈(n : ℝ) / Real.goldenRatio⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A332938.P16922516738009536282

namespace A332938

/-- `eq[1, gcd(A028310(n)-1, ceil(n/ϕ))]` -/
def P16922516738009536282.Spec : Prop :=
  ∀ n, (P16922516738009536282.a n : ℤ) = A332938 (n + 1)

end A332938

/-! ## A332938.P10154086426893792672

`record[A008611(3*n)/A332937(n+1)]`
-/

namespace A332938.P10154086426893792672
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008611 (3 * n) : ℚ) / (A332937 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332938.P10154086426893792672

namespace A332938

/-- `record[A008611(3*n)/A332937(n+1)]` -/
def P10154086426893792672.Spec : Prop :=
  ∀ n, P10154086426893792672.a n = (A332938 (n + 1) : ℚ)

end A332938

/-!
# A332939: The number of steps to return to the origin for a walk on a 2D square grid where the walk changes direction to move as close as possible toward the origin after it has taken a prime number of steps; backtracking on its previous step is not allowed.

The programs for A332939, there is no canonical definition to state claims against.
-/

/-! ## A332939.P8405561317313795961

`A035026(A080138(∑[n+1]))`
-/

namespace A332939.P8405561317313795961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035026 (A080138 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A332939.P8405561317313795961

/-!
# A332940: a(n) is the least prime p such that p = x^2 + (2g+1)*y^2 and p != 2*g+1 and p mod (2g+1) != 1 where g is the n-th Sophie Germain prime.

The programs for A332940, there is no canonical definition to state claims against.
-/

/-! ## A332940.P7588425744708117949

`A275115(A005385(n+1))`
-/

namespace A332940.P7588425744708117949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275115 (A005385 (n + 1)).toNat

end

end A332940.P7588425744708117949

/-!
# A332941: Lexicographically earliest sequence of positive numbers in which no set of consecutive terms sums to a prime.

The programs for A332941, there is no canonical definition to state claims against.
-/

/-! ## A332941.P3024801777299187941

`Δ[A072545(n)]`
-/

namespace A332941.P3024801777299187941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072545 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332941.P3024801777299187941

/-! ## A332941.P12724496205503391471

`A072545(1+n)-A072545(n)`
-/

namespace A332941.P12724496205503391471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072545 (1 + n) - A072545 n

end

end A332941.P12724496205503391471

/-! ## A332941.P10642880726324621492

`Δ[A025043(1+n)]`
-/

namespace A332941.P10642880726324621492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025043 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332941.P10642880726324621492

/-! ## A332941.P10341918331349904180

`A025043(n+2)-A025043(n+1)`
-/

namespace A332941.P10341918331349904180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025043 (n + 2) - A025043 (n + 1)

end

end A332941.P10341918331349904180

/-! ## A332941.P4739095899068674539

`Δ[eq[0, A014589(n)]]`
-/

namespace A332941.P4739095899068674539
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014589 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A332941.P4739095899068674539

/-! ## A332941.P13272774988799651576

`Δ[A227764(n+1)]`
-/

namespace A332941.P13272774988799651576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227764 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332941.P13272774988799651576

/-! ## A332941.P15553425481159336696

`A227764(n+2)-A227764(n+1)`
-/

namespace A332941.P15553425481159336696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227764 (n + 2) - A227764 (n + 1)

end

end A332941.P15553425481159336696

/-!
# A332942: Number of entries in the second blocks of all set partitions of [n] when blocks are ordered by increasing lengths.

The programs for A332942, there is no canonical definition to state claims against.
-/

/-! ## A332942.P5206077021884701394

`A319298(2+∑[1+n])`
-/

namespace A332942.P5206077021884701394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319298 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A332942.P5206077021884701394

/-! ## A332942.P5856501495408745403

`record[A319298(A061579(n)+3)]`
-/

namespace A332942.P5856501495408745403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319298 (A061579 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332942.P5856501495408745403

/-! ## A332942.P9585348030579453750

`record[A319298(A276946(n+1)+2)]`
-/

namespace A332942.P9585348030579453750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319298 (A276946 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332942.P9585348030579453750

/-! ## A332942.P14396394017811985386

`record[gcd(A090181(n), A319298(n+2))]`
-/

namespace A332942.P14396394017811985386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A090181 n) (A319298 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332942.P14396394017811985386

/-! ## A332942.P5969936308860620673

`record[gcd(1-A002262(n), A319298(n+1))]`
-/

namespace A332942.P5969936308860620673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - A002262 n) (A319298 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332942.P5969936308860620673

/-! ## A332942.P17685326158313689909

`record[gcd(A098825(n), A319298(n+1))]`
-/

namespace A332942.P17685326158313689909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A098825 n) (A319298 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332942.P17685326158313689909

/-!
# A332943: Number of entries in the third blocks of all set partitions of [n] when blocks are ordered by increasing lengths.

The programs for A332943, there is no canonical definition to state claims against.
-/

/-! ## A332943.P9463745505584105916

`A319298(∑[2+n]+4)`
-/

namespace A332943.P9463745505584105916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319298 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A332943.P9463745505584105916

/-! ## A332943.P1541314722461114900

`record[gcd(2-A002262(n), A319298(n+1))]`
-/

namespace A332943.P1541314722461114900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 - A002262 n) (A319298 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332943.P1541314722461114900

/-!
# A332944: Number of entries in the fourth blocks of all set partitions of [n] when blocks are ordered by increasing lengths.

The programs for A332944, there is no canonical definition to state claims against.
-/

/-! ## A332944.P16119088518527513075

`A319298(C(5+n, 2)-n)`
-/

namespace A332944.P16119088518527513075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319298 (Nat.choose (5 + n) 2 - n)

end

end A332944.P16119088518527513075

/-!
# A332945: Number of entries in the fifth blocks of all set partitions of [n] when blocks are ordered by increasing lengths.

The programs for A332945, there is no canonical definition to state claims against.
-/

/-! ## A332945.P6225158356086899559

`A319298(A167499(3+n))`
-/

namespace A332945.P6225158356086899559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319298 (A167499 (3 + n)).toNat

end

end A332945.P6225158356086899559

/-!
# A332946: Number of entries in the sixth blocks of all set partitions of [n] when blocks are ordered by increasing lengths.

The programs for A332946, there is no canonical definition to state claims against.
-/

/-! ## A332946.P6298360954576001501

`A319298(C(7+n, 2)-n)`
-/

namespace A332946.P6298360954576001501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319298 (Nat.choose (7 + n) 2 - n)

end

end A332946.P6298360954576001501

/-!
# A332947: Number of entries in the seventh blocks of all set partitions of [n] when blocks are ordered by increasing lengths.

The programs for A332947, there is no canonical definition to state claims against.
-/

/-! ## A332947.P2110853770339604333

`A319298(C(8+n, 2)-n)`
-/

namespace A332947.P2110853770339604333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319298 (Nat.choose (8 + n) 2 - n)

end

end A332947.P2110853770339604333

/-!
# A332948: Number of entries in the eighth blocks of all set partitions of [n] when blocks are ordered by increasing lengths.

The programs for A332948, there is no canonical definition to state claims against.
-/

/-! ## A332948.P13566004110849091051

`A319298(A167499(n+6)+3)`
-/

namespace A332948.P13566004110849091051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319298 (A167499 (n + 6) + 3).toNat

end

end A332948.P13566004110849091051

/-!
# A332949: Number of entries in the ninth blocks of all set partitions of [n] when blocks are ordered by increasing lengths.

The programs for A332949, there is no canonical definition to state claims against.
-/

/-! ## A332949.P15072472260107505541

`A319298(C(n+10, 2)-n)`
-/

namespace A332949.P15072472260107505541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319298 (Nat.choose (n + 10) 2 - n)

end

end A332949.P15072472260107505541

/-!
# A332950: Number of entries in the tenth blocks of all set partitions of [n] when blocks are ordered by increasing lengths.

The programs for A332950, there is no canonical definition to state claims against.
-/

/-! ## A332950.P5993778724724385961

`A319298(9+A000124(9+n))`
-/

namespace A332950.P5993778724724385961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319298 (9 + A000124 (9 + n)).toNat

end

end A332950.P5993778724724385961

/-!
# A332951: Numbers m such that A245486(k) = m for some k.

The programs for A332951, there is no canonical definition to state claims against.
-/

/-! ## A332951.P5189874865051787441

`eq[n, A233583(∏{p}[n, n/#]+1)]`
-/

namespace A332951.P5189874865051787441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f3 n), (n : ℚ) / (p : ℚ) + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A332951.P5189874865051787441

/-! ## A332951.P895455678450328374

`record[∏{p}[n+1, -#]*A225152(n)]`
-/

namespace A332951.P895455678450328374
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f2 n), (-(p : ℤ))) * A225152 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332951.P895455678450328374

/-! ## A332951.P14577637906455166995

`record[A331416(2*n+3)+(1+n)*∏{e}[n+1, -(1/#)]]`
-/

namespace A332951.P14577637906455166995
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331416 (2 * n + 3) : ℚ) + (1 + n : ℚ) * (∏ p ∈ Nat.primeFactors (f2 n), (-(1 / (Nat.factorization (f2 n) p : ℚ))))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332951.P14577637906455166995

/-! ## A332951.P16223705000068053732

`filter[A119605(n+2), A391844(#)]`
-/

namespace A332951.P16223705000068053732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119605 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A391844 (f1 j).toNat = 1) n)

end

end A332951.P16223705000068053732

/-! ## A332951.P10808084249092491409

`filter[A048741(n+1), A359820(#)]`
-/

namespace A332951.P10808084249092491409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048741 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359820 (f1 j).toNat = 1) n)

end

end A332951.P10808084249092491409

/-!
# A332952: Squarefree semiprimes which never occur in A245486.

The programs for A332952, there is no canonical definition to state claims against.
-/

/-! ## A332952.P10746342488098459971

`A100484(lt[A321906(3*(n+1)), A008578(n+1)])`
-/

namespace A332952.P10746342488098459971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321906 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A332952.P10746342488098459971

/-! ## A332952.P16907963547233288434

`A263981(A181781(n+1))`
-/

namespace A332952.P16907963547233288434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263981 (A181781 (n + 1)).toNat

end

end A332952.P16907963547233288434

/-!
# A332953: The number of regions formed inside an isosceles triangle by straight line segments mutually connecting all vertices and all points that divide the two equal length sides into n equal parts; the base of the triangle contains no points other than its vertices.

The programs for A332953, there is no canonical definition to state claims against.
-/

/-! ## A332953.P1637088615492484763

`A333027(n+1)+1-A333026(n+1)`
-/

namespace A332953.P1637088615492484763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333027 (n + 1) + (1 - A333026 (n + 1))

end

end A332953.P1637088615492484763

/-! ## A332953.P837092277298109799

`A333027(n+1)+A024000(A333026(n+1))`
-/

namespace A332953.P837092277298109799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333027 (n + 1) + A024000 (A333026 (n + 1)).toNat

end

end A332953.P837092277298109799

/-!
# A332954: Triangle read by rows: T(n,k) is the number of permutations sigma of [n] such that sigma(j)/(j+k) > sigma(j+1)/(j+k+1) for 1 <= j <= n-1.

The programs for A332954, there is no canonical definition to state claims against.
-/

/-! ## A332954.P704391621543172780

`A117707(A258709(n))`
-/

namespace A332954.P704391621543172780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A258709 n).toNat

end

end A332954.P704391621543172780

/-! ## A332954.P14772213766665983955

`A172263(A258709(n)+1)`
-/

namespace A332954.P14772213766665983955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172263 (A258709 n + 1).toNat

end

end A332954.P14772213766665983955

/-! ## A332954.P11972615499886068692

`A225644(A258709(comp[∑[n]]))`
-/

namespace A332954.P11972615499886068692
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225644 (A258709 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat

end

end A332954.P11972615499886068692

/-! ## A332954.P13934080644297075808

`A069926(A167015(n))`
-/

namespace A332954.P13934080644297075808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069926 (A167015 n).toNat

end

end A332954.P13934080644297075808

/-! ## A332954.P12304488826863473061

`A043556(A217654(n))`
-/

namespace A332954.P12304488826863473061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043556 (A217654 n).toNat

end

end A332954.P12304488826863473061

/-!
# A332956: Symmetrical Zumkeller numbers: numbers s whose divisors can be partitioned into two disjoint sets with equal sum and whose non-divisors less than s can also be partitioned in such a way.

The programs for A332956, there is no canonical definition to state claims against.
-/

/-! ## A332956.P10093385595304063620

`filter[A067016(n), A179527(#)]`
-/

namespace A332956.P10093385595304063620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067016 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179527 (f1 j).toNat = 1) n)

end

end A332956.P10093385595304063620

/-! ## A332956.P16278717953388061835

`filter[A014601(n+1), A179527(#)]`
-/

namespace A332956.P16278717953388061835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179527 (f1 j).toNat = 1) n)

end

end A332956.P16278717953388061835

/-! ## A332956.P12653722609081071185

`∩[A014601(n), A083207(n+1)]`
-/

namespace A332956.P12653722609081071185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083207 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332956.P12653722609081071185

/-! ## A332956.P6554493828816978383

`filter[A279336(2*n+1), A179527(#)]`
-/

namespace A332956.P6554493828816978383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279336 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179527 (f1 j).toNat = 1) n)

end

end A332956.P6554493828816978383

/-! ## A332956.P17394245408766762688

`filter[A349079(n+1), A179527(#)]`
-/

namespace A332956.P17394245408766762688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349079 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A179527 (f1 j).toNat = 1) n)

end

end A332956.P17394245408766762688

/-!
# A332958: Number of labeled forests with 2n nodes consisting of n-1 isolated nodes and a labeled tree with n+1 nodes.

The programs for A332958, the canonical program `A332958.P16869933014231524395` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332958 has offset 1).

The definition of A332958 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332958.P16869933014231524395

`C(2*(n+1), n)*(n+2)^n`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A332958

/-- `C(2*(n+1), n)*(n+2)^n` -/
def P16869933014231524395.Spec : Prop :=
  ∀ n, (P16869933014231524395.a n : ℤ) = A332958 (n + 1)

theorem P16869933014231524395.correct : P16869933014231524395.Spec := by
  intro n
  simp only [A332958, Nat.add_sub_cancel]

end A332958

/-! ## A332958.P5913705630268030363

`A001791(n+1)*A000272(n+2)`
-/

namespace A332958.P5913705630268030363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001791 (n + 1) * A000272 (n + 2)

end

end A332958.P5913705630268030363

namespace A332958

/-- `A001791(n+1)*A000272(n+2)` -/
def P5913705630268030363.Spec : Prop :=
  ∀ n, P5913705630268030363.a n = A332958 (n + 1)

end A332958

/-! ## A332958.P14946267865622660539

`A001791(n+1)*(n+2)^n`
-/

namespace A332958.P14946267865622660539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001791 (n + 1) * ((n + 2) ^ n : ℤ)

end

end A332958.P14946267865622660539

namespace A332958

/-- `A001791(n+1)*(n+2)^n` -/
def P14946267865622660539.Spec : Prop :=
  ∀ n, P14946267865622660539.a n = A332958 (n + 1)

end A332958

/-! ## A332958.P3454198833337870884

`(n+1)*A000108(n+1)*(n+2)^n`
-/

namespace A332958.P3454198833337870884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000108 (n + 1) * ((n + 2) ^ n : ℤ)

end

end A332958.P3454198833337870884

namespace A332958

/-- `(n+1)*A000108(n+1)*(n+2)^n` -/
def P3454198833337870884.Spec : Prop :=
  ∀ n, P3454198833337870884.a n = A332958 (n + 1)

end A332958

/-! ## A332958.P18044032163874995164

`A332959(∑[1+n])`
-/

namespace A332958.P18044032163874995164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332959 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A332958.P18044032163874995164

namespace A332958

/-- `A332959(∑[1+n])` -/
def P18044032163874995164.Spec : Prop :=
  ∀ n, P18044032163874995164.a n = A332958 (n + 1)

end A332958

/-!
# A332959: Triangle read by rows: T(n,k) is the number of labeled forests with n trees and 2n nodes and with the largest tree having exactly k nodes, (n >= 1, 2 <= k <= n+1).

The programs for A332959, there is no canonical definition to state claims against.
-/

/-! ## A332959.P12859058422848097729

`∩[A111271(n+1), A207524(n+2)]`
-/

namespace A332959.P12859058422848097729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111271 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207524 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332959.P12859058422848097729

/-! ## A332959.P9871617406915103409

`record[gcd(A033632(n+1), A284012(n+1))]`
-/

namespace A332959.P9871617406915103409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A033632 (n + 1)) (A284012 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332959.P9871617406915103409

/-!
# A332960: Number of labeled forests with n trees and 2n nodes and with the largest tree having exactly 3 nodes.

The programs for A332960, there is no canonical definition to state claims against.
-/

/-! ## A332960.P15327281474173180020

`record[char[∑[n+1]]*A332959(n+2)]`
-/

namespace A332960.P15327281474173180020
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) * A332959 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332960.P15327281474173180020

/-! ## A332960.P1468301120748074616

`lcm(n, A332959(A133263(n)))`
-/

namespace A332960.P1468301120748074616
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A332959 (A133263 n).toNat)

end

end A332960.P1468301120748074616

/-! ## A332960.P16492606681194217646

`and(A057428(n), A332959(A133263(n)))`
-/

namespace A332960.P16492606681194217646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 n) (A332959 (A133263 n).toNat)

end

end A332960.P16492606681194217646

/-! ## A332960.P11422038279436947612

`A332959(A133263(n))%A099996(3*n)`
-/

namespace A332960.P11422038279436947612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A332959 (A133263 n).toNat) (A099996 (3 * n))

end

end A332960.P11422038279436947612

/-!
# A332961: Triangle read by rows: T(n,k) is the number of labeled forests with n trees and 2n nodes and with the largest tree having at most k nodes, (n>=1, 2<=k<=n+1).

The programs for A332961, there is no canonical definition to state claims against.
-/

/-! ## A332961.P6703309053162101515

`A348066(∑[A099996(n)])`
-/

namespace A332961.P6703309053162101515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099996 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348066 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A332961.P6703309053162101515

/-! ## A332961.P8569169718354198264

`A328915(A144098(n+1)*A279570(n))`
-/

namespace A332961.P8569169718354198264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328915 (A144098 (n + 1) * A279570 n).toNat

end

end A332961.P8569169718354198264

/-!
# A332962: Sum of the areas of all Pythagorean triangles with perimeter A010814(n).

The programs for A332962, there is no canonical definition to state claims against.
-/

/-! ## A332962.P12380524898900939304

`A334788(∑[A090786(n)!])`
-/

namespace A332962.P12380524898900939304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A090786 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334788 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A332962.P12380524898900939304

/-!
# A332965: a(n) is the number of distinct values in the sequence s defined by s(1) = 0 and for any k > 0, s(k+1) = (s(k)^2+1) mod n.

The programs for A332965, there is no canonical definition to state claims against.
-/

/-! ## A332965.P4231435211044637557

`A328699(n+1)+A248218(n+1)`
-/

namespace A332965.P4231435211044637557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328699 (n + 1) + A248218 (n + 1)

end

end A332965.P4231435211044637557

/-! ## A332965.P14580885881316162303

`A214636(n+1)+A248218(n+1)-1`
-/

namespace A332965.P14580885881316162303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214636 (n + 1) + (A248218 (n + 1) - 1)

end

end A332965.P14580885881316162303

/-! ## A332965.P2577459195087251415

`A214636(n+1)+A000401(A248218(n+1))`
-/

namespace A332965.P2577459195087251415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214636 (n + 1) + A000401 (A248218 (n + 1)).toNat

end

end A332965.P2577459195087251415

/-! ## A332965.P276728384047111075

`A008554(A248218(n+1)+A214636(n+1))`
-/

namespace A332965.P276728384047111075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008554 (A248218 (n + 1) + A214636 (n + 1)).toNat

end

end A332965.P276728384047111075

/-! ## A332965.P3062317501432735549

`A023443(A248218(n+1)+A214636(n+1))`
-/

namespace A332965.P3062317501432735549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A248218 (n + 1) + A214636 (n + 1)).toNat

end

end A332965.P3062317501432735549

/-! ## A332965.P16109703360262114561

`A136602(A248218(n+1)+A214636(n+1))`
-/

namespace A332965.P16109703360262114561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136602 (A248218 (n + 1) + A214636 (n + 1)).toNat

end

end A332965.P16109703360262114561

/-! ## A332965.P1958692606480506535

`A248218(n+1)+A001222(2^A214636(n+1)/2)`
-/

namespace A332965.P1958692606480506535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248218 (n + 1) + A001222 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A214636 (n + 1) : ℤ) / 2)).toNat

end

end A332965.P1958692606480506535

/-! ## A332965.P8617564695257099575

`A248218(n+1)+val(A000010(2^A214636(n+1)), 2)`
-/

namespace A332965.P8617564695257099575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248218 (n + 1) + (SequenceMachineLib.valuation (A000010 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A214636 (n + 1) : ℤ))).toNat).toNat 2 : ℤ)

end

end A332965.P8617564695257099575

/-! ## A332965.P8952147261089824806

`A248218(n+1)+A001222(2^A214636(n+1))+or(n, -1)`
-/

namespace A332965.P8952147261089824806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248218 (n + 1) + (A001222 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A214636 (n + 1) : ℤ))).toNat + Int.lor (n : ℤ) (-1))

end

end A332965.P8952147261089824806

/-!
# A332967: Sum of all integers m satisfying Omega(m) = n and pi(p) <= n for all prime factors p of m.

The programs for A332967, there is no canonical definition to state claims against.
-/

/-! ## A332967.P7192601984012369595

`A343751(C(n+n+1, 2)+n)`
-/

namespace A332967.P7192601984012369595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343751 (Nat.choose (n + n + 1) 2 + n)

end

end A332967.P7192601984012369595

/-! ## A332967.P6296609890590478913

`A343751(∑[4*n])`
-/

namespace A332967.P6296609890590478913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343751 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A332967.P6296609890590478913

/-!
# A332968: Lesser of twin primes p, p+2 such that prime(p) and prime(p+2) are also twin primes.

The programs for A332968, the canonical program `A332968.P7429831027390676128` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332968 has offset 1).

The definition of A332968 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 586 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A332968.P7429831027390676128

`∩[A087382(n+3)-2, A087382(n+3)]`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A332968

/-- `∩[A087382(n+3)-2, A087382(n+3)]` -/
def P7429831027390676128.Spec : Prop :=
  ∀ n, (P7429831027390676128.a n : ℤ) = A332968 (n + 1)

theorem P7429831027390676128.correct : P7429831027390676128.Spec := by
  intro n
  simp only [A332968, Nat.add_sub_cancel]

end A332968

/-! ## A332968.P3361666100894311113

`∩[A084360(A087373(n+1)), A087382(n+3)]`
-/

namespace A332968.P3361666100894311113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084360 (A087373 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087382 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332968.P3361666100894311113

namespace A332968

/-- `∩[A084360(A087373(n+1)), A087382(n+3)]` -/
def P3361666100894311113.Spec : Prop :=
  ∀ n, (P3361666100894311113.a n : ℤ) = A332968 (n + 1)

end A332968

/-!
# A332970: Colombian palindromes.

The programs for A332970, there is no canonical definition to state claims against.
-/

/-! ## A332970.P7508081167212772372

`∩[A002113(n+1), A003052(n+1)]`
-/

namespace A332970.P7508081167212772372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003052 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332970.P7508081167212772372

/-! ## A332970.P3834561351579379371

`eq[A056965(n), A230093(n)]`
-/

namespace A332970.P3834561351579379371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056965 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230093 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A332970.P3834561351579379371

/-! ## A332970.P2986032811843038719

`eq[A230093(n), A256756(n)]`
-/

namespace A332970.P2986032811843038719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230093 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256756 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A332970.P2986032811843038719

/-! ## A332970.P18228445876009797668

`eq[A230093(n), A338827(n)]`
-/

namespace A332970.P18228445876009797668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230093 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338827 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A332970.P18228445876009797668

/-! ## A332970.P18335096372435396030

`eq[sin(A230093(n)), A248327(n)]`
-/

namespace A332970.P18335096372435396030
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sin (A230093 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248327 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n

end

end A332970.P18335096372435396030

/-!
# A332971: Infinitary phibonacci numbers: solutions k of the equation iphi(k) = iphi(k-1) + iphi(k-2) where iphi(k) is an infinitary analog of Euler's phi function (A091732).

The programs for A332971, there is no canonical definition to state claims against.
-/

/-! ## A332971.P18051982003989223854

`A167703(Δ[n!]+1)+1`
-/

namespace A332971.P18051982003989223854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167703 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1).toNat + 1

end

end A332971.P18051982003989223854

/-!
# A332972: Solutions k of the equation cototient(k) = cototient(k-1) + cototient(k-2) where cototient(k) is A051953.

The programs for A332972, there is no canonical definition to state claims against.
-/

/-! ## A332972.P7436459217580754610

`A075290(n+1)%A287529(A074520(n))`
-/

namespace A332972.P7436459217580754610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075290 (n + 1)) (A287529 (A074520 n).toNat)

end

end A332972.P7436459217580754610

/-!
# A332977: Triangle T(n,k) read by rows in which n-th row lists in increasing order all integers m satisfying Omega(m) + pi(gpf(m)) - [m<>1] = n; n>=0, 1<=k<=A011782(n).

The programs for A332977, there is no canonical definition to state claims against.
-/

/-! ## A332977.P16865442338661952248

`fo[A332990(n+1)-1]+1`
-/

namespace A332977.P16865442338661952248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332990 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A332977.P16865442338661952248

/-!
# A332978: The number of regions formed inside a triangle with leg lengths equal to the Pythagorean triples by straight line segments mutually connecting all vertices and all points that divide the sides into unit length parts.

The programs for A332978, there is no canonical definition to state claims against.
-/

/-! ## A332978.P146205053243919542

`A333137(n+1)+1-A333136(n+1)`
-/

namespace A332978.P146205053243919542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333137 (n + 1) + (1 - A333136 (n + 1))

end

end A332978.P146205053243919542

/-!
# A332979: Largest integer m satisfying Omega(m) + pi(gpf(m)) - [m<>1] = n.

The programs for A332979, there is no canonical definition to state claims against.
-/

/-! ## A332979.P14859952658350380873

`A332977(2^n-1)`
-/

namespace A332979.P14859952658350380873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332977 (2 ^ n - 1)

end

end A332979.P14859952658350380873

/-! ## A332979.P11935007939182450217

`record[A332977(A243071(n+1))]`
-/

namespace A332979.P11935007939182450217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332977 (A243071 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332979.P11935007939182450217

/-! ## A332979.P6104535769884668834

`record[A332977(A252756(n+1))]`
-/

namespace A332979.P6104535769884668834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332977 (A252756 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332979.P6104535769884668834

/-! ## A332979.P4611789690030205029

`record[A332977(A269386(n+1))]`
-/

namespace A332979.P4611789690030205029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332977 (A269386 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A332979.P4611789690030205029

/-! ## A332979.P5904869107605603957

`A005940(A356626(n))`
-/

namespace A332979.P5904869107605603957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (A356626 n).toNat

end

end A332979.P5904869107605603957

/-!
# A332981: Smallest semiprime m = p*q such that the sum s = p + q can be expressed as an unordered sum of two primes in exactly n ways.

The programs for A332981, there is no canonical definition to state claims against.
-/

/-! ## A332981.P13283472955974777262

`A240692(A038431(n))`
-/

namespace A332981.P13283472955974777262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240692 (A038431 n).toNat

end

end A332981.P13283472955974777262

/-!
# A332983: Number of length-n binary words closed by an unbordered word.

The programs for A332983, there is no canonical definition to state claims against.
-/

/-! ## A332983.P17263537100026629630

`Δ[2*(A165920(n+1)+A000045(A062399(n)))]`
-/

namespace A332983.P17263537100026629630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A165920 (n + 1) + A000045 (A062399 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332983.P17263537100026629630

/-! ## A332983.P13142305035173824925

`Δ[2*(A165920(n+1)+A000045(A120126(n)))]`
-/

namespace A332983.P13142305035173824925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A165920 (n + 1) + A000045 (A120126 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332983.P13142305035173824925

/-! ## A332983.P14845908247853090104

`Δ[A000267(A191317(n)²)]`
-/

namespace A332983.P14845908247853090104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A191317 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332983.P14845908247853090104

/-! ## A332983.P4536624536404352996

`Δ[A001650(A191317(n)²)]`
-/

namespace A332983.P4536624536404352996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001650 (A191317 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332983.P4536624536404352996

/-! ## A332983.P1637013468547344525

`Δ[A004741(A191317(n)²)]`
-/

namespace A332983.P1637013468547344525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004741 (A191317 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332983.P1637013468547344525

/-!
# A332984: Triangular numbers also sum of two nonzero pentagonal numbers.

The programs for A332984, there is no canonical definition to state claims against.
-/

/-! ## A332984.P6199287024689983589

`C(1+A332985(n+1), 2)`
-/

namespace A332984.P6199287024689983589
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A332985 (n + 1)).toNat 2

end

end A332984.P6199287024689983589

/-! ## A332984.P9952447320529477940

`A000217(A332985(1+n))`
-/

namespace A332984.P9952447320529477940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A332985 (1 + n)).toNat

end

end A332984.P9952447320529477940

/-! ## A332984.P12063102981420845277

`A161680(A332985(1+n)+1)`
-/

namespace A332984.P12063102981420845277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A332985 (1 + n) + 1).toNat

end

end A332984.P12063102981420845277

/-! ## A332984.P11320503514823245831

`A000124(A332985(n+1))-1`
-/

namespace A332984.P11320503514823245831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A332985 (n + 1)).toNat - 1

end

end A332984.P11320503514823245831

/-! ## A332984.P15269842567048000017

`A253145(A332985(n+1)-1)`
-/

namespace A332984.P15269842567048000017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 (A332985 (n + 1) - 1).toNat

end

end A332984.P15269842567048000017

/-! ## A332984.P15427082722726567044

`∑{d}[A332985(n+1), A007438(#)]`
-/

namespace A332984.P15427082722726567044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332985 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007438 d

end

end A332984.P15427082722726567044

/-! ## A332984.P6570669951921388562

`A000096(A332985(n+1)-1)+1`
-/

namespace A332984.P6570669951921388562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 (A332985 (n + 1) - 1).toNat + 1

end

end A332984.P6570669951921388562

/-! ## A332984.P252466823351115637

`∩[A332987(n+1), A000217(n)]`
-/

namespace A332984.P252466823351115637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332984.P252466823351115637

/-! ## A332984.P12354716057598162511

`∩[A332987(n+1), A253145(n)]`
-/

namespace A332984.P12354716057598162511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332984.P12354716057598162511

/-! ## A332984.P9279260959816894705

`∩[A332987(n+1), A350295(n+3)]`
-/

namespace A332984.P9279260959816894705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350295 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A332984.P9279260959816894705

/-!
# A332985: Index of triangular numbers that are sum of two pentagonal numbers (A332984).

The programs for A332985, there is no canonical definition to state claims against.
-/

/-! ## A332985.P13691655414187544348

`row(A332984(1+n))`
-/

namespace A332985.P13691655414187544348
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A332984 (1 + n)).toNat

end

end A332985.P13691655414187544348

/-! ## A332985.P14150980075187959315

`col(4*A332984(n+1))`
-/

namespace A332985.P14150980075187959315
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (4 * A332984 (n + 1)).toNat

end

end A332985.P14150980075187959315

/-! ## A332985.P14993854564289048074

`A332986(n)+a(n-1)` with `a(0)=3`
-/

namespace A332985.P14993854564289048074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A332986 n + a (n - 1)

end

end A332985.P14993854564289048074

/-! ## A332985.P17035021479308705928

`∑[A332986(n+1)]+3-A332986(n+1)`
-/

namespace A332985.P17035021479308705928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332986 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (3 - A332986 (n + 1))

end

end A332985.P17035021479308705928

/-! ## A332985.P8061316515049079777

`A080098(A332984(n+1))`
-/

namespace A332985.P8061316515049079777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080098 (A332984 (n + 1)).toNat

end

end A332985.P8061316515049079777

/-! ## A332985.P2196092310166519898

`A294317(A332984(n+1)-2)`
-/

namespace A332985.P2196092310166519898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294317 (A332984 (n + 1) - 2).toNat

end

end A332985.P2196092310166519898

/-!
# A332986: Successive differences of index of triangular numbers sum of two pentagonal numbers.

The programs for A332986, there is no canonical definition to state claims against.
-/

/-! ## A332986.P16793270454674167981

`Δ[A332985(1+n)]`
-/

namespace A332986.P16793270454674167981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332985 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332986.P16793270454674167981

/-! ## A332986.P9163342928369636526

`Δ[row(A332984(n+1))]`
-/

namespace A332986.P9163342928369636526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A332984 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A332986.P9163342928369636526

/-! ## A332986.P13632906196935369741

`Δ[floor(sqrt(2*A332984(1+n)))]`
-/

namespace A332986.P13632906196935369741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (2 * A332984 (1 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332986.P13632906196935369741

/-! ## A332986.P544286622192171077

`Δ[record[A332985(A126759(n))]]`
-/

namespace A332986.P544286622192171077
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332985 (A126759 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332986.P544286622192171077

/-! ## A332986.P12423017117071636964

`Δ[record[A332985(A152271(n))]]`
-/

namespace A332986.P12423017117071636964
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332985 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332986.P12423017117071636964

/-! ## A332986.P16548736259343164790

`Δ[record[A332985(A344180(n))]]`
-/

namespace A332986.P16548736259343164790
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332985 (A344180 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A332986.P16548736259343164790

/-! ## A332986.P16331196994081602251

`A332985(n+2)-A332985(n+1)`
-/

namespace A332986.P16331196994081602251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332985 (n + 2) - A332985 (n + 1)

end

end A332986.P16331196994081602251

/-!
# A332987: Sums of two nonzero pentagonal numbers.

The programs for A332987, there is no canonical definition to state claims against.
-/

/-! ## A332987.P10868662810791482097

`eq[2, lcm(A100878(n), A339047(n+1))]`
-/

namespace A332987.P10868662810791482097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A100878 n) (A339047 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A332987.P10868662810791482097

/-! ## A332987.P4788273495182574000

`eq[A020639(A117463(n)), A100878(n)]`
-/

namespace A332987.P4788273495182574000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A117463 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100878 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A332987.P4788273495182574000

/-! ## A332987.P9791794314642928382

`eq[A053238(A204849(n)), A100878(n)]`
-/

namespace A332987.P9791794314642928382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053238 (A204849 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100878 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A332987.P9791794314642928382

/-! ## A332987.P6162486040030562628

`eq[A040000(A245556(n)), A100878(n)]`
-/

namespace A332987.P6162486040030562628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (A245556 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100878 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A332987.P6162486040030562628

/-! ## A332987.P4279297214662231721

`eq[A046523(A006562(n+1)), A100878(n)]`
-/

namespace A332987.P4279297214662231721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046523 (A006562 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100878 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A332987.P4279297214662231721

/-!
# A332988: Sums of two distinct nonzero pentagonal numbers.

The programs for A332988, there is no canonical definition to state claims against.
-/

/-! ## A332988.P7805298352928389244

`∪[A064826(n+1), A333011(n+1)]`
-/

namespace A332988.P7805298352928389244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333011 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A332988.P7805298352928389244

/-! ## A332988.P4409559532771714829

`∪[A333011(n+1), A333012(n+1)]`
-/

namespace A332988.P4409559532771714829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333012 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A332988.P4409559532771714829

/-! ## A332988.P10853742221109513476

`min(A332989(n+1), A333011(n+1))`
-/

namespace A332988.P10853742221109513476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A332989 (n + 1)) (A333011 (n + 1))

end

end A332988.P10853742221109513476

/-! ## A332988.P1781598041269531951

`A333011(n+1)%A002764(n)`
-/

namespace A332988.P1781598041269531951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A333011 (n + 1)) (A002764 n)

end

end A332988.P1781598041269531951

/-! ## A332988.P5690505911663156837

`and(A333011(n+1), A359085(n+1))`
-/

namespace A332988.P5690505911663156837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A333011 (n + 1)) (A359085 (n + 1))

end

end A332988.P5690505911663156837

/-!
# A332990: Inverse of permutation in A332977.

The programs for A332990, there is no canonical definition to state claims against.
-/

/-! ## A332990.P13094456237425086380

`fo[A332977(n)-1]+1`
-/

namespace A332990.P13094456237425086380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332977 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A332990.P13094456237425086380

/-! ## A332990.P6140304369108059596

`A322826(n+1)+A297112(A332462(n+1))`
-/

namespace A332990.P6140304369108059596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322826 (n + 1) + A297112 (A332462 (n + 1)).toNat

end

end A332990.P6140304369108059596

/-! ## A332990.P8823063640628347249

`A269856(n+1)+A112347(A322584(A091696(n+1)))`
-/

namespace A332990.P8823063640628347249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269856 (n + 1) + A112347 (A322584 (A091696 (n + 1)).toNat).toNat

end

end A332990.P8823063640628347249

/-! ## A332990.P6113926560621891163

`A269856(n+1)+A000265(2^n)`
-/

namespace A332990.P6113926560621891163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269856 (n + 1) + A000265 (2 ^ n)

end

end A332990.P6113926560621891163

/-! ## A332990.P11703177603409132975

`A269856(n+1)%A049522(n+1)+1`
-/

namespace A332990.P11703177603409132975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A269856 (n + 1)) (A049522 (n + 1)) + 1

end

end A332990.P11703177603409132975

/-!
# A332992: Maximum outdegree in the graph formed by a subset of numbers in range 1 .. n with edge relation k -> k - k/p, where p can be any of the prime factors of k.

The programs for A332992, there is no canonical definition to state claims against.
-/

/-! ## A332992.P5719371934238564869

`A001221(A014684(n+1)*A180956(n))`
-/

namespace A332992.P5719371934238564869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A014684 (n + 1) * A180956 n).toNat

end

end A332992.P5719371934238564869

/-! ## A332992.P7064574316132805179

`and(A332999(n+1), A354480(n))`
-/

namespace A332992.P7064574316132805179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A332999 (n + 1)) (A354480 n)

end

end A332992.P7064574316132805179

/-!
# A332993: a(1) = 1, for n > 1, a(n) = n + a(A032742(n)).

The programs for A332993, the canonical program `A332993.P13593024363960652636` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332993 has offset 1).

The definition of A332993 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332993.P14641101276646183510

`n+1+A006022(n+1)`
-/

namespace A332993.P14641101276646183510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A006022 (n + 1)

end

end A332993.P14641101276646183510

namespace A332993

/-- `n+1+A006022(n+1)` -/
def P14641101276646183510.Spec : Prop :=
  ∀ n, P14641101276646183510.a n = A332993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14641101276646183510.correct : P14641101276646183510.Spec := by
  sequence_tactic Tactics.unfold_references [A332993] [A332993.P14641101276646183510.a, A332993.P13593024363960652636.a] [A006022, A006022.P15911627669117851696.a, A032742, A032742.P14489579072839730134.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a] {features := []}

end A332993

/-! ## A332993.P13593024363960652636

`n+1+a(A032742(n+1)-1)` with `a(0)=1`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A332993

/-- `n+1+a(A032742(n+1)-1)` -/
def P13593024363960652636.Spec : Prop :=
  ∀ n, (P13593024363960652636.a n : ℤ) = A332993 (n + 1)

theorem P13593024363960652636.correct : P13593024363960652636.Spec := by
  intro n
  simp only [A332993, Nat.add_sub_cancel]

end A332993

/-! ## A332993.P17187964487302899614

`A332994(n+1)+A333791(n+1)`
-/

namespace A332993.P17187964487302899614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332994 (n + 1) + A333791 (n + 1)

end

end A332993.P17187964487302899614

namespace A332993

/-- `A332994(n+1)+A333791(n+1)` -/
def P17187964487302899614.Spec : Prop :=
  ∀ n, P17187964487302899614.a n = A332993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17187964487302899614.correct : P17187964487302899614.Spec := by
  sequence_tactic Tactics.unfold_references [A332993] [A332993.P17187964487302899614.a, A332993.P13593024363960652636.a] [A032742, A032742.P14489579072839730134.a, A332994, A332994.P8797339182167292350.a, A333791, A333791.P17141986285495569553.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A052126, A052126.P1944428405920482243.a, A006530, A006530.P7497384957521200611.a] {features := []}

end A332993

/-! ## A332993.P18009614323328632977

`A000203(n+1)-A333783(n+1)`
-/

namespace A332993.P18009614323328632977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A333783 (n + 1)

end

end A332993.P18009614323328632977

namespace A332993

/-- `A000203(n+1)-A333783(n+1)` -/
def P18009614323328632977.Spec : Prop :=
  ∀ n, P18009614323328632977.a n = A332993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18009614323328632977.correct : P18009614323328632977.Spec := by
  sequence_tactic Tactics.unfold_references [A332993] [A332993.P18009614323328632977.a, A332993.P13593024363960652636.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A032742, A032742.P14489579072839730134.a, A333783, A333783.P9869141103438301298.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a] {features := []}

end A332993

/-! ## A332993.P11112694452036617822

`a(A089196(n))+1+n` with `a(0)=1`
-/

namespace A332993.P11112694452036617822
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (A089196 n).toNat + 1 + n

end

end A332993.P11112694452036617822

namespace A332993

/-- `a(A089196(n))+1+n` -/
def P11112694452036617822.Spec : Prop :=
  ∀ n, (P11112694452036617822.a n : ℤ) = A332993 (n + 1)

end A332993

/-! ## A332993.P17426517696094001519

`a(n-A060681(n+1))+n+1` with `a(0)=1`
-/

namespace A332993.P17426517696094001519
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ((n : ℤ) - A060681 (n + 1)).toNat + n + 1

end

end A332993.P17426517696094001519

namespace A332993

/-- `a(n-A060681(n+1))+n+1` -/
def P17426517696094001519.Spec : Prop :=
  ∀ n, (P17426517696094001519.a n : ℤ) = A332993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17426517696094001519.correct : P17426517696094001519.Spec := by
  sequence_tactic Tactics.unfold_references [A332993] [A332993.P17426517696094001519.a, A332993.P13593024363960652636.a] [A032742, A032742.P14489579072839730134.a, A060681, A060681.P11747361826650309872.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a] {features := []}

end A332993

/-! ## A332993.P9493134343120938543

`A348977(n+1)*A348978(n+1)`
-/

namespace A332993.P9493134343120938543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348977 (n + 1) * A348978 (n + 1)

end

end A332993.P9493134343120938543

namespace A332993

/-- `A348977(n+1)*A348978(n+1)` -/
def P9493134343120938543.Spec : Prop :=
  ∀ n, P9493134343120938543.a n = A332993 (n + 1)

end A332993

/-! ## A332993.P6895131321046119815

`2*A065475(n+1)-A065475(A192330(n+1))`
-/

namespace A332993.P6895131321046119815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A065475 (n + 1) - A065475 (A192330 (n + 1)).toNat

end

end A332993.P6895131321046119815

namespace A332993

/-- `2*A065475(n+1)-A065475(A192330(n+1))` -/
def P6895131321046119815.Spec : Prop :=
  ∀ n, P6895131321046119815.a n = A332993 (n + 1)

end A332993

/-! ## A332993.P2016212578257481469

`A000203(n+1)+A333791(n+1)-A333784(n+1)`
-/

namespace A332993.P2016212578257481469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A333791 (n + 1) - A333784 (n + 1))

end

end A332993.P2016212578257481469

namespace A332993

/-- `A000203(n+1)+A333791(n+1)-A333784(n+1)` -/
def P2016212578257481469.Spec : Prop :=
  ∀ n, P2016212578257481469.a n = A332993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2016212578257481469.correct : P2016212578257481469.Spec := by
  sequence_tactic Tactics.unfold_references [A332993] [A332993.P2016212578257481469.a, A332993.P13593024363960652636.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A032742, A032742.P14489579072839730134.a, A333784, A333784.P5112711257938794451.a, A333791, A333791.P17141986285495569553.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A332994, A332994.P8797339182167292350.a, A052126, A052126.P1944428405920482243.a, A006530, A006530.P7497384957521200611.a] {features := []}

end A332993

/-! ## A332993.P3904883850786346423

`A332994(n+1)+A333784(n+1)-A333783(n+1)`
-/

namespace A332993.P3904883850786346423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332994 (n + 1) + (A333784 (n + 1) - A333783 (n + 1))

end

end A332993.P3904883850786346423

namespace A332993

/-- `A332994(n+1)+A333784(n+1)-A333783(n+1)` -/
def P3904883850786346423.Spec : Prop :=
  ∀ n, P3904883850786346423.a n = A332993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3904883850786346423.correct : P3904883850786346423.Spec := by
  sequence_tactic Tactics.unfold_references [A332993] [A332993.P3904883850786346423.a, A332993.P13593024363960652636.a] [A032742, A032742.P14489579072839730134.a, A332994, A332994.P8797339182167292350.a, A333783, A333783.P9869141103438301298.a, A333784, A333784.P5112711257938794451.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A052126, A052126.P1944428405920482243.a, A006530, A006530.P7497384957521200611.a] {features := []}

end A332993

/-! ## A332993.P10851665964026818833

`A348977(n+1)*A348979(n+1)-A333783(n+1)`
-/

namespace A332993.P10851665964026818833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348977 (n + 1) * A348979 (n + 1) - A333783 (n + 1)

end

end A332993.P10851665964026818833

namespace A332993

/-- `A348977(n+1)*A348979(n+1)-A333783(n+1)` -/
def P10851665964026818833.Spec : Prop :=
  ∀ n, P10851665964026818833.a n = A332993 (n + 1)

end A332993

/-! ## A332993.P13948804672869250803

`A000203(n+1)*A348978(n+1)/A348979(n+1)`
-/

namespace A332993.P13948804672869250803
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) * A348978 (n + 1) : ℚ) / (A348979 (n + 1) : ℚ)

end

end A332993.P13948804672869250803

namespace A332993

/-- `A000203(n+1)*A348978(n+1)/A348979(n+1)` -/
def P13948804672869250803.Spec : Prop :=
  ∀ n, P13948804672869250803.a n = (A332993 (n + 1) : ℚ)

end A332993

/-! ## A332993.P9496446222917849905

`A333791(2*(n+1))+A322382(2*(n+1))`
-/

namespace A332993.P9496446222917849905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333791 (2 * (n + 1)) + A322382 (2 * (n + 1))

end

end A332993.P9496446222917849905

namespace A332993

/-- `A333791(2*(n+1))+A322382(2*(n+1))` -/
def P9496446222917849905.Spec : Prop :=
  ∀ n, P9496446222917849905.a n = A332993 (n + 1)

end A332993

/-! ## A332993.P15214745740115391004

`A322382(2*(n+1))+A333784(2*(n+1))-A333783(2*(n+1))`
-/

namespace A332993.P15214745740115391004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322382 (2 * (n + 1)) + (A333784 (2 * (n + 1)) - A333783 (2 * (n + 1)))

end

end A332993.P15214745740115391004

namespace A332993

/-- `A322382(2*(n+1))+A333784(2*(n+1))-A333783(2*(n+1))` -/
def P15214745740115391004.Spec : Prop :=
  ∀ n, P15214745740115391004.a n = A332993 (n + 1)

end A332993

/-! ## A332993.P16106341551597941537

`A006022(2*(n+1))`
-/

namespace A332993.P16106341551597941537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006022 (2 * (n + 1))

end

end A332993.P16106341551597941537

namespace A332993

/-- `A006022(2*(n+1))` -/
def P16106341551597941537.Spec : Prop :=
  ∀ n, P16106341551597941537.a n = A332993 (n + 1)

end A332993

/-! ## A332993.P16340948236649679528

`A001065(2*(n+1))-A333783(2*(n+1))`
-/

namespace A332993.P16340948236649679528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (2 * (n + 1)) - A333783 (2 * (n + 1))

end

end A332993.P16340948236649679528

namespace A332993

/-- `A001065(2*(n+1))-A333783(2*(n+1))` -/
def P16340948236649679528.Spec : Prop :=
  ∀ n, P16340948236649679528.a n = A332993 (n + 1)

end A332993

/-! ## A332993.P17804740573638837697

`A165998(2*n)+2-A192330(2*(n+1))`
-/

namespace A332993.P17804740573638837697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165998 (2 * n) + (2 - A192330 (2 * (n + 1)))

end

end A332993.P17804740573638837697

namespace A332993

/-- `A165998(2*n)+2-A192330(2*(n+1))` -/
def P17804740573638837697.Spec : Prop :=
  ∀ n, P17804740573638837697.a n = A332993 (n + 1)

end A332993

/-! ## A332993.P6807132886995666043

`A257143(2*n+1)+2-A192330(2*(n+1))`
-/

namespace A332993.P6807132886995666043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257143 (2 * n + 1) + (2 - A192330 (2 * (n + 1)))

end

end A332993.P6807132886995666043

namespace A332993

/-- `A257143(2*n+1)+2-A192330(2*(n+1))` -/
def P6807132886995666043.Spec : Prop :=
  ∀ n, P6807132886995666043.a n = A332993 (n + 1)

end A332993

/-! ## A332993.P1587280783103963738

`A001065(2*(n+1))+A333791(2*(n+1))-A333784(2*(n+1))`
-/

namespace A332993.P1587280783103963738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (2 * (n + 1)) + (A333791 (2 * (n + 1)) - A333784 (2 * (n + 1)))

end

end A332993.P1587280783103963738

namespace A332993

/-- `A001065(2*(n+1))+A333791(2*(n+1))-A333784(2*(n+1))` -/
def P1587280783103963738.Spec : Prop :=
  ∀ n, P1587280783103963738.a n = A332993 (n + 1)

end A332993

/-!
# A332994: a(1) = 1, for n > 1, a(n) = n + a(A052126(n)).

The programs for A332994, the canonical program `A332994.P8797339182167292350` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A332994 has offset 1).

The definition of A332994 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A332994.P6613423931935554994

`n+1+A322382(n+1)`
-/

namespace A332994.P6613423931935554994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A322382 (n + 1)

end

end A332994.P6613423931935554994

namespace A332994

/-- `n+1+A322382(n+1)` -/
def P6613423931935554994.Spec : Prop :=
  ∀ n, P6613423931935554994.a n = A332994 (n + 1)

end A332994

/-! ## A332994.P8797339182167292350

`n+1+a(A052126(n+1)-1)` with `a(0)=1`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A332994

/-- `n+1+a(A052126(n+1)-1)` -/
def P8797339182167292350.Spec : Prop :=
  ∀ n, (P8797339182167292350.a n : ℤ) = A332994 (n + 1)

theorem P8797339182167292350.correct : P8797339182167292350.Spec := by
  intro n
  simp only [A332994, Nat.add_sub_cancel]

end A332994

/-! ## A332994.P6938153190923774741

`A000203(n+1)-A333784(n+1)`
-/

namespace A332994.P6938153190923774741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A333784 (n + 1)

end

end A332994.P6938153190923774741

namespace A332994

/-- `A000203(n+1)-A333784(n+1)` -/
def P6938153190923774741.Spec : Prop :=
  ∀ n, P6938153190923774741.a n = A332994 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6938153190923774741.correct : P6938153190923774741.Spec := by
  sequence_tactic Tactics.unfold_references [A332994] [A332994.P6938153190923774741.a, A332994.P8797339182167292350.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A052126, A052126.P1944428405920482243.a, A333784, A333784.P5112711257938794451.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a] {features := []}

end A332994

/-! ## A332994.P2179749130580228593

`A332993(n+1)-A333791(n+1)`
-/

namespace A332994.P2179749130580228593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332993 (n + 1) - A333791 (n + 1)

end

end A332994.P2179749130580228593

namespace A332994

/-- `A332993(n+1)-A333791(n+1)` -/
def P2179749130580228593.Spec : Prop :=
  ∀ n, P2179749130580228593.a n = A332994 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2179749130580228593.correct : P2179749130580228593.Spec := by
  sequence_tactic Tactics.unfold_references [A332994] [A332994.P2179749130580228593.a, A332994.P8797339182167292350.a] [A052126, A052126.P1944428405920482243.a, A332993, A332993.P13593024363960652636.a, A333791, A333791.P17141986285495569553.a, A006530, A006530.P7497384957521200611.a, A032742, A032742.P14489579072839730134.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a] {features := []}

end A332994

/-! ## A332994.P7911142641856901796

`1+A322382(n+1)+n`
-/

namespace A332994.P7911142641856901796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A322382 (n + 1) + (n : ℤ)

end

end A332994.P7911142641856901796

namespace A332994

/-- `1+A322382(n+1)+n` -/
def P7911142641856901796.Spec : Prop :=
  ∀ n, P7911142641856901796.a n = A332994 (n + 1)

end A332994

/-! ## A332994.P13991948211008717247

`∑{d}[1+n, #]-A333784(n+1)`
-/

namespace A332994.P13991948211008717247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A333784 (n + 1)

end

end A332994.P13991948211008717247

namespace A332994

/-- `∑{d}[1+n, #]-A333784(n+1)` -/
def P13991948211008717247.Spec : Prop :=
  ∀ n, P13991948211008717247.a n = A332994 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13991948211008717247.correct : P13991948211008717247.Spec := by
  sequence_tactic Tactics.unfold_references [A332994] [A332994.P13991948211008717247.f1, A332994.P13991948211008717247.a, A332994.P8797339182167292350.a] [A052126, A052126.P1944428405920482243.a, A333784, A333784.P5112711257938794451.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a] {features := []}

end A332994

/-! ## A332994.P10692135427590532380

`a(n-A171462(n+1))+1+n` with `a(0)=1`
-/

namespace A332994.P10692135427590532380
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ((n : ℤ) - A171462 (n + 1)).toNat + 1 + n

end

end A332994.P10692135427590532380

namespace A332994

/-- `a(n-A171462(n+1))+1+n` -/
def P10692135427590532380.Spec : Prop :=
  ∀ n, (P10692135427590532380.a n : ℤ) = A332994 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P10692135427590532380.correct : P10692135427590532380.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A332994] [A332994.P10692135427590532380.a, A332994.P8797339182167292350.a] [A052126, A052126.P1944428405920482243.a, A171462, A171462.P186066025836437895.a, A006530, A006530.P7497384957521200611.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A332994

/-! ## A332994.P9668188232451333572

`a(floor(n/A006530(n+1)))+n+1` with `a(0)=1`
-/

namespace A332994.P9668188232451333572
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ⌊(n : ℚ) / (A006530 (n + 1) : ℚ)⌋.toNat + (n + 1)

end

end A332994.P9668188232451333572

namespace A332994

/-- `a(floor(n/A006530(n+1)))+n+1` -/
def P9668188232451333572.Spec : Prop :=
  ∀ n, (P9668188232451333572.a n : ℤ) = A332994 (n + 1)

end A332994

/-! ## A332994.P16136979507235353893

`A339423(n+1)+A065475(n+1)`
-/

namespace A332994.P16136979507235353893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339423 (n + 1) + A065475 (n + 1)

end

end A332994.P16136979507235353893

namespace A332994

/-- `A339423(n+1)+A065475(n+1)` -/
def P16136979507235353893.Spec : Prop :=
  ∀ n, P16136979507235353893.a n = A332994 (n + 1)

end A332994

/-! ## A332994.P18403113272498046481

`A348987(n+1)*A348988(n+1)`
-/

namespace A332994.P18403113272498046481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348987 (n + 1) * A348988 (n + 1)

end

end A332994.P18403113272498046481

namespace A332994

/-- `A348987(n+1)*A348988(n+1)` -/
def P18403113272498046481.Spec : Prop :=
  ∀ n, P18403113272498046481.a n = A332994 (n + 1)

end A332994

/-! ## A332994.P3428564904129114152

`A000203(n+1)-(A333791(n+1)+A333783(n+1))`
-/

namespace A332994.P3428564904129114152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - (A333791 (n + 1) + A333783 (n + 1))

end

end A332994.P3428564904129114152

namespace A332994

/-- `A000203(n+1)-(A333791(n+1)+A333783(n+1))` -/
def P3428564904129114152.Spec : Prop :=
  ∀ n, P3428564904129114152.a n = A332994 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3428564904129114152.correct : P3428564904129114152.Spec := by
  sequence_tactic Tactics.unfold_references [A332994] [A332994.P3428564904129114152.a, A332994.P8797339182167292350.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A052126, A052126.P1944428405920482243.a, A333783, A333783.P9869141103438301298.a, A333791, A333791.P17141986285495569553.a, A006530, A006530.P7497384957521200611.a, A332993, A332993.P13593024363960652636.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A032742, A032742.P14489579072839730134.a] {features := []}

end A332994

/-! ## A332994.P301170894832401005

`A332993(n+1)+A333783(n+1)-A333784(n+1)`
-/

namespace A332994.P301170894832401005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332993 (n + 1) + (A333783 (n + 1) - A333784 (n + 1))

end

end A332994.P301170894832401005

namespace A332994

/-- `A332993(n+1)+A333783(n+1)-A333784(n+1)` -/
def P301170894832401005.Spec : Prop :=
  ∀ n, P301170894832401005.a n = A332994 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P301170894832401005.correct : P301170894832401005.Spec := by
  sequence_tactic Tactics.unfold_references [A332994] [A332994.P301170894832401005.a, A332994.P8797339182167292350.a] [A052126, A052126.P1944428405920482243.a, A332993, A332993.P13593024363960652636.a, A333783, A333783.P9869141103438301298.a, A333784, A333784.P5112711257938794451.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A006530, A006530.P7497384957521200611.a, A032742, A032742.P14489579072839730134.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a] {features := []}

end A332994

/-! ## A332994.P11018845032895902507

`A348987(n+1)*A348989(n+1)-A333784(n+1)`
-/

namespace A332994.P11018845032895902507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348987 (n + 1) * A348989 (n + 1) - A333784 (n + 1)

end

end A332994.P11018845032895902507

namespace A332994

/-- `A348987(n+1)*A348989(n+1)-A333784(n+1)` -/
def P11018845032895902507.Spec : Prop :=
  ∀ n, P11018845032895902507.a n = A332994 (n + 1)

end A332994

/-! ## A332994.P464669306390244730

`A000203(n+1)*A348988(n+1)/A348989(n+1)`
-/

namespace A332994.P464669306390244730
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) * A348988 (n + 1) : ℚ) / (A348989 (n + 1) : ℚ)

end

end A332994.P464669306390244730

namespace A332994

/-- `A000203(n+1)*A348988(n+1)/A348989(n+1)` -/
def P464669306390244730.Spec : Prop :=
  ∀ n, P464669306390244730.a n = (A332994 (n + 1) : ℚ)

end A332994

/-! ## A332994.P10834236100287060325

`A339423(2*(n+1))/2+1+n`
-/

namespace A332994.P10834236100287060325
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A339423 (2 * (n + 1)) : ℚ) / 2 + 1 + (n : ℚ)

end

end A332994.P10834236100287060325

namespace A332994

/-- `A339423(2*(n+1))/2+1+n` -/
def P10834236100287060325.Spec : Prop :=
  ∀ n, P10834236100287060325.a n = (A332994 (n + 1) : ℚ)

end A332994

/-! ## A332994.P5077610581461973994

`A006022(2*(n+1))-A333791(n+1)`
-/

namespace A332994.P5077610581461973994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006022 (2 * (n + 1)) - A333791 (n + 1)

end

end A332994.P5077610581461973994

namespace A332994

/-- `A006022(2*(n+1))-A333791(n+1)` -/
def P5077610581461973994.Spec : Prop :=
  ∀ n, P5077610581461973994.a n = A332994 (n + 1)

end A332994

/-! ## A332994.P10686015140990096134

`A322382(A129598(n+1))`
-/

namespace A332994.P10686015140990096134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322382 (A129598 (n + 1)).toNat

end

end A332994.P10686015140990096134

namespace A332994

/-- `A322382(A129598(n+1))` -/
def P10686015140990096134.Spec : Prop :=
  ∀ n, P10686015140990096134.a n = A332994 (n + 1)

end A332994

/-! ## A332994.P8128431134947913432

`A322382(A053024(n+1))`
-/

namespace A332994.P8128431134947913432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322382 (A053024 (n + 1)).toNat

end

end A332994.P8128431134947913432

namespace A332994

/-- `A322382(A053024(n+1))` -/
def P8128431134947913432.Spec : Prop :=
  ∀ n, P8128431134947913432.a n = A332994 (n + 1)

end A332994

/-! ## A332994.P12160718866278555607

`A322382(A013636(n+1))`
-/

namespace A332994.P12160718866278555607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322382 (A013636 (n + 1)).toNat

end

end A332994.P12160718866278555607

namespace A332994

/-- `A322382(A013636(n+1))` -/
def P12160718866278555607.Spec : Prop :=
  ∀ n, P12160718866278555607.a n = A332994 (n + 1)

end A332994

/-!
# A332995: a(n) = A332895(A332817(n)).

The programs for A332995, there is no canonical definition to state claims against.
-/

/-! ## A332995.P17712374996792038705

`n-A332996(n)`
-/

namespace A332995.P17712374996792038705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A332996 n

end

end A332995.P17712374996792038705

/-! ## A332995.P917202502057805426

`A332996(lt[A004526(n), A332996(2*n+1)])`
-/

namespace A332995.P917202502057805426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332996 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332996 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A332995.P917202502057805426

/-!
# A332996: a(n) = A332896(A332817(n)).

The programs for A332996, there is no canonical definition to state claims against.
-/

/-! ## A332996.P16433195417753090308

`n-A332995(n)`
-/

namespace A332996.P16433195417753090308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A332995 n

end

end A332996.P16433195417753090308

/-!
# A332997: a(n) = A000120(A332995(n)).

The programs for A332997, there is no canonical definition to state claims against.
-/

/-! ## A332997.P8179216305094683941

`A000120(A332995(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332997.P8179216305094683941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A332995 n).toNat

end

end A332997.P8179216305094683941

/-! ## A332997.P15187711088142757325

`A000120(n)-A332998(n)`
-/

namespace A332997.P15187711088142757325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A332998 n

end

end A332997.P15187711088142757325

/-! ## A332997.P18038607538558722588

`A332897(A332817(n))`
-/

namespace A332997.P18038607538558722588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332897 (A332817 n).toNat

end

end A332997.P18038607538558722588

/-! ## A332997.P14122139828083416849

`A332998(2^ceil(log2(n+1))+n)`
-/

namespace A332997.P14122139828083416849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332998 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ) + (n : ℚ))).toNat

end

end A332997.P14122139828083416849

/-! ## A332997.P3699494378053579610

`A000120(n)-A000120(A332996(n))`
-/

namespace A332997.P3699494378053579610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A000120 (A332996 n).toNat

end

end A332997.P3699494378053579610

/-! ## A332997.P3120866834085777811

`A000120(n)-A332898(A332817(n))`
-/

namespace A332997.P3120866834085777811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A332898 (A332817 n).toNat

end

end A332997.P3120866834085777811

/-! ## A332997.P9991784630923903641

`A292595(A245612(n))`
-/

namespace A332997.P9991784630923903641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292595 (A245612 n).toNat

end

end A332997.P9991784630923903641

/-! ## A332997.P12268262769307686360

`A000120(n)-A292594(A245612(n))`
-/

namespace A332997.P12268262769307686360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A292594 (A245612 n).toNat

end

end A332997.P12268262769307686360

/-!
# A332998: a(n) = A000120(A332996(n)).

The programs for A332998, there is no canonical definition to state claims against.
-/

/-! ## A332998.P7593759953816238401

`A000120(A332996(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A332998.P7593759953816238401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A332996 n).toNat

end

end A332998.P7593759953816238401

/-! ## A332998.P14872210012425311536

`A000120(n)-A332997(n)`
-/

namespace A332998.P14872210012425311536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A332997 n

end

end A332998.P14872210012425311536

/-! ## A332998.P1483122943727921083

`A332898(A332817(n))`
-/

namespace A332998.P1483122943727921083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332898 (A332817 n).toNat

end

end A332998.P1483122943727921083

/-! ## A332998.P6553589328565341903

`A000120(n)-A000120(A332995(n))`
-/

namespace A332998.P6553589328565341903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A000120 (A332995 n).toNat

end

end A332998.P6553589328565341903

/-! ## A332998.P6692044317445940553

`A160383(n)+A160385(n)-A332997(n)`
-/

namespace A332998.P6692044317445940553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160383 n + (A160385 n - A332997 n)

end

end A332998.P6692044317445940553

/-! ## A332998.P13383841837022248096

`∑[A001511(n+1)-A136480(n)]-A332997(n)`
-/

namespace A332998.P13383841837022248096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (n + 1) - A136480 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A332997 n

end

end A332998.P13383841837022248096

/-! ## A332998.P11311348232535069890

`A274009(2*n+1)-A332997(n)`
-/

namespace A332998.P11311348232535069890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274009 (2 * n + 1) - A332997 n

end

end A332998.P11311348232535069890

/-! ## A332998.P3535655407040655557

`A160385(2*n)-(A332997(n)-A160383(2*n))`
-/

namespace A332998.P3535655407040655557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160385 (2 * n) - (A332997 n - A160383 (2 * n))

end

end A332998.P3535655407040655557

/-! ## A332998.P17261722520732151417

`∑{e}[A110765(A292592(n)), #]`
-/

namespace A332998.P17261722520732151417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110765 (A292592 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A332998.P17261722520732151417

/-! ## A332998.P6189003378020496677

`A000120(n)-A332897(A332817(n))`
-/

namespace A332998.P6189003378020496677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A332897 (A332817 n).toNat

end

end A332998.P6189003378020496677

/-! ## A332998.P15714965956341673449

`A292594(A245612(n))`
-/

namespace A332998.P15714965956341673449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292594 (A245612 n).toNat

end

end A332998.P15714965956341673449

/-! ## A332998.P11295821692906802283

`A000120(n)-A292595(A245612(n))`
-/

namespace A332998.P11295821692906802283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n - A292595 (A245612 n).toNat

end

end A332998.P11295821692906802283

/-!
# A332999: Maximum indegree in the graph formed by a subset of numbers in range 1 .. n with edge relation k -> k - k/p, where p is any of the prime factors of k.

The programs for A332999, there is no canonical definition to state claims against.
-/

/-! ## A332999.P15048157387213901335

`A332992(A014684(n+1)*A102376(n))`
-/

namespace A332999.P15048157387213901335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332992 (A014684 (n + 1) * A102376 n).toNat

end

end A332999.P15048157387213901335

/-! ## A332999.P9926395238183417520

`A005087(A000040(n+1)*A014684(n+1))`
-/

namespace A332999.P9926395238183417520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005087 (A000040 (n + 1) * A014684 (n + 1)).toNat

end

end A332999.P9926395238183417520

/-! ## A332999.P12136743054529159542

`A001221(A144816(n)*A179278(n+1))`
-/

namespace A332999.P12136743054529159542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A144816 n * A179278 (n + 1)).toNat

end

end A332999.P12136743054529159542

/-! ## A332999.P11158084230229952444

`A332992(A395579(n+1))`
-/

namespace A332999.P11158084230229952444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332992 (A395579 (n + 1)).toNat

end

end A332999.P11158084230229952444

/-! ## A332999.P4776733757057137902

`A332992(A377486(n+1))`
-/

namespace A332999.P4776733757057137902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332992 (A377486 (n + 1)).toNat

end

end A332999.P4776733757057137902

