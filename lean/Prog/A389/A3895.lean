import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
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
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C002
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A389500: Powerful numbers whose number of powerful divisors is also a powerful number.

The programs for A389500, there is no canonical definition to state claims against.
-/

/-! ## A389500.P9112392873307915552

`∩[A001597(n+1), A389499(n+1)]`
-/

namespace A389500.P9112392873307915552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389499 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389500.P9112392873307915552

/-! ## A389500.P14425706051318757366

`∩[A001694(n+1), A389499(n+1)]`
-/

namespace A389500.P14425706051318757366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389499 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389500.P14425706051318757366

/-! ## A389500.P9677332430319025322

`filter[A389499(n+1), A075802(#)]`
-/

namespace A389500.P9677332430319025322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389499 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075802 (f1 j).toNat = 1) n)

end

end A389500.P9677332430319025322

/-! ## A389500.P1233882301451464571

`filter[A389499(n+1), A112526(#)]`
-/

namespace A389500.P1233882301451464571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389499 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A389500.P1233882301451464571

/-! ## A389500.P2832171159257789

`∩[A144548(n+1), A389499(n+1)]`
-/

namespace A389500.P2832171159257789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144548 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389499 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389500.P2832171159257789

/-!
# A389501: Numbers whose coreful divisors have a noninteger arithmetic mean.

The programs for A389501, there is no canonical definition to state claims against.
-/

/-! ## A389501.P15069995354661561487

`∑[8*A334301(A119034(n+1))]`
-/

namespace A389501.P15069995354661561487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A334301 (A119034 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389501.P15069995354661561487

/-! ## A389501.P17812503404075299307

`8*(lt[A328410(n+A210185(3*(n+1))), 1]+1)`
-/

namespace A389501.P17812503404075299307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328410 ((n : ℤ) + A210185 (3 * (n + 1))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A389501.P17812503404075299307

/-! ## A389501.P10651330325349101080

`A260113(A226453(n+1))`
-/

namespace A389501.P10651330325349101080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260113 (A226453 (n + 1)).toNat

end

end A389501.P10651330325349101080

/-! ## A389501.P14821017352967352984

`filter[A219547(n+1), A100810(#)]`
-/

namespace A389501.P14821017352967352984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219547 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A100810 (f1 j).toNat = 1) n)

end

end A389501.P14821017352967352984

/-! ## A389501.P3530275413985842908

`filter[A219547(n+1), A105470(#)]`
-/

namespace A389501.P3530275413985842908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219547 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A105470 (f1 j).toNat = 1) n)

end

end A389501.P3530275413985842908

/-!
# A389502: Primitive terms in A389501: powerful numbers whose coreful divisors have a noninteger arithmetic mean.

The programs for A389502, there is no canonical definition to state claims against.
-/

/-! ## A389502.P357068435466397495

`∩[A001694(n+1), A389501(n+1)]`
-/

namespace A389502.P357068435466397495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389501 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389502.P357068435466397495

/-! ## A389502.P15328542879064835040

`∩[A320966(n+1), A389501(n+1)]`
-/

namespace A389502.P15328542879064835040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389501 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389502.P15328542879064835040

/-! ## A389502.P17585756112337142884

`∩[A389501(n+1), A393924(n+1)]`
-/

namespace A389502.P17585756112337142884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389501 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393924 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389502.P17585756112337142884

/-! ## A389502.P7735186733248286996

`filter[A389501(n+1), A112526(#)]`
-/

namespace A389502.P7735186733248286996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389501 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A389502.P7735186733248286996

/-! ## A389502.P3868252441440075294

`∩[A318612(n+1), A389501(n+1)]`
-/

namespace A389502.P3868252441440075294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318612 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389501 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389502.P3868252441440075294

/-!
# A389503: a(n) = Sum_{i=1..n} (Product_{j=1..n} M(j, ((i+j-2) mod n)+1) - Product_{j=1..n} M(j, ((i-j-1) mod n)+1)) where M is an n X n Toeplitz matrix whose first row consists of successive positive integer numbers 1, ..., n and whose first column consists of 1, n + 1, ..., 2*n - 1.

The programs for A389503, there is no canonical definition to state claims against.
-/

/-! ## A389503.P15026472028795875330

`A105516(A187050(n+1))`
-/

namespace A389503.P15026472028795875330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105516 (A187050 (n + 1)).toNat

end

end A389503.P15026472028795875330

/-!
# A389504: a(n) = Sum_{i=1..n} (Product_{j=1..n} M(j, ((i+j-2) mod n)+1) + Product_{j=1..n} M(j, ((i-j-1) mod n)+1)) where M is an n X n Toeplitz matrix whose first row consists of successive positive integer numbers 1, ..., n and whose first column consists of 1, n + 1, ..., 2*n - 1.

The programs for A389504, there is no canonical definition to state claims against.
-/

/-! ## A389504.P2193925214017298457

`A000720(A069835(n)*A275780(n))`
-/

namespace A389504.P2193925214017298457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A069835 n * A275780 n).toNat

end

end A389504.P2193925214017298457

/-!
# A389506: Smallest even number which cannot be written as the difference of two numbers which are less than and relatively prime to (the primorial) p(n)#.

The programs for A389506, there is no canonical definition to state claims against.
-/

/-! ## A389506.P5571312686951296689

`A002110(n+2)-A389507(n+2)`
-/

namespace A389506.P5571312686951296689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 2) - A389507 (n + 2)

end

end A389506.P5571312686951296689

/-!
# A389507: Largest even number that is not the sum of two elements coprime to the primorial prime(n)# and each bounded by prime(n)#.

The programs for A389507, there is no canonical definition to state claims against.
-/

/-! ## A389507.P3751432397155269510

`A002110(n+2)-A389506(n+2)`
-/

namespace A389507.P3751432397155269510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (n + 2) - A389506 (n + 2)

end

end A389507.P3751432397155269510

/-!
# A389508: Number of integer compositions of n with no maximal runs of the form (k)^k for any k.

The programs for A389508, there is no canonical definition to state claims against.
-/

/-! ## A389508.P8202645370857536261

`A012265(A164262(n))`
-/

namespace A389508.P8202645370857536261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012265 (A164262 n).toNat

end

end A389508.P8202645370857536261

/-! ## A389508.P8598404549152802319

`A057574(n)-A000720(A048793(n+1))`
-/

namespace A389508.P8598404549152802319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057574 n - A000720 (A048793 (n + 1)).toNat

end

end A389508.P8598404549152802319

/-! ## A389508.P13022362443637684197

`A057574(n)-A000523(A177226(n+1))`
-/

namespace A389508.P13022362443637684197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057574 n - A000523 (A177226 (n + 1)).toNat

end

end A389508.P13022362443637684197

/-! ## A389508.P2406327113011843834

`A000720(A369614(n)+A241833(3*(n+2)))`
-/

namespace A389508.P2406327113011843834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A369614 n + A241833 (3 * (n + 2))).toNat

end

end A389508.P2406327113011843834

/-!
# A389509: Number of integer compositions of n whose maximal runs R all satisfy length(R) >= first(R).

The programs for A389509, there is no canonical definition to state claims against.
-/

/-! ## A389509.P17782227297845241522

`A000196(A363143(n))`
-/

namespace A389509.P17782227297845241522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A363143 n).toNat

end

end A389509.P17782227297845241522

/-! ## A389509.P230321042630333949

`A093697(A000930(n))`
-/

namespace A389509.P230321042630333949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093697 (A000930 n).toNat

end

end A389509.P230321042630333949

/-! ## A389509.P11325077840918248164

`A085761(A189583(n+1))`
-/

namespace A389509.P11325077840918248164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085761 (A189583 (n + 1)).toNat

end

end A389509.P11325077840918248164

/-! ## A389509.P18363452287718665332

`A293754(A078620(n+1))`
-/

namespace A389509.P18363452287718665332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293754 (A078620 (n + 1)).toNat

end

end A389509.P18363452287718665332

/-! ## A389509.P12119740358079657654

`A263846(A331875(n+1))`
-/

namespace A389509.P12119740358079657654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263846 (A331875 (n + 1)).toNat

end

end A389509.P12119740358079657654

/-!
# A389510: Number of integer compositions of n in which runs of 1's all have length <= 1, runs of 2's all have length <= 2, runs of 3's all have length <= 3, etc.

The programs for A389510, there is no canonical definition to state claims against.
-/

/-! ## A389510.P6909517097162863345

`or(A003056(A322188(n)), A263364(n+2))`
-/

namespace A389510.P6909517097162863345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003056 (A322188 n).toNat) (A263364 (n + 2))

end

end A389510.P6909517097162863345

/-! ## A389510.P3332201249542519535

`A195796(A036615(n))`
-/

namespace A389510.P3332201249542519535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195796 (A036615 n).toNat

end

end A389510.P3332201249542519535

/-! ## A389510.P13061737311368408787

`A083375(A279565(n))`
-/

namespace A389510.P13061737311368408787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083375 (A279565 n).toNat

end

end A389510.P13061737311368408787

/-! ## A389510.P7358242487659032547

`A173153(A239553(n))`
-/

namespace A389510.P7358242487659032547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173153 (A239553 n).toNat

end

end A389510.P7358242487659032547

/-! ## A389510.P3866018131917894491

`A259899(A336989(n))`
-/

namespace A389510.P3866018131917894491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259899 (A336989 n).toNat

end

end A389510.P3866018131917894491

/-!
# A389513: Standard composition numbers of compositions whose maximal runs R all satisfy length(R) >= first(R).

The programs for A389513, there is no canonical definition to state claims against.
-/

/-! ## A389513.P16553012691241675805

`eq[A000120(3*(n+1)), A002981(A121937(n+1))]`
-/

namespace A389513.P16553012691241675805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002981 (A121937 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A389513.P16553012691241675805

/-! ## A389513.P15269042815811885109

`eq[Δ[A374992(n)], A374997(2*n+1)]`
-/

namespace A389513.P15269042815811885109
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374992 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374997 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n

end

end A389513.P15269042815811885109

/-! ## A389513.P16758511753229298500

`eq[A114611(2*(n+1)), A316477(A000120(3*(n+1)))]`
-/

namespace A389513.P16758511753229298500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114611 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316477 (A000120 (3 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A389513.P16758511753229298500

/-! ## A389513.P6214920659792163358

`eq[A374992(n+1), A374992(A000027(2*n+1))]`
-/

namespace A389513.P6214920659792163358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374992 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374992 (A000027 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A389513.P6214920659792163358

/-! ## A389513.P13020415629563083433

`A085145(A032555(n+1))`
-/

namespace A389513.P13020415629563083433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085145 (A032555 (n + 1)).toNat

end

end A389513.P13020415629563083433

/-!
# A389515: Standard composition numbers of compositions whose maximal runs R all satisfy length(R) > first(R).

The programs for A389515, there is no canonical definition to state claims against.
-/

/-! ## A389515.P3591728681377729093

`∩[A389513(n+1), A389531(n+1)]`
-/

namespace A389515.P3591728681377729093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389531 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389515.P3591728681377729093

/-! ## A389515.P7688051722044097719

`lt[A001414(A134605(n+1)), A175240(3*(n+1))]`
-/

namespace A389515.P7688051722044097719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A134605 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175240 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A389515.P7688051722044097719

/-! ## A389515.P11307468885013511368

`lt[A001414(A386246(n+1)), A175240(3*(n+1))]`
-/

namespace A389515.P11307468885013511368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A386246 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175240 (3 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A389515.P11307468885013511368

/-! ## A389515.P13243881481108234385

`eq[A046897(n+1), A075017(n+1)]`
-/

namespace A389515.P13243881481108234385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046897 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075017 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A389515.P13243881481108234385

/-!
# A389516: Standard composition numbers of compositions whose maximal runs R all satisfy length(R) < first(R).

The programs for A389516, there is no canonical definition to state claims against.
-/

/-! ## A389516.P8578993763316165390

`∩[A389514(n+1), A389531(n+1)]`
-/

namespace A389516.P8578993763316165390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389514 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389531 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389516.P8578993763316165390

/-! ## A389516.P18146695052589885286

`lt[A048733(A048733(2*n+1)), A374629(n)]`
-/

namespace A389516.P18146695052589885286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048733 (A048733 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374629 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A389516.P18146695052589885286

/-! ## A389516.P6490260235898005897

`eq[A352515(n), A358758(n)]`
-/

namespace A389516.P6490260235898005897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352515 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358758 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A389516.P6490260235898005897

/-! ## A389516.P8850591043670811714

`lt[A326127(A005940(2*(n+1))), 0]/2`
-/

namespace A389516.P8850591043670811714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326127 (A005940 (2 * (n + 1))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℚ) / 2

end

end A389516.P8850591043670811714

/-! ## A389516.P5521303063208526796

`lt[A342698(A342698(n)), A220517(n+1)]`
-/

namespace A389516.P5521303063208526796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342698 (A342698 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220517 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A389516.P5521303063208526796

/-!
# A389517: Number of ways to write 2*n as an unordered sum of four primes with square indices.

The programs for A389517, there is no canonical definition to state claims against.
-/

/-! ## A389517.P8168568004771450149

`and(A062037(A000041(n)), A219098(n))`
-/

namespace A389517.P8168568004771450149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A062037 (A000041 n).toNat) (A219098 n)

end

end A389517.P8168568004771450149

/-! ## A389517.P2203052104779700658

`char[∑[A329949(A165826(n+1))+2]]`
-/

namespace A389517.P2203052104779700658
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329949 (A165826 (n + 1)).toNat + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A389517.P2203052104779700658

/-! ## A389517.P6809370611972456643

`A079998(lt[A085179(n+1), A085172(3*n)])`
-/

namespace A389517.P6809370611972456643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085172 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079998 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A389517.P6809370611972456643

/-! ## A389517.P294878319194310531

`char[A018252(3*n+2)-A267485(A026530(n))]`
-/

namespace A389517.P294878319194310531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (3 * n + 2) - A267485 (A026530 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A389517.P294878319194310531

/-! ## A389517.P10261031518565735395

`char[A002808(3*n+1)-A333381(A376681(n+1))]`
-/

namespace A389517.P10261031518565735395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (3 * n + 1) - A333381 (A376681 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A389517.P10261031518565735395

/-!
# A389522: Continued fraction expansion of 3*Sum_{k>=0} 6^(-2^k).

The programs for A389522, there is no canonical definition to state claims against.
-/

/-! ## A389522.P1629287317200247186

`A388655(n)%3`
-/

namespace A389522.P1629287317200247186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A388655 n) 3

end

end A389522.P1629287317200247186

/-!
# A389523: Number of ways to write n as 2*x^2 + 2*y^2 + z^2 + w^2 with x <= y and z <= w, where x,y,z,w are elements of the set {m >= 0: 2*m is zero or practical}.

The programs for A389523, there is no canonical definition to state claims against.
-/

/-! ## A389523.P14853690556205992843

`A072339(n+1)+A025469(A161952(n+5))`
-/

namespace A389523.P14853690556205992843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072339 (n + 1) + A025469 (A161952 (n + 5)).toNat

end

end A389523.P14853690556205992843

/-! ## A389523.P11855052833608076172

`A001221(A319415(n+1)+A303540(n+4))`
-/

namespace A389523.P11855052833608076172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A319415 (n + 1) + A303540 (n + 4)).toNat

end

end A389523.P11855052833608076172

/-! ## A389523.P5432543775683361660

`A070080(A001281(n+1)^A356225(n+1))`
-/

namespace A389523.P5432543775683361660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070080 (SequenceMachineLib.roundAway ((A001281 (n + 1) : ℚ) ^ (A356225 (n + 1) : ℤ))).toNat

end

end A389523.P5432543775683361660

/-! ## A389523.P14128579282426583734

`A211100(A000265(n+1)^A329312(n+1))`
-/

namespace A389523.P14128579282426583734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211100 (SequenceMachineLib.roundAway ((A000265 (n + 1) : ℚ) ^ (A329312 (n + 1) : ℤ))).toNat

end

end A389523.P14128579282426583734

/-! ## A389523.P6989173573087551333

`A393611(A135493(n))`
-/

namespace A389523.P6989173573087551333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393611 (A135493 n).toNat

end

end A389523.P6989173573087551333

/-!
# A389524: Triangle read by rows. T(1, 1) = 1, T(n, k) = [n >= k](1 + Sum_{i=1..k-1} T(n - i, k - 1) - Sum_{i=1..n-1} T(n - i, k)).

The programs for A389524, there is no canonical definition to state claims against.
-/

/-! ## A389524.P12470691871436901536

`A128132(n+1)+A000035(A129955(n))`
-/

namespace A389524.P12470691871436901536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128132 (n + 1) + A000035 (A129955 n).toNat

end

end A389524.P12470691871436901536

/-! ## A389524.P10461262187682478483

`A128132(n+1)%A000010(A001254(n))`
-/

namespace A389524.P10461262187682478483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A128132 (n + 1)) (A000010 (A001254 n).toNat)

end

end A389524.P10461262187682478483

/-! ## A389524.P67002464398626384

`A128132(n+1)+A036987(A275767(n+1))`
-/

namespace A389524.P67002464398626384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128132 (n + 1) + A036987 (A275767 (n + 1)).toNat

end

end A389524.P67002464398626384

/-! ## A389524.P5591234824601562041

`A128132(n+1)*A284364(A103044(n+1))`
-/

namespace A389524.P5591234824601562041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128132 (n + 1) * A284364 (A103044 (n + 1)).toNat

end

end A389524.P5591234824601562041

/-! ## A389524.P8432481941409286167

`A128132(n+1)-A128132(A263617(3*n+1))`
-/

namespace A389524.P8432481941409286167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128132 (n + 1) - A128132 (A263617 (3 * n + 1)).toNat

end

end A389524.P8432481941409286167

/-!
# A389525: Number of ways to write 2*n + 1 as prime(i^2) + prime(j^2) + prime(k^2) + 2*prime(m^2) with i >= j >= k >= m >= 1.

The programs for A389525, there is no canonical definition to state claims against.
-/

/-! ## A389525.P12263338241566140727

`and(A111747(n+1), A144605(n))`
-/

namespace A389525.P12263338241566140727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A111747 (n + 1)) (A144605 n)

end

end A389525.P12263338241566140727

/-! ## A389525.P8752890839387622017

`and(char[A190438(n+1)], A089984(n+1))`
-/

namespace A389525.P8752890839387622017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190438 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A089984 (n + 1))

end

end A389525.P8752890839387622017

/-! ## A389525.P12921873880025416419

`A007814(lt[A151714(n), A151859(2*n+1)])`
-/

namespace A389525.P12921873880025416419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151714 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151859 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A389525.P12921873880025416419

/-! ## A389525.P1224137839179648909

`A373183(A358631(A373183(A358612(2*n))))`
-/

namespace A389525.P1224137839179648909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373183 (A358631 (A373183 (A358612 (2 * n)).toNat).toNat).toNat

end

end A389525.P1224137839179648909

/-! ## A389525.P13501362929728169739

`A022329(gcd(A286926(n+1), A327104(3*n+2)))`
-/

namespace A389525.P13501362929728169739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022329 (Int.gcd (A286926 (n + 1)) (A327104 (3 * n + 2)))

end

end A389525.P13501362929728169739

/-!
# A389528: Numbers in A024619 that exceed the square of their squarefree kernel.

The programs for A389528, there is no canonical definition to state claims against.
-/

/-! ## A389528.P1406548642757106803

`∪[A366250(n+1), A372404(n+1)]`
-/

namespace A389528.P1406548642757106803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366250 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372404 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A389528.P1406548642757106803

/-! ## A389528.P3737253969515140479

`∪[A372404(n+1), A389752(n+1)]`
-/

namespace A389528.P3737253969515140479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A389528.P3737253969515140479

/-! ## A389528.P16574445750518465181

`∪[A372404(n+1), A389753(n+1)]`
-/

namespace A389528.P16574445750518465181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389753 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A389528.P16574445750518465181

/-! ## A389528.P255870703655878687

`∪[A372695(n+1), A389752(n+1)]`
-/

namespace A389528.P255870703655878687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372695 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A389528.P255870703655878687

/-! ## A389528.P9757894180754770017

`∪[A376936(n+1), A389752(n+1)]`
-/

namespace A389528.P9757894180754770017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A389528.P9757894180754770017

/-! ## A389528.P3242773017434878040

`∩[A059172(n+1), A370266(n+1)]`
-/

namespace A389528.P3242773017434878040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370266 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389528.P3242773017434878040

/-! ## A389528.P7222571170254787317

`∩[A059172(n+1), A361098(n+1)]`
-/

namespace A389528.P7222571170254787317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361098 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389528.P7222571170254787317

/-! ## A389528.P11967965157794226500

`filter[A059172(n+1), A355447(#)]`
-/

namespace A389528.P11967965157794226500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A389528.P11967965157794226500

/-! ## A389528.P11279006903954018960

`filter[A361098(n+1), A380439(#)]`
-/

namespace A389528.P11279006903954018960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361098 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380439 (f1 j).toNat = 1) n)

end

end A389528.P11279006903954018960

/-! ## A389528.P5059473266655090551

`filter[A370266(n+1), A380439(#)]`
-/

namespace A389528.P5059473266655090551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370266 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380439 (f1 j).toNat = 1) n)

end

end A389528.P5059473266655090551

/-! ## A389528.P7301831514947821630

`filter[A059172(n+1), A401717(#)]`
-/

namespace A389528.P7301831514947821630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A401717 (f1 j).toNat = 1) n)

end

end A389528.P7301831514947821630

/-! ## A389528.P12571557593461697537

`filter[A360768(n+1), A380439(#)]`
-/

namespace A389528.P12571557593461697537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360768 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380439 (f1 j).toNat = 1) n)

end

end A389528.P12571557593461697537

/-! ## A389528.P12383703942009690887

`∩[A059172(n+1), A360768(n+1)]`
-/

namespace A389528.P12383703942009690887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360768 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389528.P12383703942009690887

/-! ## A389528.P16969386231288610957

`filter[A378767(n+1), A380439(#)]`
-/

namespace A389528.P16969386231288610957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378767 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380439 (f1 j).toNat = 1) n)

end

end A389528.P16969386231288610957

/-! ## A389528.P17564447533798292731

`filter[A378767(n+1), A380440(#)]`
-/

namespace A389528.P17564447533798292731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378767 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380440 (f1 j).toNat = 1) n)

end

end A389528.P17564447533798292731

/-! ## A389528.P8492038504603416756

`∩[A059172(n+1), A378767(n+1)]`
-/

namespace A389528.P8492038504603416756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378767 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389528.P8492038504603416756

/-! ## A389528.P10364656834031848685

`∩[A341645(n+1), A378767(n+1)]`
-/

namespace A389528.P10364656834031848685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378767 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389528.P10364656834031848685

/-! ## A389528.P3323787622584273156

`∩[A370266(n+1), A378767(n+1)]`
-/

namespace A389528.P3323787622584273156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370266 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378767 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389528.P3323787622584273156

/-! ## A389528.P3956036556848085465

`∩[A046099(n+1), A370266(n+1)]`
-/

namespace A389528.P3956036556848085465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370266 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389528.P3956036556848085465

/-! ## A389528.P11038883842042792081

`filter[A378878(n+1), A380439(#)]`
-/

namespace A389528.P11038883842042792081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380439 (f1 j).toNat = 1) n)

end

end A389528.P11038883842042792081

/-!
# A389530: Standard composition numbers of compositions whose maximal runs all belong to {(1), (2,2), (3,3,3), ...}.

The programs for A389530, there is no canonical definition to state claims against.
-/

/-! ## A389530.P4782197228532246729

`∩[A389513(n+1), A389514(n+1)]`
-/

namespace A389530.P4782197228532246729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389530.P4782197228532246729

/-! ## A389530.P7711795691638467259

`A353402(A332407(n+1)+n)`
-/

namespace A389530.P7711795691638467259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353402 (A332407 (n + 1) + (n : ℤ)).toNat

end

end A389530.P7711795691638467259

/-!
# A389532: Standard composition numbers of integer compositions with maximum = length.

The programs for A389532, the canonical program `A389532.P10753604552045848373` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389532 has offset 1).

The definition of A389532 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 843 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A389532.P10753604552045848373

`eq[1-(val(n, 2)-a(n-1)), A087117(n)]` with `a(0)=2, a(1)=0`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A389532

/-- `eq[1-(val(n, 2)-a(n-1)), A087117(n)]` -/
def P10753604552045848373.Spec : Prop :=
  ∀ n, (P10753604552045848373.a n : ℤ) = A389532 (n + 1)

theorem P10753604552045848373.correct : P10753604552045848373.Spec := by
  intro n
  simp only [A389532, Nat.add_sub_cancel]

end A389532

/-! ## A389532.P15314748874480238162

`eq[A087117(n)+1, A000120(n)]`
-/

namespace A389532.P15314748874480238162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A389532.P15314748874480238162

namespace A389532

/-- `eq[A087117(n)+1, A000120(n)]` -/
def P15314748874480238162.Spec : Prop :=
  ∀ n, (P15314748874480238162.a n : ℤ) = A389532 (n + 1)

end A389532

/-! ## A389532.P7673378574512474768

`eq[A087117(n)+1, val(A102377(n), 2)]`
-/

namespace A389532.P7673378574512474768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A102377 n).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n

end

end A389532.P7673378574512474768

namespace A389532

/-- `eq[A087117(n)+1, val(A102377(n), 2)]` -/
def P7673378574512474768.Spec : Prop :=
  ∀ n, (P7673378574512474768.a n : ℤ) = A389532 (n + 1)

end A389532

/-! ## A389532.P6247636988102732999

`eq[val(A246037(n), 2)-1, A087117(n)]`
-/

namespace A389532.P6247636988102732999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A246037 n).toNat 2 : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A389532.P6247636988102732999

namespace A389532

/-- `eq[val(A246037(n), 2)-1, A087117(n)]` -/
def P6247636988102732999.Spec : Prop :=
  ∀ n, (P6247636988102732999.a n : ℤ) = A389532 (n + 1)

end A389532

/-! ## A389532.P18395253109343068885

`eq[A087117(n)+1, A070939(n)-A023416(n)]`
-/

namespace A389532.P18395253109343068885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 n - A023416 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A389532.P18395253109343068885

namespace A389532

/-- `eq[A087117(n)+1, A070939(n)-A023416(n)]` -/
def P18395253109343068885.Spec : Prop :=
  ∀ n, (P18395253109343068885.a n : ℤ) = A389532 (n + 1)

end A389532

/-! ## A389532.P43253052878415860

`eq[(A087117(n)+1)%(n+1), A005361(A048883(n))]`
-/

namespace A389532.P43253052878415860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A087117 n + 1) (n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A048883 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A389532.P43253052878415860

namespace A389532

/-- `eq[(A087117(n)+1)%(n+1), A005361(A048883(n))]` -/
def P43253052878415860.Spec : Prop :=
  ∀ n, (P43253052878415860.a n : ℤ) = A389532 (n + 1)

end A389532

/-!
# A389533: a(n) is the largest number m in base n such that the digits of the pair (m, 2*m) use every digit in base n exactly once; a(n) = 0 if no such number exists.

The programs for A389533, there is no canonical definition to state claims against.
-/

/-! ## A389533.P8107838099335901217

`A359898(A000041(n+4)*A301422(n+2))`
-/

namespace A389533.P8107838099335901217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359898 (A000041 (n + 4) * A301422 (n + 2)).toNat

end

end A389533.P8107838099335901217

/-!
# A389534: Length of shortest loop (in Chebyshev distance) that touches all cells in an n X n grid.

The programs for A389534, there is no canonical definition to state claims against.
-/

/-! ## A389534.P1374204985726531156

`∑[∑[A213699(n+1)%(n+2)]]`
-/

namespace A389534.P1374204985726531156
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A213699 (n + 1)) (n + 2 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389534.P1374204985726531156

/-! ## A389534.P13995234223162476081

`A225668(A333497(n+1))`
-/

namespace A389534.P13995234223162476081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225668 (A333497 (n + 1)).toNat

end

end A389534.P13995234223162476081

/-! ## A389534.P7295155798462982739

`A173711(A184750(n+2))`
-/

namespace A389534.P7295155798462982739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173711 (A184750 (n + 2)).toNat

end

end A389534.P7295155798462982739

/-! ## A389534.P2907417504437524466

`∑[∑[A135416(A061601(n)+1)]]`
-/

namespace A389534.P2907417504437524466
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135416 (A061601 n + 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389534.P2907417504437524466

/-! ## A389534.P6341435666621116535

`∑[∑[A292373(A223987(n+1))]]`
-/

namespace A389534.P6341435666621116535
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292373 (A223987 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389534.P6341435666621116535

/-!
# A389535: G.f. A(x) satisfies A( x*A(x)^4 + x*A(x)^5 ) = A(x)^5.

The programs for A389535, there is no canonical definition to state claims against.
-/

/-! ## A389535.P9119209421164775072

`A365760(n)-A185284(A188706(n+1))`
-/

namespace A389535.P9119209421164775072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365760 n - A185284 (A188706 (n + 1)).toNat

end

end A389535.P9119209421164775072

/-!
# A389538: G.f. A(x) satisfies A( x*A(x) - A(x)^2 ) + A(x)^3 = 0.

The programs for A389538, there is no canonical definition to state claims against.
-/

/-! ## A389538.P12955900201027980659

`filter[A063021(n), A368916(#)]`
-/

namespace A389538.P12955900201027980659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063021 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368916 (f1 j).toNat = 1) n)

end

end A389538.P12955900201027980659

/-!
# A389539: Maximum number of edges blocked from infinity by n vertices of a hexagonal grid.

The programs for A389539, there is no canonical definition to state claims against.
-/

/-! ## A389539.P4064767722592625125

`∑[floor(a(a(n-3)))]+a(n-2)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A389539.P4064767722592625125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1, 3] fun n f1 =>
  f1 (f1 (n - 3))

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1, 3] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A389539.P4064767722592625125

/-! ## A389539.P15692221388130357148

`A047932(A001399(n))`
-/

namespace A389539.P15692221388130357148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047932 (A001399 n).toNat

end

end A389539.P15692221388130357148

/-! ## A389539.P6889942348175431935

`A371154(n)-A338321(n+1)`
-/

namespace A389539.P6889942348175431935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371154 n - A338321 (n + 1)

end

end A389539.P6889942348175431935

/-!
# A389542: G.f. A(x) satisfies A( A(x)^2 - x^2 ) = 4*A(x)^3.

The programs for A389542, there is no canonical definition to state claims against.
-/

/-! ## A389542.P18376896793569192466

`A228803(A055882(n))`
-/

namespace A389542.P18376896793569192466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228803 (A055882 n).toNat

end

end A389542.P18376896793569192466

/-!
# A389544: a(n) is the smallest integer greater than a(n-1) such that all consecutive products in a(1)..a(n) are distinct, with a(1) = 2.

The programs for A389544, there is no canonical definition to state claims against.
-/

/-! ## A389544.P16980973026764052147

`lt[Δ[comp[A390848(n+1)+n]]+1, 3]+1`
-/

namespace A389544.P16980973026764052147
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390848 (n + 1) + (n : ℤ)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f4 j : ℤ)) n + 1

end

end A389544.P16980973026764052147

/-! ## A389544.P13968824391208808625

`eq[char[A390848(n+1)], A000007(n)]`
-/

namespace A389544.P13968824391208808625
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390848 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A389544.P13968824391208808625

/-! ## A389544.P12243061707425782293

`eq[char[A390848(n+1)], A169585(n)]`
-/

namespace A389544.P12243061707425782293
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390848 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169585 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A389544.P12243061707425782293

/-! ## A389544.P16287585743713673715

`record[A333559(1+n)]`
-/

namespace A389544.P16287585743713673715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333559 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A389544.P16287585743713673715

/-! ## A389544.P9363951118739491943

`comp[n*A007862(A164353(n))]`
-/

namespace A389544.P9363951118739491943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A007862 (A164353 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A389544.P9363951118739491943

/-!
# A389545: a(n) = Sum_{k=0..4} 2^k * binomial(n,k).

The programs for A389545, the canonical program `A389545.P8003806239569647310` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389545 has offset 0).

The definition of A389545 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[4, 2^#*C(n, #)]` (program `A389545.P8003806239569647310`, by `A389545.P8003806239569647310.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A389545.P8003806239569647310

`∑{#}[4, 2^#*C(n, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389545

/-- `∑{#}[4, 2^#*C(n, #)]` -/
def P8003806239569647310.Spec : Prop :=
  ∀ n, (P8003806239569647310.a n : ℤ) = A389545 n

theorem P8003806239569647310.correct : P8003806239569647310.Spec := by
  intro n
  simp only [A389545]

end A389545

/-! ## A389545.P11399173259282461808

`ogf((1-5x+10x^2-10x^3+5x^4-33x^5)/(1-8x+25x^2-40x^3+35x^4-16x^5+3x^6))`
-/

namespace A389545.P11399173259282461808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 10, -10, 5, -33] [1, -8, 25, -40, 35, -16, 3] n

end

end A389545.P11399173259282461808

namespace A389545

/-- `ogf((1-5x+10x^2-10x^3+5x^4-33x^5)/(1-8x+25x^2-40x^3+35x^4-16x^5+3x^6))` -/
def P11399173259282461808.Spec : Prop :=
  ∀ n, P11399173259282461808.a n = A389545 n

/-- Found by the tactic `generating_function`. -/
theorem P11399173259282461808.correct : P11399173259282461808.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389545, Nat.add_sub_cancel, A389545.P11399173259282461808.a, A389545.P8003806239569647310.f1, A389545.P8003806239569647310.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A389545

/-! ## A389545.P13436120662533157296

`(2*n^4-8*n^3+16*n²-4*n+3)/3`
-/

namespace A389545.P13436120662533157296
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n ^ 4 : ℤ) - (8 * n ^ 3 : ℤ) + (16 * n ^ 2 : ℤ) - (4 * n : ℤ) + 3 : ℚ) / 3

end

end A389545.P13436120662533157296

namespace A389545

/-- `(2*n^4-8*n^3+16*n²-4*n+3)/3` -/
def P13436120662533157296.Spec : Prop :=
  ∀ n, P13436120662533157296.a n = (A389545 n : ℚ)

end A389545

/-! ## A389545.P16064439688389422553

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=27, a(4)=81`
-/

namespace A389545.P16064439688389422553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9, 27, 81] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A389545.P16064439688389422553

namespace A389545

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P16064439688389422553.Spec : Prop :=
  ∀ n, P16064439688389422553.a n = A389545 n

end A389545

/-! ## A389545.P11917815615608539648

`a(n-1)+2*A161712(n-1)` with `a(0)=1`
-/

namespace A389545.P11917815615608539648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 * A161712 (n - 1)

end

end A389545.P11917815615608539648

namespace A389545

/-- `a(n-1)+2*A161712(n-1)` -/
def P11917815615608539648.Spec : Prop :=
  ∀ n, P11917815615608539648.a n = A389545 n

end A389545

/-! ## A389545.P16269181969258043640

`A055426(n)-2*n`
-/

namespace A389545.P16269181969258043640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055426 n - (2 * n : ℤ)

end

end A389545.P16269181969258043640

namespace A389545

/-- `A055426(n)-2*n` -/
def P16269181969258043640.Spec : Prop :=
  ∀ n, P16269181969258043640.a n = A389545 n

end A389545

/-!
# A389547: Expansion of (1/x) * Series_Reversion( x * (1 - x)^2 / (1 + x / (1 - x)^3) ).

The programs for A389547, the canonical program `A389547.P18351193630500367421` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389547 has offset 0).

The definition of A389547 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389547.P18351193630500367421

`1/(n+1)*∑{#}[n, C(n+1, #)*C(3*n+2*#+1, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389547

/-- `1/(n+1)*∑{#}[n, C(n+1, #)*C(3*n+2*#+1, n-#)]` -/
def P18351193630500367421.Spec : Prop :=
  ∀ n, P18351193630500367421.a n = (A389547 n : ℚ)

end A389547

/-!
# A389548: Expansion of (1/x) * Series_Reversion( x * (1 - x)^2 / (1 + x^2 / (1 - x)^3) ).

The programs for A389548, the canonical program `A389548.P1892650962098297790` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389548 has offset 0).

The definition of A389548 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389548.P1892650962098297790

`1/(n+1)*∑{#}[floor(n/2), C(n+1, #)*C(3*n+#+1, n-2*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389548

/-- `1/(n+1)*∑{#}[floor(n/2), C(n+1, #)*C(3*n+#+1, n-2*#)]` -/
def P1892650962098297790.Spec : Prop :=
  ∀ n, P1892650962098297790.a n = (A389548 n : ℚ)

end A389548

/-! ## A389548.P17789474199800940829

`A389437(n)+A300584(A000085(n))`
-/

namespace A389548.P17789474199800940829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389437 n + A300584 (A000085 n).toNat

end

end A389548.P17789474199800940829

namespace A389548

/-- `A389437(n)+A300584(A000085(n))` -/
def P17789474199800940829.Spec : Prop :=
  ∀ n, P17789474199800940829.a n = A389548 n

end A389548

/-!
# A389549: Expansion of (1/x) * Series_Reversion( x * (1 - x)^2 / (1 + x^3 / (1 - x)^2) ).

The programs for A389549, the canonical program `A389549.P8791598723442569547` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389549 has offset 0).

The definition of A389549 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389549.P8791598723442569547

`1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(3*n-#+1, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389549

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(3*n-#+1, n-3*#)]` -/
def P8791598723442569547.Spec : Prop :=
  ∀ n, P8791598723442569547.a n = (A389549 n : ℚ)

end A389549

/-! ## A389549.P1115110953448805919

`A369214(n)-A125005(A001333(n))`
-/

namespace A389549.P1115110953448805919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369214 n - A125005 (A001333 n).toNat

end

end A389549.P1115110953448805919

namespace A389549

/-- `A369214(n)-A125005(A001333(n))` -/
def P1115110953448805919.Spec : Prop :=
  ∀ n, P1115110953448805919.a n = A389549 n

end A389549

/-! ## A389549.P782193909971153902

`A369214(n)-A184974(A000045(n))`
-/

namespace A389549.P782193909971153902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369214 n - A184974 (A000045 n).toNat

end

end A389549.P782193909971153902

namespace A389549

/-- `A369214(n)-A184974(A000045(n))` -/
def P782193909971153902.Spec : Prop :=
  ∀ n, P782193909971153902.a n = A389549 n

end A389549

/-!
# A389550: Expansion of (1/x) * Series_Reversion( x * (1 - x)^2 / (1 + x^3 / (1 - x)^3) ).

The programs for A389550, the canonical program `A389550.P5780744817288451410` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389550 has offset 0).

The definition of A389550 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389550.P5780744817288451410

`1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(3*n+1, n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389550

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(3*n+1, n-3*#)]` -/
def P5780744817288451410.Spec : Prop :=
  ∀ n, P5780744817288451410.a n = (A389550 n : ℚ)

end A389550

/-! ## A389550.P11211883666178063834

`A389630(n)-A079978(A389549(n))`
-/

namespace A389550.P11211883666178063834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389630 n - A079978 (A389549 n).toNat

end

end A389550.P11211883666178063834

namespace A389550

/-- `A389630(n)-A079978(A389549(n))` -/
def P11211883666178063834.Spec : Prop :=
  ∀ n, P11211883666178063834.a n = A389550 n

end A389550

/-!
# A389551: Cubefull numbers that are not powers of squarefree numbers.

The programs for A389551, there is no canonical definition to state claims against.
-/

/-! ## A389551.P14892793919075761199

`∪[A387257(n+1), A388293(n+1)]`
-/

namespace A389551.P14892793919075761199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387257 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388293 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A389551.P14892793919075761199

/-! ## A389551.P4449118345123581135

`∩[A036966(n+1), A359280(n+1)]`
-/

namespace A389551.P4449118345123581135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389551.P4449118345123581135

/-! ## A389551.P9673181058561581157

`∩[A359280(n+1), A372695(n+1)]`
-/

namespace A389551.P9673181058561581157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372695 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389551.P9673181058561581157

/-! ## A389551.P9363854691910579649

`∩[A036966(n+1), A389752(n+1)]`
-/

namespace A389551.P9363854691910579649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389551.P9363854691910579649

/-! ## A389551.P5075627085408334092

`∩[A372695(n+1), A389752(n+1)]`
-/

namespace A389551.P5075627085408334092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372695 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389551.P5075627085408334092

/-!
# A389552: Vandermonde determinant of the divisors of n.

The programs for A389552, there is no canonical definition to state claims against.
-/

/-! ## A389552.P11726511852216818955

`A307651(A037278(n+1))`
-/

namespace A389552.P11726511852216818955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307651 (A037278 (n + 1)).toNat

end

end A389552.P11726511852216818955

/-! ## A389552.P13533117471098037574

`A161660(A000010(n+1)^A088699(2*(n+1)))`
-/

namespace A389552.P13533117471098037574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161660 (SequenceMachineLib.roundAway ((A000010 (n + 1) : ℚ) ^ (A088699 (2 * (n + 1)) : ℤ))).toNat

end

end A389552.P13533117471098037574

/-!
# A389553: Irregular triangle read by rows: row n lists all the triples (a,b,c) such that a!*b!*c! is a perfect square, with 1 <= a < b < c = A388851(n). Within a row, triples are sorted by increasing a, then by increasing b.

The programs for A389553, there is no canonical definition to state claims against.
-/

/-! ## A389553.P13772469594627771634

`A226798(n+1)/A329043(A131887(n+1))`
-/

namespace A389553.P13772469594627771634
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226798 (n + 1) : ℚ) / (A329043 (A131887 (n + 1)).toNat : ℚ)

end

end A389553.P13772469594627771634

/-! ## A389553.P7487321221440071026

`A226798(n+1)/A389554(A167798(n+1))`
-/

namespace A389553.P7487321221440071026
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226798 (n + 1) : ℚ) / (A389554 (A167798 (n + 1)).toNat : ℚ)

end

end A389553.P7487321221440071026

/-! ## A389553.P8131587393410125681

`A226798(A043317(n+1))`
-/

namespace A389553.P8131587393410125681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226798 (A043317 (n + 1)).toNat

end

end A389553.P8131587393410125681

/-!
# A389554: a(n) = number of triples (a,b,c) such that a!*b!*c! is a perfect square, with 1 <= a < b < c = A388851(n).

The programs for A389554, there is no canonical definition to state claims against.
-/

/-! ## A389554.P9957032390395719700

`A279495(A355820(n+1)+A034955(2*n+3))`
-/

namespace A389554.P9957032390395719700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279495 (A355820 (n + 1) + A034955 (2 * n + 3)).toNat

end

end A389554.P9957032390395719700

/-! ## A389554.P15224584845581664148

`A325520(A306315(n))`
-/

namespace A389554.P15224584845581664148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325520 (A306315 n).toNat

end

end A389554.P15224584845581664148

/-! ## A389554.P12618843661545362337

`A392447(record[A337561(2*n+3)])`
-/

namespace A389554.P12618843661545362337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337561 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392447 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A389554.P12618843661545362337

/-! ## A389554.P10614606830051840110

`A370784(A110539(n+2)+n+1)`
-/

namespace A389554.P10614606830051840110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370784 (A110539 (n + 2) + (n + 1 : ℤ)).toNat

end

end A389554.P10614606830051840110

/-! ## A389554.P15807898800425602692

`gcd(A345924(3*n+5)+15, A302243(3*(n+1)))`
-/

namespace A389554.P15807898800425602692
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A345924 (3 * n + 5) + 15) (A302243 (3 * (n + 1)))

end

end A389554.P15807898800425602692

/-!
# A389555: Perfect squares which are the product of three distinct factorials.

The programs for A389555, there is no canonical definition to state claims against.
-/

/-! ## A389555.P3089670437926513093

`∩[A014407(n+2)², A075082(n+1)]`
-/

namespace A389555.P3089670437926513093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014407 (n + 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389555.P3089670437926513093

/-!
# A389556: The number of primitive Pythagorean triples (PPTs) that lie within the first n rows of an irregular triangular array of PPTs defined in comments and whose even leg of the integer right triangle formed from the PPT is greater than its odd leg.

The programs for A389556, the canonical program `A389556.P5725981755648961475` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389556 has offset 1).

The definition of A389556 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A389556.P5725981755648961475

`∑[A070099(2*n+3)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A389556

/-- `∑[A070099(2*n+3)]` -/
def P5725981755648961475.Spec : Prop :=
  ∀ n, P5725981755648961475.a n = A389556 (n + 1)

theorem P5725981755648961475.correct : P5725981755648961475.Spec := by
  intro n
  simp only [A389556, Nat.add_sub_cancel]

end A389556

/-!
# A389558: Powerful numbers that are neither cubefull nor powers of squarefree numbers.

The programs for A389558, there is no canonical definition to state claims against.
-/

/-! ## A389558.P2829345520599598467

`∪[A389947(n+1), A390539(n+1)]`
-/

namespace A389558.P2829345520599598467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389947 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390539 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P2829345520599598467

/-! ## A389558.P3857246279188443081

`∩[A320966(n+1), A387256(n+1)]`
-/

namespace A389558.P3857246279188443081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P3857246279188443081

/-! ## A389558.P9231672337387714174

`∩[A359280(n+1), A387256(n+1)]`
-/

namespace A389558.P9231672337387714174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P9231672337387714174

/-! ## A389558.P5459664838223619189

`∩[A372404(n+1), A387256(n+1)]`
-/

namespace A389558.P5459664838223619189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P5459664838223619189

/-! ## A389558.P16587030985577508808

`∩[A320966(n+1), A325240(n+1)]`
-/

namespace A389558.P16587030985577508808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P16587030985577508808

/-! ## A389558.P7843455981697127825

`∩[A325240(n+1), A359280(n+1)]`
-/

namespace A389558.P7843455981697127825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P7843455981697127825

/-! ## A389558.P10813926194532051747

`∩[A325240(n+1), A372404(n+1)]`
-/

namespace A389558.P10813926194532051747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372404 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P10813926194532051747

/-! ## A389558.P11701005324001563270

`∩[A325240(n+1), A389752(n+1)]`
-/

namespace A389558.P11701005324001563270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P11701005324001563270

/-! ## A389558.P9934072286271229616

`∩[A387256(n+1), A389752(n+1)]`
-/

namespace A389558.P9934072286271229616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P9934072286271229616

/-! ## A389558.P5391755338730813158

`∩[A325240(n+1), A389528(n+1)]`
-/

namespace A389558.P5391755338730813158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389528 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P5391755338730813158

/-! ## A389558.P2967579345228509350

`∩[A387256(n+1), A389528(n+1)]`
-/

namespace A389558.P2967579345228509350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389528 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P2967579345228509350

/-! ## A389558.P1065412999696634304

`∩[A059172(n+1), A325240(n+1)]`
-/

namespace A389558.P1065412999696634304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P1065412999696634304

/-! ## A389558.P15916757748477386024

`∩[A059172(n+1), A387256(n+1)]`
-/

namespace A389558.P15916757748477386024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P15916757748477386024

/-! ## A389558.P4152568677962694681

`filter[A325240(n+1), A380439(#)]`
-/

namespace A389558.P4152568677962694681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380439 (f1 j).toNat = 1) n)

end

end A389558.P4152568677962694681

/-! ## A389558.P8974918463871837806

`filter[A387256(n+1), A380439(#)]`
-/

namespace A389558.P8974918463871837806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380439 (f1 j).toNat = 1) n)

end

end A389558.P8974918463871837806

/-! ## A389558.P7638468759617180138

`∩[A001694(n+1), A362148(n+1)]`
-/

namespace A389558.P7638468759617180138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P7638468759617180138

/-! ## A389558.P6512457112617168970

`∩[A286708(n+1), A362148(n+1)]`
-/

namespace A389558.P6512457112617168970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P6512457112617168970

/-! ## A389558.P15888181497096163634

`∩[A320966(n+1), A362148(n+1)]`
-/

namespace A389558.P15888181497096163634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P15888181497096163634

/-! ## A389558.P14038936172154849560

`∩[A325240(n+1), A362148(n+1)]`
-/

namespace A389558.P14038936172154849560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P14038936172154849560

/-! ## A389558.P9587762024313277121

`∩[A359280(n+1), A362148(n+1)]`
-/

namespace A389558.P9587762024313277121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A389558.P9587762024313277121

/-!
# A389561: Number of oriented polyominoes with n heptagonal cells of the hyperbolic regular tiling with Schläfli symbol {7,oo}.

The programs for A389561, there is no canonical definition to state claims against.
-/

/-! ## A389561.P6303699999454452160

`A295224(C(n+1, 2)+4*n+6)`
-/

namespace A389561.P6303699999454452160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295224 (Nat.choose (n + 1) 2 + 4 * n + 6)

end

end A389561.P6303699999454452160

/-! ## A389561.P5692699618894901661

`A102830(A241683(n))`
-/

namespace A389561.P5692699618894901661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102830 (A241683 n).toNat

end

end A389561.P5692699618894901661

/-!
# A389562: Number of chiral pairs of polyominoes with n heptagonal cells of the hyperbolic regular tiling with Schläfli symbol {7,oo}.

The programs for A389562, there is no canonical definition to state claims against.
-/

/-! ## A389562.P9084719118804964540

`A389561(n+4)-A005419(n+4)`
-/

namespace A389562.P9084719118804964540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389561 (n + 4) - A005419 (n + 4)

end

end A389562.P9084719118804964540

/-! ## A389562.P908472400978217590

`A005419(n+4)-A389563(n+4)`
-/

namespace A389562.P908472400978217590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005419 (n + 4) - A389563 (n + 4)

end

end A389562.P908472400978217590

/-! ## A389562.P13477748501901707517

`(A389561(n+4)-A389563(n+4))/2`
-/

namespace A389562.P13477748501901707517
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A389561 (n + 4) - A389563 (n + 4) : ℚ) / 2

end

end A389562.P13477748501901707517

/-!
# A389563: Number of achiral polyominoes with n heptagonal cells of the hyperbolic regular tiling with Schläfli symbol {7,oo}.

The programs for A389563, there is no canonical definition to state claims against.
-/

/-! ## A389563.P7459259115673111085

`A386379(floor(3*n/2)+n)`
-/

namespace A389563.P7459259115673111085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386379 (⌊(3 * n : ℚ) / 2⌋ + (n : ℤ)).toNat

end

end A389563.P7459259115673111085

/-! ## A389563.P10823788744275301065

`A370062(∑[3%comp[∑[n]]+n+1]+4)`
-/

namespace A389563.P10823788744275301065
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370062 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A389563.P10823788744275301065

/-!
# A389565: Total number of firings in a certain chip-firing game that starts with 2^n chips and is described in the comments.

The programs for A389565, there is no canonical definition to state claims against.
-/

/-! ## A389565.P12100435891164644855

`A138328(A291265(n+1))`
-/

namespace A389565.P12100435891164644855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138328 (A291265 (n + 1)).toNat

end

end A389565.P12100435891164644855

/-! ## A389565.P18267621028716710626

`∑[∑[A025581(A053506(n+1))]]`
-/

namespace A389565.P18267621028716710626
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A053506 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389565.P18267621028716710626

/-!
# A389566: Expansion of g^2/(1 + x^2*g), where g = 1+x*g^4 is the g.f. of A002293.

The programs for A389566, there is no canonical definition to state claims against.
-/

/-! ## A389566.P7515409560276710405

`A002293(n+2)-A387639(n+2)`
-/

namespace A389566.P7515409560276710405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002293 (n + 2) - A387639 (n + 2)

end

end A389566.P7515409560276710405

/-!
# A389568: Record values in A034058.

The programs for A389568, there is no canonical definition to state claims against.
-/

/-! ## A389568.P15282723968930647033

`A034058(A389569(n+1))`
-/

namespace A389568.P15282723968930647033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034058 (A389569 (n + 1)).toNat

end

end A389568.P15282723968930647033

/-! ## A389568.P18148537473347924604

`record[A034058(n)]`
-/

namespace A389568.P18148537473347924604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034058 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A389568.P18148537473347924604

/-! ## A389568.P17574475965444203717

`A034068(A389569(n+1)^A386235(n+3))`
-/

namespace A389568.P17574475965444203717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034068 (SequenceMachineLib.roundAway ((A389569 (n + 1) : ℚ) ^ (A386235 (n + 3) : ℤ))).toNat

end

end A389568.P17574475965444203717

/-!
# A389570: Triangle read by rows: T(n,k) = Sum_{j=0..k} (-1)^j * binomial(k,j) * (1-j)^n.

The programs for A389570, the canonical program `A389570.P10481558435597607578` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389570 has offset 0).

The definition of A389570 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2188 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A389570.P10481558435597607578

`T(n-1,k)+col(n)*(T(n-1,k-1)-T(n-1,k))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389570

/-- `T(n-1,k)+col(n)*(T(n-1,k-1)-T(n-1,k))` -/
def P10481558435597607578.Spec : Prop :=
  ∀ n, P10481558435597607578.a n = A389570 n

theorem P10481558435597607578.correct : P10481558435597607578.Spec := by
  intro n
  simp only [A389570]

end A389570

/-! ## A389570.P10969468229429811216

`T(n-1,k)-(T(n-1,k)-T(n-1,k-1))*col(n)` with `a(0)=1`
-/

namespace A389570.P10969468229429811216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n - (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triCol n : ℤ)

end

end A389570.P10969468229429811216

namespace A389570

/-- `T(n-1,k)-(T(n-1,k)-T(n-1,k-1))*col(n)` -/
def P10969468229429811216.Spec : Prop :=
  ∀ n, P10969468229429811216.a n = A389570 n

end A389570

/-!
# A389571: Number of rooted binary perfect phylogenies with sample size n and 4 leaves.

The programs for A389571, the canonical program `A389571.P3868715686565504869` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389571 has offset 4).

The definition of A389571 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389571.P3868715686565504869

`ogf((2+2x^2+x^3)/(1-2x+2x^3-2x^4+2x^5-2x^7+x^8))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389571

/-- `ogf((2+2x^2+x^3)/(1-2x+2x^3-2x^4+2x^5-2x^7+x^8))` -/
def P3868715686565504869.Spec : Prop :=
  ∀ n, P3868715686565504869.a n = A389571 (n + 4)

theorem P3868715686565504869.correct : P3868715686565504869.Spec := by
  intro n
  simp only [A389571, Nat.add_sub_cancel]

end A389571

/-! ## A389571.P14881936152397108172

`∑[∑[floor(∑[1/a(n-1)]-a(n-1))]]` with `a(0)=2`
-/

namespace A389571.P14881936152397108172
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.rec [2] fun n f3 =>
  1 / f3 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  ⌊∑ j ∈ Finset.range (n + 1), f3 j - (f2 (n - 1) : ℚ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389571.P14881936152397108172

namespace A389571

/-- `∑[∑[floor(∑[1/a(n-1)]-a(n-1))]]` -/
def P14881936152397108172.Spec : Prop :=
  ∀ n, P14881936152397108172.a n = A389571 (n + 4)

end A389571

/-! ## A389571.P4228289380057888594

`A005232(n)+A002623(n)`
-/

namespace A389571.P4228289380057888594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005232 n + A002623 n

end

end A389571.P4228289380057888594

namespace A389571

/-- `A005232(n)+A002623(n)` -/
def P4228289380057888594.Spec : Prop :=
  ∀ n, P4228289380057888594.a n = A389571 (n + 4)

/-- Found by the tactic `common_recurrence`. -/
theorem P4228289380057888594.correct : P4228289380057888594.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389571, Nat.add_sub_cancel, A389571.P4228289380057888594.a, A389571.P3868715686565504869.a, A002623, A002623.P17999444602388370272.a, A005232, A005232.P11345116238281395151.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [2, 0, 2, 1] [1, -2, 0, 2, -2, 2, 0, -2, 1] [1] [1, -2, 0, 2, -2, 2, 0, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -1, 1] [1, -2, 0, 2, -2, 2, 0, -2, 1] [1] [1, -2, 0, 2, -2, 2, 0, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -3, 2, 2, -3, 1] [1, 1, 1, 1] [1, -2, 0, 2, -2, 2, 0, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A389571

/-! ## A389571.P887863487521480230

`A002623(n)+∑[A008733(n)]`
-/

namespace A389571.P887863487521480230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008733 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002623 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389571.P887863487521480230

namespace A389571

/-- `A002623(n)+∑[A008733(n)]` -/
def P887863487521480230.Spec : Prop :=
  ∀ n, P887863487521480230.a n = A389571 (n + 4)

end A389571

/-! ## A389571.P95111765535904063

`A144678(2*n)+A005232(n)`
-/

namespace A389571.P95111765535904063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144678 (2 * n) + A005232 n

end

end A389571.P95111765535904063

namespace A389571

/-- `A144678(2*n)+A005232(n)` -/
def P95111765535904063.Spec : Prop :=
  ∀ n, P95111765535904063.a n = A389571 (n + 4)

end A389571

/-! ## A389571.P9782459188264089947

`A029139(3*n)+A002623(n)`
-/

namespace A389571.P9782459188264089947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029139 (3 * n) + A002623 n

end

end A389571.P9782459188264089947

namespace A389571

/-- `A029139(3*n)+A002623(n)` -/
def P9782459188264089947.Spec : Prop :=
  ∀ n, P9782459188264089947.a n = A389571 (n + 4)

end A389571

/-!
# A389573: a(n) = Sum_{k=1..floor((n+1)/2)} A389524(n, n - 2*k + 2).

The programs for A389573, there is no canonical definition to state claims against.
-/

/-! ## A389573.P12033297172811027172

`∑{#}[floor((n+2)/2)-1, A389524(C(n+1, 2)+n+1-2*(#+1)+2)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A389573.P12033297172811027172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A389524 ((Nat.choose (n + 1) 2 : ℤ) + ((n + 1 : ℤ) - (2 * (k + 1) : ℤ) + 2)).toNat

end

end A389573.P12033297172811027172

/-! ## A389573.P16455506402224083255

`∏{e}[n+1, #+1]-A387793(n+1)`
-/

namespace A389573.P16455506402224083255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) - A387793 (n + 1)

end

end A389573.P16455506402224083255

/-! ## A389573.P3667111249277970927

`A000005(1+n)-A387793(n+1)`
-/

namespace A389573.P3667111249277970927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (1 + n) - A387793 (n + 1)

end

end A389573.P3667111249277970927

/-! ## A389573.P8268499826810341954

`A355739(A000040(n+1))-A387793(n+1)`
-/

namespace A389573.P8268499826810341954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355739 (A000040 (n + 1)).toNat - A387793 (n + 1)

end

end A389573.P8268499826810341954

/-!
# A389582: Lower (1/2,1/3) midsequence of (n^2) and (n^3); see Comments.

The programs for A389582, the canonical program `A389582.P17061956895374073970` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389582 has offset 0).

The definition of A389582 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389582.P2336599889574363174

`floor(n²*(3+2*n)/6)`
-/

namespace A389582.P2336599889574363174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n ^ 2 * (3 + 2 * n) : ℚ) / 6⌋

end

end A389582.P2336599889574363174

namespace A389582

/-- `floor(n²*(3+2*n)/6)` -/
def P2336599889574363174.Spec : Prop :=
  ∀ n, P2336599889574363174.a n = A389582 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P2336599889574363174.correct : P2336599889574363174.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389582, Nat.add_sub_cancel, A389582.P2336599889574363174.a, A389582.P17061956895374073970.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 6 * k ∨ m = 6 * k + 1 ∨ m = 6 * k + 2 ∨ m = 6 * k + 3 ∨ m = 6 * k + 4 ∨ m = 6 * k + 5 := ⟨m / 6, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A389582

/-! ## A389582.P17061956895374073970

`ogf((4x^2+x^3+2x^4+2x^5+2x^6+x^7)/(1-3x+3x^2-x^3-x^6+3x^7-3x^8+x^9))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389582

/-- `ogf((4x^2+x^3+2x^4+2x^5+2x^6+x^7)/(1-3x+3x^2-x^3-x^6+3x^7-3x^8+x^9))` -/
def P17061956895374073970.Spec : Prop :=
  ∀ n, P17061956895374073970.a n = A389582 n

theorem P17061956895374073970.correct : P17061956895374073970.Spec := by
  intro n
  simp only [A389582]

end A389582

/-! ## A389582.P3602842291071221712

`∑[xor(Δ[round((n+1)/6)], n²)]`
-/

namespace A389582.P3602842291071221712
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℚ) / 6)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f2 (n + 1) - f2 n) (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389582.P3602842291071221712

namespace A389582

/-- `∑[xor(Δ[round((n+1)/6)], n²)]` -/
def P3602842291071221712.Spec : Prop :=
  ∀ n, P3602842291071221712.a n = A389582 n

end A389582

/-! ## A389582.P1852192340948089750

`A236773(n)-n`
-/

namespace A389582.P1852192340948089750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236773 n - (n : ℤ)

end

end A389582.P1852192340948089750

namespace A389582

/-- `A236773(n)-n` -/
def P1852192340948089750.Spec : Prop :=
  ∀ n, P1852192340948089750.a n = A389582 n

end A389582

/-! ## A389582.P13250829886805363535

`∑[A000290(n)]-ceil(n/6)`
-/

namespace A389582.P13250829886805363535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ⌈(n : ℚ) / 6⌉

end

end A389582.P13250829886805363535

namespace A389582

/-- `∑[A000290(n)]-ceil(n/6)` -/
def P13250829886805363535.Spec : Prop :=
  ∀ n, P13250829886805363535.a n = A389582 n

end A389582

/-! ## A389582.P5806736074200840921

`∑[char[A047248(n+2)]+n²]-n`
-/

namespace A389582.P5806736074200840921
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047248 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A389582.P5806736074200840921

namespace A389582

/-- `∑[char[A047248(n+2)]+n²]-n` -/
def P5806736074200840921.Spec : Prop :=
  ∀ n, P5806736074200840921.a n = A389582 n

end A389582

/-! ## A389582.P6135181291667547050

`A389583(n)-A097325(n)`
-/

namespace A389582.P6135181291667547050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389583 n - A097325 n

end

end A389582.P6135181291667547050

namespace A389582

/-- `A389583(n)-A097325(n)` -/
def P6135181291667547050.Spec : Prop :=
  ∀ n, P6135181291667547050.a n = A389582 n

end A389582

/-! ## A389582.P3746158479379686092

`A272915(n)+A145067(n+1)`
-/

namespace A389582.P3746158479379686092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272915 n + A145067 (n + 1)

end

end A389582.P3746158479379686092

namespace A389582

/-- `A272915(n)+A145067(n+1)` -/
def P3746158479379686092.Spec : Prop :=
  ∀ n, P3746158479379686092.a n = A389582 n

end A389582

/-! ## A389582.P2636073998844090899

`A000330(n)-A004526(A008620(n+2))`
-/

namespace A389582.P2636073998844090899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 n - A004526 (A008620 (n + 2)).toNat

end

end A389582.P2636073998844090899

namespace A389582

/-- `A000330(n)-A004526(A008620(n+2))` -/
def P2636073998844090899.Spec : Prop :=
  ∀ n, P2636073998844090899.a n = A389582 n

end A389582

/-!
# A389583: Upper (1/2,1/3) midsequence of (n^2) and (n^3); see Comments.

The programs for A389583, the canonical program `A389583.P7888486188808306684` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389583 has offset 0).

The definition of A389583 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A389583.P7611535905922772935

`ceil(n²*(3+2*n)/6)`
-/

namespace A389583.P7611535905922772935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n ^ 2 * (3 + 2 * n) : ℚ) / 6⌉

end

end A389583.P7611535905922772935

namespace A389583

/-- `ceil(n²*(3+2*n)/6)` -/
def P7611535905922772935.Spec : Prop :=
  ∀ n, P7611535905922772935.a n = A389583 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P7611535905922772935.correct : P7611535905922772935.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A389583, Nat.add_sub_cancel, A389583.P7611535905922772935.a, A389583.P7888486188808306684.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 6 * k ∨ m = 6 * k + 1 ∨ m = 6 * k + 2 ∨ m = 6 * k + 3 ∨ m = 6 * k + 4 ∨ m = 6 * k + 5 := ⟨m / 6, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A389583

/-! ## A389583.P7888486188808306684

`ogf((x+2x^2+2x^3+2x^4+2x^5+x^6+3x^7-x^8)/(1-3x+3x^2-x^3-x^6+3x^7-3x^8+x^9))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A389583

/-- `ogf((x+2x^2+2x^3+2x^4+2x^5+x^6+3x^7-x^8)/(1-3x+3x^2-x^3-x^6+3x^7-3x^8+x^9))` -/
def P7888486188808306684.Spec : Prop :=
  ∀ n, P7888486188808306684.a n = A389583 n

theorem P7888486188808306684.correct : P7888486188808306684.Spec := by
  intro n
  simp only [A389583]

end A389583

/-! ## A389583.P15333322860077646758

`∑[n²]-A152467(n)`
-/

namespace A389583.P15333322860077646758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A152467 n

end

end A389583.P15333322860077646758

namespace A389583

/-- `∑[n²]-A152467(n)` -/
def P15333322860077646758.Spec : Prop :=
  ∀ n, P15333322860077646758.a n = A389583 n

end A389583

/-! ## A389583.P3632363191290842900

`A000330(n)-floor(n/6)`
-/

namespace A389583.P3632363191290842900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 n - ⌊(n : ℚ) / 6⌋

end

end A389583.P3632363191290842900

namespace A389583

/-- `A000330(n)-floor(n/6)` -/
def P3632363191290842900.Spec : Prop :=
  ∀ n, P3632363191290842900.a n = A389583 n

end A389583

/-! ## A389583.P9214054676258118822

`∑[n²-char[A008588(n+1)]]`
-/

namespace A389583.P9214054676258118822
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389583.P9214054676258118822

namespace A389583

/-- `∑[n²-char[A008588(n+1)]]` -/
def P9214054676258118822.Spec : Prop :=
  ∀ n, P9214054676258118822.a n = A389583 n

end A389583

/-! ## A389583.P11715902085240566426

`A389582(n)+ceil(5*n/6)-floor(5*n/6)`
-/

namespace A389583.P11715902085240566426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389582 n + (⌈(5 * n : ℚ) / 6⌉ - ⌊(5 * n : ℚ) / 6⌋)

end

end A389583.P11715902085240566426

namespace A389583

/-- `A389582(n)+ceil(5*n/6)-floor(5*n/6)` -/
def P11715902085240566426.Spec : Prop :=
  ∀ n, P11715902085240566426.a n = A389583 n

end A389583

/-! ## A389583.P16200917277012133682

`A056520(n)-A097992(n)`
-/

namespace A389583.P16200917277012133682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056520 n - A097992 n

end

end A389583.P16200917277012133682

namespace A389583

/-- `A056520(n)-A097992(n)` -/
def P16200917277012133682.Spec : Prop :=
  ∀ n, P16200917277012133682.a n = A389583 n

end A389583

/-! ## A389583.P1071784523209665297

`A081489(n+1)-A047304(n+1)`
-/

namespace A389583.P1071784523209665297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081489 (n + 1) - A047304 (n + 1)

end

end A389583.P1071784523209665297

namespace A389583

/-- `A081489(n+1)-A047304(n+1)` -/
def P1071784523209665297.Spec : Prop :=
  ∀ n, P1071784523209665297.a n = A389583 n

end A389583

/-! ## A389583.P10753951579120417877

`∑[n²-A079978(A314094(n))]`
-/

namespace A389583.P10753951579120417877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A079978 (A314094 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A389583.P10753951579120417877

namespace A389583

/-- `∑[n²-A079978(A314094(n))]` -/
def P10753951579120417877.Spec : Prop :=
  ∀ n, P10753951579120417877.a n = A389583 n

end A389583

/-!
# A389591: Sum of the divisors r of n such that r is not greater than twice the adjacent previous divisor of n.

The programs for A389591, there is no canonical definition to state claims against.
-/

/-! ## A389591.P16908816286118490829

`A000203(n+1)-A379379(n+1)`
-/

namespace A389591.P16908816286118490829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A379379 (n + 1)

end

end A389591.P16908816286118490829

/-! ## A389591.P15823865266372479203

`A383147(n+1)+A146076(n+1)`
-/

namespace A389591.P15823865266372479203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383147 (n + 1) + A146076 (n + 1)

end

end A389591.P15823865266372479203

/-! ## A389591.P2900174173912424083

`∑[A340793(n+1)]-A379379(n+1)`
-/

namespace A389591.P2900174173912424083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A379379 (n + 1)

end

end A389591.P2900174173912424083

/-! ## A389591.P6771720338059652225

`A088580(n+1)-(A379379(n+1)+1)`
-/

namespace A389591.P6771720338059652225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (n + 1) - (A379379 (n + 1) + 1)

end

end A389591.P6771720338059652225

/-! ## A389591.P15075174944360822521

`A000593(n+1)+A146076(n+1)-A379379(n+1)`
-/

namespace A389591.P15075174944360822521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (n + 1) + A146076 (n + 1) - A379379 (n + 1)

end

end A389591.P15075174944360822521

/-! ## A389591.P1971652125771546524

`A023443(A088580(n+1)-A379379(n+1))`
-/

namespace A389591.P1971652125771546524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A088580 (n + 1) - A379379 (n + 1)).toNat

end

end A389591.P1971652125771546524

/-!
# A389592: Irregular triangle read by rows: T(n,k) is the sum of the numbers that are not the smallest number in the k-th 2-dense sublist of divisors of n, with n >= 1, k >= 1.

The programs for A389592, there is no canonical definition to state claims against.
-/

/-! ## A389592.P17760953135235860189

`A384149(n+1)-A379288(n+1)`
-/

namespace A389592.P17760953135235860189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384149 (n + 1) - A379288 (n + 1)

end

end A389592.P17760953135235860189

/-! ## A389592.P16686956824445024659

`A384226(n+1)+A390443(n+1)-A379288(n+1)`
-/

namespace A389592.P16686956824445024659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384226 (n + 1) + (A390443 (n + 1) - A379288 (n + 1))

end

end A389592.P16686956824445024659

/-! ## A389592.P9977757390516107871

`A390609(n+1)+A390610(n+1)-A379288(n+1)`
-/

namespace A389592.P9977757390516107871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390609 (n + 1) + (A390610 (n + 1) - A379288 (n + 1))

end

end A389592.P9977757390516107871

/-! ## A389592.P2478206884936500063

`A384149(n+1)-filter[A379374(n+1), A000035(#)]`
-/

namespace A389592.P2478206884936500063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379374 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384149 (n + 1) - f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A389592.P2478206884936500063

/-! ## A389592.P16788220688839032911

`A384149(n+1)-filter[A379374(n+1), A374134(#)]`
-/

namespace A389592.P16788220688839032911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379374 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384149 (n + 1) - f1 (SequenceMachineLib.nth (fun j => A374134 (f1 j).toNat = 1) n)

end

end A389592.P16788220688839032911

/-!
# A389593: Numbers k such that sigma(k)^2 = psi(k)^2 + phi(k)^2.

The programs for A389593, there is no canonical definition to state claims against.
-/

/-! ## A389593.P14995280527611690145

`9*A065823(n+1)`
-/

namespace A389593.P14995280527611690145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A065823 (n + 1)

end

end A389593.P14995280527611690145

/-!
# A389594: a(1) = 1; a(n+1) = a(n)-th positive integer that is not a power of 2.

The programs for A389594, the canonical program `A389594.P16283464142215270582` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A389594 has offset 1).

The definition of A389594 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A057716, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A389594.P16283464142215270582

`A057716(a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A389594

/-- `A057716(a(n-1))` -/
def P16283464142215270582.Spec : Prop :=
  ∀ n, P16283464142215270582.a n = A389594 (n + 1)

theorem P16283464142215270582.correct : P16283464142215270582.Spec := by
  intro n
  simp only [A389594, Nat.add_sub_cancel]

end A389594

/-! ## A389594.P601254450222852330

`A177712(a(n-1))/2` with `a(0)=1`
-/

namespace A389594.P601254450222852330
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A177712 (SequenceMachineLib.roundAway (a (n - 1))).toNat : ℚ) / 2

end

end A389594.P601254450222852330

namespace A389594

/-- `A177712(a(n-1))/2` -/
def P601254450222852330.Spec : Prop :=
  ∀ n, P601254450222852330.a n = (A389594 (n + 1) : ℚ)

end A389594

/-! ## A389594.P10828359225839911010

`A062289(a(n-1))+1` with `a(0)=1`
-/

namespace A389594.P10828359225839911010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A062289 (a (n - 1)).toNat + 1

end

end A389594.P10828359225839911010

namespace A389594

/-- `A062289(a(n-1))+1` -/
def P10828359225839911010.Spec : Prop :=
  ∀ n, P10828359225839911010.a n = A389594 (n + 1)

end A389594

/-! ## A389594.P5857457450181480100

`A138591(1+a(n-1))` with `a(0)=1`
-/

namespace A389594.P5857457450181480100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A138591 (1 + a (n - 1)).toNat

end

end A389594.P5857457450181480100

namespace A389594

/-- `A138591(1+a(n-1))` -/
def P5857457450181480100.Spec : Prop :=
  ∀ n, P5857457450181480100.a n = A389594 (n + 1)

end A389594

/-! ## A389594.P2855329092683222747

`A136724(a(n-1))/4` with `a(0)=1`
-/

namespace A389594.P2855329092683222747
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A136724 (SequenceMachineLib.roundAway (a (n - 1))).toNat : ℚ) / 4

end

end A389594.P2855329092683222747

namespace A389594

/-- `A136724(a(n-1))/4` -/
def P2855329092683222747.Spec : Prop :=
  ∀ n, P2855329092683222747.a n = (A389594 (n + 1) : ℚ)

end A389594

/-!
# A389595: a(n) is the permanent of the Vandermonde matrix of the distinct prime factors of n.

The programs for A389595, there is no canonical definition to state claims against.
-/

/-! ## A389595.P18280622163825283387

`A134889(A166142(n+1))`
-/

namespace A389595.P18280622163825283387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134889 (A166142 (n + 1)).toNat

end

end A389595.P18280622163825283387

/-! ## A389595.P12817920395415194067

`A028236(A290479(n+1))`
-/

namespace A389595.P12817920395415194067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028236 (A290479 (n + 1)).toNat

end

end A389595.P12817920395415194067

/-! ## A389595.P3044570048038737434

`A033273(2^A028235(n+1))`
-/

namespace A389595.P3044570048038737434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033273 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A028235 (n + 1) : ℤ))).toNat

end

end A389595.P3044570048038737434

/-! ## A389595.P8197177959540822382

`gcd(A028235(n+1), A096001(n))`
-/

namespace A389595.P8197177959540822382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A028235 (n + 1)) (A096001 n)

end

end A389595.P8197177959540822382

/-! ## A389595.P1583335438753276550

`gcd(A097504(n+1), A340678(n+1))`
-/

namespace A389595.P1583335438753276550
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A097504 (n + 1)) (A340678 (n + 1))

end

end A389595.P1583335438753276550

/-!
# A389596: Harmonic-mean index of primes: a(1) = 0 and thereafter a(n) = floor( n / (2*H(n)) ), where H(n) = Sum_{k=1..n} 1/prime(k).

The programs for A389596, there is no canonical definition to state claims against.
-/

/-! ## A389596.P3930211224700585586

`ceil(comp[A315222(A086971(n+1))]/5)`
-/

namespace A389596.P3930211224700585586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315222 (A086971 (n + 1)).toNat

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℚ) / 5⌉

end

end A389596.P3930211224700585586

/-!
# A389597: Standard composition numbers of integer compositions with all distinct first differences.

The programs for A389597, there is no canonical definition to state claims against.
-/

/-! ## A389597.P9258453705498468795

`comp[A389598(1+n)]`
-/

namespace A389597.P9258453705498468795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389598 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A389597.P9258453705498468795

/-! ## A389597.P13633212647094763926

`comp[record[A389598(A324344(n))]]`
-/

namespace A389597.P13633212647094763926
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389598 (A324344 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A389597.P13633212647094763926

/-! ## A389597.P4138988511473239032

`lt[A335474(2*n), A304903(n+4)]`
-/

namespace A389597.P4138988511473239032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335474 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304903 (n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A389597.P4138988511473239032

/-! ## A389597.P15931493214931777803

`lt[A000720(A335458(2*n)), A335465(n)]`
-/

namespace A389597.P15931493214931777803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A335458 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335465 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A389597.P15931493214931777803

/-!
# A389598: Standard composition numbers of compositions without distinct first differences.

The programs for A389598, there is no canonical definition to state claims against.
-/

/-! ## A389598.P10475963168419552795

`comp[A389597(1+n)]`
-/

namespace A389598.P10475963168419552795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389597 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A389598.P10475963168419552795

/-! ## A389598.P13441392454288419530

`lt[A124767(A296188(n+1)), A124763(n)]`
-/

namespace A389598.P13441392454288419530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124767 (A296188 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124763 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A389598.P13441392454288419530

/-!
# A389599: Heinz numbers of integer partitions whose first differences are not all distinct.

The programs for A389599, there is no canonical definition to state claims against.
-/

/-! ## A389599.P15136190469136625969

`lt[2, A326975(A355582(n+1))]+1`
-/

namespace A389599.P15136190469136625969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326975 (A355582 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A389599.P15136190469136625969

/-! ## A389599.P4270033621895119782

`comp[A325368(n+1)-1]+1`
-/

namespace A389599.P4270033621895119782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325368 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A389599.P4270033621895119782

/-! ## A389599.P16286955345270989491

`comp[A258071(A325368(n+1))]+1`
-/

namespace A389599.P16286955345270989491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258071 (A325368 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A389599.P16286955345270989491

/-! ## A389599.P15424635835515209170

`comp[∪[A000129(n), A325368(n+1)]]`
-/

namespace A389599.P15424635835515209170
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325368 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A389599.P15424635835515209170

/-! ## A389599.P5403125352445124991

`comp[∪[A000225(n), A325368(n+1)]]`
-/

namespace A389599.P5403125352445124991
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325368 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A389599.P5403125352445124991

